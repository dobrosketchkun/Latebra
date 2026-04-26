"""Preparation and carrier discovery CLI for the media-backed disk prototype.

This is the new implementation entrypoint. It does not mount a filesystem yet;
`blobfs.py` remains a working WinFsp reference while this file builds the
media preparation, span discovery, and capacity-estimation layers.
"""

from __future__ import annotations

import argparse
import getpass
import hashlib
import hmac
import importlib
import logging
import json
import os
import secrets
import sys
import threading
import time
from dataclasses import dataclass, field
from functools import wraps
from pathlib import Path
from pathlib import PureWindowsPath
from typing import Iterable

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305


MIB = 1024 * 1024
GIB = 1024 * MIB
FLAC_METADATA_HEADER_SIZE = 4
FLAC_MAX_METADATA_BLOCK_SIZE = 0xFFFFFF
DEFAULT_BLOCK_SIZE = 4096
COPY_BUFFER_SIZE = 1024 * 1024
CRYPTO_MAGIC = b"MFSCRYPT"
CRYPTO_FORMAT_VERSION = 1
CRYPTO_HEADER_LENGTH_SIZE = 2
AEAD_TAG_SIZE = 16
NONCE_SIZE = 12
SUPERBLOCK_BLOCK_INDEX = 0
FS_METADATA_BLOCK_INDEX = 1
FIRST_DATA_BLOCK_INDEX = 2
FS_FORMAT_VERSION = 1
SCRYPT_N = 2**15
SCRYPT_R = 8
SCRYPT_P = 1
SCRYPT_MAXMEM = 256 * MIB
DEFAULT_VOLUME_LABEL = "MediaFS"
DEFAULT_SDDL = "O:BAG:BAD:P(A;;FA;;;SY)(A;;FA;;;BA)(A;;FA;;;WD)"

VIDEO_EXTENSIONS = {
    ".3gp",
    ".avi",
    ".m2ts",
    ".m4v",
    ".mkv",
    ".mov",
    ".mp4",
    ".mts",
    ".webm",
}

AUDIO_EXTENSIONS = {
    ".aac",
    ".aiff",
    ".alac",
    ".flac",
    ".m4a",
    ".mp3",
    ".ogg",
    ".opus",
    ".rf64",
    ".wav",
    ".wave",
    ".wma",
}

IMAGE_EXTENSIONS = {
    ".bmp",
    ".gif",
    ".jpeg",
    ".jpg",
    ".png",
    ".tif",
    ".tiff",
    ".webp",
}


@dataclass(frozen=True)
class MediaFile:
    path: Path
    kind: str
    size: int


@dataclass(frozen=True)
class Span:
    file_path: Path
    offset: int
    length: int
    carrier_type: str
    carrier_id: str


@dataclass(frozen=True)
class SpanLocation:
    span: Span
    span_offset: int
    length: int


@dataclass(frozen=True)
class CarrierIdentity:
    path: Path
    size: int
    marker: str


@dataclass(frozen=True)
class CryptoKeys:
    aead_key: bytes
    nonce_key: bytes


@dataclass(frozen=True)
class EncryptedBlock:
    public_header: dict
    ciphertext: bytes


@dataclass(frozen=True)
class EncryptedVolume:
    store: SpanStore
    public_header: dict
    superblock: dict
    keys: CryptoKeys
    volume_id: bytes

    @property
    def plaintext_block_size(self) -> int:
        return self.store.block_size - AEAD_TAG_SIZE


class SpanStore:
    """Expose fixed carrier spans as one logical byte/block address space."""

    def __init__(self, spans: Iterable[Span], block_size: int = DEFAULT_BLOCK_SIZE):
        if block_size <= 0:
            raise ValueError("block size must be greater than zero")

        self.spans = tuple(span for span in spans if span.length > 0)
        self.block_size = block_size
        self.total_size = sum(span.length for span in self.spans)
        self.usable_size = (self.total_size // block_size) * block_size
        self.block_count = self.usable_size // block_size
        self.identities = tuple(capture_carrier_identity(span) for span in self.spans)

    def validate(self) -> None:
        for identity, span in zip(self.identities, self.spans):
            current = capture_carrier_identity(span)
            if current != identity:
                raise ValueError(f"carrier changed since span store creation: {span.file_path}")

    def locate(self, offset: int, length: int) -> tuple[SpanLocation, ...]:
        if offset < 0:
            raise ValueError("offset must not be negative")
        if length < 0:
            raise ValueError("length must not be negative")
        if offset + length > self.usable_size:
            raise ValueError("logical I/O extends beyond usable span store size")
        if length == 0:
            return ()

        locations: list[SpanLocation] = []
        remaining = length
        logical_cursor = 0

        for span in self.spans:
            span_start = logical_cursor
            span_end = span_start + span.length
            logical_cursor = span_end

            if offset >= span_end:
                continue
            if offset + remaining <= span_start:
                break

            span_offset = max(0, offset - span_start)
            available = span.length - span_offset
            chunk_length = min(remaining, available)
            locations.append(
                SpanLocation(span=span, span_offset=span_offset, length=chunk_length)
            )
            remaining -= chunk_length
            offset += chunk_length

            if remaining == 0:
                return tuple(locations)

        raise ValueError("span store mapping failed before satisfying I/O")

    def read(self, offset: int, length: int) -> bytes:
        self.validate()
        chunks: list[bytes] = []
        for location in self.locate(offset, length):
            with location.span.file_path.open("rb") as handle:
                handle.seek(location.span.offset + location.span_offset)
                chunk = handle.read(location.length)
            if len(chunk) != location.length:
                raise OSError(f"short read from carrier: {location.span.file_path}")
            chunks.append(chunk)
        return b"".join(chunks)

    def write(self, offset: int, data: bytes) -> int:
        self.validate()
        data_offset = 0
        for location in self.locate(offset, len(data)):
            chunk = data[data_offset : data_offset + location.length]
            with location.span.file_path.open("r+b") as handle:
                handle.seek(location.span.offset + location.span_offset)
                handle.write(chunk)
            data_offset += location.length
        return len(data)

    def read_block(self, block_index: int) -> bytes:
        return self.read(block_index * self.block_size, self.block_size)

    def write_block(self, block_index: int, data: bytes) -> int:
        if len(data) != self.block_size:
            raise ValueError("block write data must exactly match block size")
        return self.write(block_index * self.block_size, data)

    def flush(self) -> None:
        flushed: set[Path] = set()
        for span in self.spans:
            resolved = span.file_path.resolve()
            if resolved in flushed:
                continue
            with span.file_path.open("r+b") as handle:
                handle.flush()
                os.fsync(handle.fileno())
            flushed.add(resolved)


@dataclass(frozen=True)
class FlacMetadataBlock:
    block_type: int
    payload: bytes


@dataclass(frozen=True)
class CarrierStrategy:
    source_path: Path
    carrier_path: Path
    name: str
    carrier_type: str
    technical_bytes: int
    recommended_bytes: int
    tools: tuple[str, ...] = ()
    note: str = ""
    spans: tuple[Span, ...] = ()


@dataclass
class PrepareReport:
    folder: Path
    mode: str
    recursive: bool
    files: list[MediaFile] = field(default_factory=list)
    unknown_files: list[MediaFile] = field(default_factory=list)
    strategies: list[CarrierStrategy] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)

    @property
    def technical_total(self) -> int:
        return sum(strategy.technical_bytes for strategy in self.strategies)

    @property
    def recommended_total(self) -> int:
        return sum(strategy.recommended_bytes for strategy in self.strategies)

    @property
    def required_tools(self) -> tuple[str, ...]:
        tools = {tool for strategy in self.strategies for tool in strategy.tools}
        return tuple(sorted(tools))


def classify_path(path: Path) -> str:
    suffix = path.suffix.lower()
    if suffix in VIDEO_EXTENSIONS:
        return "video"
    if suffix in AUDIO_EXTENSIONS:
        return "audio"
    if suffix in IMAGE_EXTENSIONS:
        return "image"
    return "unknown"


def iter_files(folder: Path, recursive: bool) -> Iterable[Path]:
    iterator = folder.rglob("*") if recursive else folder.iterdir()
    for path in iterator:
        if path.is_file():
            yield path


def discover_media(folder: Path, recursive: bool) -> tuple[list[MediaFile], list[MediaFile]]:
    media_files: list[MediaFile] = []
    unknown_files: list[MediaFile] = []

    for path in sorted(iter_files(folder, recursive), key=lambda item: str(item).lower()):
        try:
            size = path.stat().st_size
        except OSError:
            continue
        media = MediaFile(path=path, kind=classify_path(path), size=size)
        if media.kind == "unknown":
            unknown_files.append(media)
        else:
            media_files.append(media)

    return media_files, unknown_files


def parse_size(value: str) -> int:
    raw = value.strip()
    if not raw:
        raise argparse.ArgumentTypeError("size must not be empty")

    index = 0
    while index < len(raw) and (raw[index].isdigit() or raw[index] == "."):
        index += 1

    number_text = raw[:index]
    unit_text = raw[index:].strip().lower().replace(" ", "")
    if not number_text:
        raise argparse.ArgumentTypeError(f"missing size number: {value!r}")

    try:
        number = float(number_text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"invalid size number: {value!r}") from exc

    units = {
        "": 1,
        "b": 1,
        "k": 1024,
        "kb": 1024,
        "kib": 1024,
        "m": MIB,
        "mb": MIB,
        "mib": MIB,
        "g": GIB,
        "gb": GIB,
        "gib": GIB,
    }
    try:
        multiplier = units[unit_text]
    except KeyError as exc:
        raise argparse.ArgumentTypeError(f"unknown size unit: {unit_text!r}") from exc

    size = int(number * multiplier)
    if size <= 0:
        raise argparse.ArgumentTypeError("size must be greater than zero")
    return size


def require_crypto_backend() -> None:
    return None


def prompt_password(confirm: bool = False) -> str:
    password = getpass.getpass("Password: ")
    if not password:
        raise ValueError("password must not be empty")
    if confirm:
        repeated = getpass.getpass("Confirm password: ")
        if not hmac.compare_digest(password, repeated):
            raise ValueError("passwords do not match")
    return password


def compact_json(data: dict) -> bytes:
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode("utf-8")


def load_compact_json(data: bytes) -> dict:
    return json.loads(data.decode("utf-8"))


def derive_crypto_keys(
    password: str,
    salt: bytes,
    n: int = SCRYPT_N,
    r: int = SCRYPT_R,
    p: int = SCRYPT_P,
) -> CryptoKeys:
    key_material = hashlib.scrypt(
        password.encode("utf-8"),
        salt=salt,
        n=n,
        r=r,
        p=p,
        dklen=64,
        maxmem=SCRYPT_MAXMEM,
    )
    return CryptoKeys(aead_key=key_material[:32], nonce_key=key_material[32:])


def derive_block_nonce(keys: CryptoKeys, volume_id: bytes, block_index: int) -> bytes:
    message = volume_id + block_index.to_bytes(8, "big")
    return hmac.new(keys.nonce_key, message, hashlib.sha256).digest()[:NONCE_SIZE]


def encrypt_payload(
    plaintext: bytes,
    keys: CryptoKeys,
    volume_id: bytes,
    block_index: int,
    associated_data: bytes,
) -> bytes:
    require_crypto_backend()
    nonce = derive_block_nonce(keys, volume_id, block_index)
    return ChaCha20Poly1305(keys.aead_key).encrypt(nonce, plaintext, associated_data)


def decrypt_payload(
    ciphertext: bytes,
    keys: CryptoKeys,
    volume_id: bytes,
    block_index: int,
    associated_data: bytes,
) -> bytes:
    require_crypto_backend()
    nonce = derive_block_nonce(keys, volume_id, block_index)
    return ChaCha20Poly1305(keys.aead_key).decrypt(nonce, ciphertext, associated_data)


def build_superblock_plaintext(label: str, store: SpanStore) -> bytes:
    superblock = {
        "version": CRYPTO_FORMAT_VERSION,
        "label": label,
        "block_size": store.block_size,
        "raw_span_bytes": store.total_size,
        "usable_bytes": store.usable_size,
        "block_count": store.block_count,
        "metadata_block": FS_METADATA_BLOCK_INDEX,
        "first_data_block": FIRST_DATA_BLOCK_INDEX,
        "plaintext_block_size": store.block_size - AEAD_TAG_SIZE,
        "carrier_count": len({span.file_path.resolve() for span in store.spans}),
        "span_count": len(store.spans),
    }
    return compact_json(superblock)


def pack_encrypted_block(
    public_header: dict,
    plaintext: bytes,
    password: str,
    block_size: int,
    block_index: int,
) -> bytes:
    public_header = dict(public_header)
    public_header["version"] = CRYPTO_FORMAT_VERSION
    public_header_bytes = compact_json(public_header)

    header_prefix = CRYPTO_MAGIC + len(public_header_bytes).to_bytes(
        CRYPTO_HEADER_LENGTH_SIZE,
        "big",
    )
    associated_data = header_prefix + public_header_bytes
    ciphertext_length = block_size - len(associated_data)
    if ciphertext_length <= AEAD_TAG_SIZE:
        raise ValueError("block size is too small for encrypted metadata")

    plaintext_capacity = ciphertext_length - AEAD_TAG_SIZE
    if len(plaintext) > plaintext_capacity:
        raise ValueError("metadata does not fit in one encrypted block")

    salt = bytes.fromhex(public_header["salt"])
    volume_id = bytes.fromhex(public_header["volume_id"])
    keys = derive_crypto_keys(
        password,
        salt,
        n=public_header["kdf"]["n"],
        r=public_header["kdf"]["r"],
        p=public_header["kdf"]["p"],
    )
    padded_plaintext = plaintext + b"\0" * (plaintext_capacity - len(plaintext))
    ciphertext = encrypt_payload(
        padded_plaintext,
        keys,
        volume_id,
        block_index,
        associated_data,
    )
    encrypted_block = associated_data + ciphertext
    if len(encrypted_block) != block_size:
        raise ValueError("encrypted block size mismatch")
    return encrypted_block


def unpack_encrypted_block(
    encrypted_block: bytes,
    password: str,
    block_index: int,
) -> tuple[dict, bytes]:
    if len(encrypted_block) <= len(CRYPTO_MAGIC) + CRYPTO_HEADER_LENGTH_SIZE:
        raise ValueError("encrypted block is too small")
    if not encrypted_block.startswith(CRYPTO_MAGIC):
        raise ValueError("encrypted superblock magic not found")

    header_length_start = len(CRYPTO_MAGIC)
    header_length_end = header_length_start + CRYPTO_HEADER_LENGTH_SIZE
    public_header_length = int.from_bytes(
        encrypted_block[header_length_start:header_length_end],
        "big",
    )
    public_header_start = header_length_end
    public_header_end = public_header_start + public_header_length
    if public_header_end >= len(encrypted_block):
        raise ValueError("encrypted superblock header is invalid")

    associated_data = encrypted_block[:public_header_end]
    public_header = load_compact_json(encrypted_block[public_header_start:public_header_end])
    ciphertext = encrypted_block[public_header_end:]
    salt = bytes.fromhex(public_header["salt"])
    volume_id = bytes.fromhex(public_header["volume_id"])
    keys = derive_crypto_keys(
        password,
        salt,
        n=public_header["kdf"]["n"],
        r=public_header["kdf"]["r"],
        p=public_header["kdf"]["p"],
    )

    try:
        plaintext = decrypt_payload(
            ciphertext,
            keys,
            volume_id,
            block_index,
            associated_data,
        )
    except Exception as exc:
        if isinstance(exc, InvalidTag):
            raise ValueError("wrong password or corrupted encrypted superblock") from exc
        raise

    return public_header, plaintext.rstrip(b"\0")


def create_encrypted_superblock(store: SpanStore, label: str, password: str) -> bytes:
    if store.block_count <= FIRST_DATA_BLOCK_INDEX:
        raise ValueError("span store does not have enough usable blocks")

    public_header = {
        "kdf": {
            "name": "scrypt",
            "n": SCRYPT_N,
            "r": SCRYPT_R,
            "p": SCRYPT_P,
        },
        "salt": secrets.token_bytes(16).hex(),
        "volume_id": secrets.token_bytes(16).hex(),
        "aead": "ChaCha20-Poly1305",
    }
    return pack_encrypted_block(
        public_header,
        build_superblock_plaintext(label, store),
        password,
        store.block_size,
        SUPERBLOCK_BLOCK_INDEX,
    )


def decrypt_superblock(store: SpanStore, password: str) -> tuple[dict, dict]:
    encrypted_block = store.read_block(SUPERBLOCK_BLOCK_INDEX)
    public_header, plaintext = unpack_encrypted_block(
        encrypted_block,
        password,
        SUPERBLOCK_BLOCK_INDEX,
    )
    return public_header, load_compact_json(plaintext)


def open_encrypted_volume(store: SpanStore, password: str) -> EncryptedVolume:
    encrypted_block = store.read_block(SUPERBLOCK_BLOCK_INDEX)
    public_header, plaintext = unpack_encrypted_block(
        encrypted_block,
        password,
        SUPERBLOCK_BLOCK_INDEX,
    )
    superblock = load_compact_json(plaintext)
    salt = bytes.fromhex(public_header["salt"])
    volume_id = bytes.fromhex(public_header["volume_id"])
    keys = derive_crypto_keys(
        password,
        salt,
        n=public_header["kdf"]["n"],
        r=public_header["kdf"]["r"],
        p=public_header["kdf"]["p"],
    )
    return EncryptedVolume(
        store=store,
        public_header=public_header,
        superblock=superblock,
        keys=keys,
        volume_id=volume_id,
    )


def encrypted_block_associated_data(volume: EncryptedVolume, block_index: int) -> bytes:
    return b"MFSBLOCK" + volume.volume_id + block_index.to_bytes(8, "big")


def encrypt_volume_block(
    volume: EncryptedVolume,
    block_index: int,
    plaintext: bytes,
) -> bytes:
    if len(plaintext) > volume.plaintext_block_size:
        raise ValueError("plaintext block is too large")
    padded_plaintext = plaintext + b"\0" * (volume.plaintext_block_size - len(plaintext))
    return encrypt_payload(
        padded_plaintext,
        volume.keys,
        volume.volume_id,
        block_index,
        encrypted_block_associated_data(volume, block_index),
    )


def decrypt_volume_block(volume: EncryptedVolume, block_index: int) -> bytes:
    ciphertext = volume.store.read_block(block_index)
    try:
        return decrypt_payload(
            ciphertext,
            volume.keys,
            volume.volume_id,
            block_index,
            encrypted_block_associated_data(volume, block_index),
        )
    except InvalidTag as exc:
        raise ValueError(f"wrong password or corrupted encrypted block {block_index}") from exc


def write_volume_block(
    volume: EncryptedVolume,
    block_index: int,
    plaintext: bytes,
) -> None:
    volume.store.write_block(block_index, encrypt_volume_block(volume, block_index, plaintext))


def empty_fs_metadata(volume: EncryptedVolume) -> dict:
    return {
        "version": FS_FORMAT_VERSION,
        "created_at": int(time.time()),
        "files": {},
        "plaintext_block_size": volume.plaintext_block_size,
        "first_data_block": volume.superblock["first_data_block"],
    }


def load_fs_metadata(volume: EncryptedVolume) -> dict:
    plaintext = decrypt_volume_block(volume, volume.superblock["metadata_block"])
    metadata = load_compact_json(plaintext.rstrip(b"\0"))
    if metadata.get("version") != FS_FORMAT_VERSION:
        raise ValueError(f"unsupported filesystem metadata version: {metadata.get('version')!r}")
    return metadata


def save_fs_metadata(volume: EncryptedVolume, metadata: dict) -> None:
    encoded = compact_json(metadata)
    if len(encoded) > volume.plaintext_block_size:
        raise ValueError("filesystem metadata no longer fits in one block")
    write_volume_block(volume, volume.superblock["metadata_block"], encoded)


def format_minimal_filesystem(volume: EncryptedVolume) -> None:
    save_fs_metadata(volume, empty_fs_metadata(volume))


def validate_mediafs_name(name: str) -> str:
    normalized = name.strip().replace("\\", "/")
    if not normalized:
        raise ValueError("file name must not be empty")
    if normalized in {".", ".."}:
        raise ValueError("reserved file name")
    if "/" in normalized:
        raise ValueError("phase 5 filesystem is flat; nested paths are not supported yet")
    return normalized


def resolve_mediafs_name(metadata: dict, name: str) -> str:
    name = validate_mediafs_name(name)
    if name in metadata["files"]:
        return name
    folded = name.casefold()
    for existing_name in metadata["files"]:
        if existing_name.casefold() == folded:
            return existing_name
    raise ValueError(f"file not found: {name}")


def mediafs_name_exists(metadata: dict, name: str) -> bool:
    try:
        resolve_mediafs_name(metadata, name)
    except ValueError:
        return False
    return True


def used_data_blocks(metadata: dict) -> set[int]:
    used: set[int] = set()
    for entry in metadata["files"].values():
        used.update(entry["blocks"])
    return used


def allocate_data_blocks(volume: EncryptedVolume, metadata: dict, count: int) -> list[int]:
    if count < 0:
        raise ValueError("block count must not be negative")
    if count == 0:
        return []
    used = used_data_blocks(metadata)
    blocks: list[int] = []
    for block_index in range(volume.superblock["first_data_block"], volume.superblock["block_count"]):
        if block_index in used:
            continue
        blocks.append(block_index)
        if len(blocks) == count:
            return blocks
    raise ValueError("not enough free blocks")


def put_mediafs_file(volume: EncryptedVolume, source_path: Path, name: str) -> dict:
    name = validate_mediafs_name(name)
    if not source_path.exists() or not source_path.is_file():
        raise ValueError(f"source file does not exist: {source_path}")

    metadata = load_fs_metadata(volume)
    if mediafs_name_exists(metadata, name):
        raise ValueError(f"file already exists: {name}")

    file_size = source_path.stat().st_size
    block_count = (file_size + volume.plaintext_block_size - 1) // volume.plaintext_block_size
    blocks = allocate_data_blocks(volume, metadata, block_count)

    with source_path.open("rb") as source:
        for block_index in blocks:
            chunk = source.read(volume.plaintext_block_size)
            write_volume_block(volume, block_index, chunk)

    entry = {
        "size": file_size,
        "blocks": blocks,
        "created_at": int(time.time()),
        "updated_at": int(time.time()),
    }
    metadata["files"][name] = entry
    save_fs_metadata(volume, metadata)
    volume.store.flush()
    return entry


def get_mediafs_file(volume: EncryptedVolume, name: str, output_path: Path) -> dict:
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    try:
        entry = metadata["files"][resolve_mediafs_name(metadata, name)]
    except ValueError as exc:
        raise ValueError(f"file not found: {name}") from exc
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")

    output_path.parent.mkdir(parents=True, exist_ok=True)
    remaining = entry["size"]
    with output_path.open("wb") as output:
        for block_index in entry["blocks"]:
            plaintext = decrypt_volume_block(volume, block_index)
            chunk = plaintext[: min(remaining, volume.plaintext_block_size)]
            output.write(chunk)
            remaining -= len(chunk)
            if remaining == 0:
                break
    return entry


def remove_mediafs_file(volume: EncryptedVolume, name: str) -> dict:
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    try:
        entry = metadata["files"].pop(resolve_mediafs_name(metadata, name))
    except ValueError as exc:
        raise ValueError(f"file not found: {name}") from exc
    save_fs_metadata(volume, metadata)
    volume.store.flush()
    return entry


def list_mediafs_files(volume: EncryptedVolume) -> dict:
    return load_fs_metadata(volume)


def read_mediafs_file_bytes(volume: EncryptedVolume, name: str) -> bytes:
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    try:
        entry = metadata["files"][resolve_mediafs_name(metadata, name)]
    except ValueError as exc:
        raise ValueError(f"file not found: {name}") from exc

    chunks: list[bytes] = []
    remaining = entry["size"]
    for block_index in entry["blocks"]:
        plaintext = decrypt_volume_block(volume, block_index)
        chunk = plaintext[: min(remaining, volume.plaintext_block_size)]
        chunks.append(chunk)
        remaining -= len(chunk)
        if remaining == 0:
            break
    return b"".join(chunks)


def write_mediafs_file_bytes(volume: EncryptedVolume, name: str, data: bytes) -> dict:
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    try:
        storage_name = resolve_mediafs_name(metadata, name)
    except ValueError:
        storage_name = name
    old_entry = metadata["files"].get(storage_name)
    if old_entry is not None:
        del metadata["files"][storage_name]

    block_count = (len(data) + volume.plaintext_block_size - 1) // volume.plaintext_block_size
    blocks = allocate_data_blocks(volume, metadata, block_count)
    for index, block_index in enumerate(blocks):
        start = index * volume.plaintext_block_size
        chunk = data[start : start + volume.plaintext_block_size]
        write_volume_block(volume, block_index, chunk)

    now = int(time.time())
    entry = {
        "size": len(data),
        "blocks": blocks,
        "created_at": old_entry["created_at"] if old_entry else now,
        "updated_at": now,
    }
    metadata["files"][storage_name] = entry
    save_fs_metadata(volume, metadata)
    volume.store.flush()
    return entry


def resize_mediafs_file(volume: EncryptedVolume, name: str, size: int) -> dict:
    if size < 0:
        raise ValueError("file size must not be negative")
    current = read_mediafs_file_bytes(volume, name) if mediafs_file_exists(volume, name) else b""
    if size < len(current):
        data = current[:size]
    else:
        data = current + b"\0" * (size - len(current))
    return write_mediafs_file_bytes(volume, name, data)


def mediafs_file_exists(volume: EncryptedVolume, name: str) -> bool:
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    return mediafs_name_exists(metadata, name)


def rename_mediafs_file(volume: EncryptedVolume, old_name: str, new_name: str, replace: bool) -> dict:
    old_name = validate_mediafs_name(old_name)
    new_name = validate_mediafs_name(new_name)
    metadata = load_fs_metadata(volume)
    try:
        old_storage_name = resolve_mediafs_name(metadata, old_name)
    except ValueError:
        raise ValueError(f"file not found: {old_name}")
    try:
        existing_new_name = resolve_mediafs_name(metadata, new_name)
    except ValueError:
        existing_new_name = None
    if existing_new_name is not None and not replace:
        raise ValueError(f"file already exists: {new_name}")
    entry = metadata["files"].pop(old_storage_name)
    if existing_new_name is not None:
        metadata["files"].pop(existing_new_name)
    entry["updated_at"] = int(time.time())
    metadata["files"][new_name] = entry
    save_fs_metadata(volume, metadata)
    volume.store.flush()
    return entry


def slice_mediafs_file(volume: EncryptedVolume, name: str, offset: int, length: int) -> bytes:
    if offset < 0 or length < 0:
        raise ValueError("offset and length must not be negative")
    data = read_mediafs_file_bytes(volume, name)
    return data[offset : offset + length]


def patch_mediafs_file(
    volume: EncryptedVolume,
    name: str,
    patch: bytes,
    offset: int,
    write_to_end_of_file: bool = False,
) -> int:
    if offset < 0:
        raise ValueError("offset must not be negative")
    current = read_mediafs_file_bytes(volume, name) if mediafs_file_exists(volume, name) else b""
    if write_to_end_of_file:
        offset = len(current)
    if offset > len(current):
        current += b"\0" * (offset - len(current))
    updated = current[:offset] + patch
    if offset + len(patch) < len(current):
        updated += current[offset + len(patch) :]
    write_mediafs_file_bytes(volume, name, updated)
    return len(patch)


def win_operation(fn):
    name = fn.__name__

    @wraps(fn)
    def wrapper(self, *args, **kwargs):
        head = args[0] if args else None
        tail = args[1:] if args else ()
        try:
            with self._thread_lock:
                result = fn(self, *args, **kwargs)
        except Exception as exc:
            logging.info(f" NOK | {name:20} | {head!r:20} | {tail!r:20} | {exc!r}")
            raise
        logging.info(f" OK! | {name:20} | {head!r:20} | {tail!r:20} | {result!r}")
        return result

    return wrapper


class MountedMediaContext:
    def __init__(self, name: str | None):
        self.name = name

    @property
    def is_root(self) -> bool:
        return self.name is None

    def __repr__(self) -> str:
        return "MountedMediaContext:/" if self.is_root else f"MountedMediaContext:{self.name}"


def windows_path_to_media_name(file_name: str) -> str | None:
    path = PureWindowsPath(file_name)
    if str(path) in {"\\", "/"}:
        return None
    parts = [part for part in path.parts if part not in {"\\", "/"}]
    if len(parts) != 1:
        raise ValueError("only root-level files are supported in this phase")
    return validate_mediafs_name(parts[0])


def create_media_file_system(
    mountpoint: str,
    folder: Path,
    password: str,
    label: str = DEFAULT_VOLUME_LABEL,
    recursive: bool = True,
    block_size: int = DEFAULT_BLOCK_SIZE,
    verbose: bool = True,
    debug: bool = False,
):
    winfspy = importlib.import_module("winfspy")
    security_descriptor_module = importlib.import_module(
        "winfspy.plumbing.security_descriptor"
    )
    win32_filetime_module = importlib.import_module("winfspy.plumbing.win32_filetime")

    BaseFileSystemOperations = getattr(winfspy, "BaseFileSystemOperations")
    CREATE_FILE_CREATE_OPTIONS = getattr(winfspy, "CREATE_FILE_CREATE_OPTIONS")
    FILE_ATTRIBUTE = getattr(winfspy, "FILE_ATTRIBUTE")
    FileSystem = getattr(winfspy, "FileSystem")
    NTStatusAccessDenied = getattr(winfspy, "NTStatusAccessDenied")
    NTStatusDirectoryNotEmpty = getattr(winfspy, "NTStatusDirectoryNotEmpty")
    NTStatusEndOfFile = getattr(winfspy, "NTStatusEndOfFile")
    NTStatusMediaWriteProtected = getattr(winfspy, "NTStatusMediaWriteProtected")
    NTStatusNotADirectory = getattr(winfspy, "NTStatusNotADirectory")
    NTStatusObjectNameCollision = getattr(winfspy, "NTStatusObjectNameCollision")
    NTStatusObjectNameNotFound = getattr(winfspy, "NTStatusObjectNameNotFound")
    enable_debug_log = getattr(winfspy, "enable_debug_log")
    SecurityDescriptor = getattr(security_descriptor_module, "SecurityDescriptor")
    filetime_now = getattr(win32_filetime_module, "filetime_now")

    if debug:
        enable_debug_log()
    if verbose:
        logging.basicConfig(stream=sys.stdout, level=logging.INFO)

    store = open_span_store(folder, recursive, block_size)
    volume = open_encrypted_volume(store, password)

    class MediaFileSystemOperations(BaseFileSystemOperations):
        def __init__(self):
            super().__init__()
            self.volume = volume
            self.read_only = False
            self._thread_lock = threading.Lock()
            self._default_sd = SecurityDescriptor.from_string(DEFAULT_SDDL)
            self._volume_info = {
                "total_size": volume.superblock["usable_bytes"],
                "free_size": self._free_size_unlocked(),
                "volume_label": label[:31],
            }

        def _metadata_unlocked(self) -> dict:
            return load_fs_metadata(self.volume)

        def _free_size_unlocked(self) -> int:
            metadata = load_fs_metadata(self.volume)
            used = len(used_data_blocks(metadata))
            data_blocks = max(0, self.volume.superblock["block_count"] - FIRST_DATA_BLOCK_INDEX)
            return max(0, data_blocks - used) * self.volume.plaintext_block_size

        def _file_info_unlocked(self, name: str | None) -> dict:
            now = filetime_now()
            if name is None:
                return {
                    "file_attributes": FILE_ATTRIBUTE.FILE_ATTRIBUTE_DIRECTORY,
                    "allocation_size": 0,
                    "file_size": 0,
                    "creation_time": now,
                    "last_access_time": now,
                    "last_write_time": now,
                    "change_time": now,
                    "index_number": 0,
                }

            metadata = self._metadata_unlocked()
            try:
                storage_name = resolve_mediafs_name(metadata, name)
                entry = metadata["files"][storage_name]
            except ValueError as exc:
                raise NTStatusObjectNameNotFound() from exc
            size = entry["size"]
            allocation_size = (
                (size + self.volume.store.block_size - 1)
                // self.volume.store.block_size
                * self.volume.store.block_size
            )
            return {
                "file_attributes": FILE_ATTRIBUTE.FILE_ATTRIBUTE_ARCHIVE,
                "allocation_size": allocation_size,
                "file_size": size,
                "creation_time": now,
                "last_access_time": now,
                "last_write_time": now,
                "change_time": now,
                "index_number": abs(hash(storage_name)) & 0xFFFFFFFF,
            }

        def _ensure_file_unlocked(self, name: str) -> None:
            if not mediafs_file_exists(self.volume, name):
                raise NTStatusObjectNameNotFound()

        @win_operation
        def get_volume_info(self):
            self._volume_info["free_size"] = self._free_size_unlocked()
            return self._volume_info

        @win_operation
        def set_volume_label(self, volume_label):
            self._volume_info["volume_label"] = volume_label[:31]

        @win_operation
        def get_security_by_name(self, file_name):
            try:
                name = windows_path_to_media_name(file_name)
            except ValueError as exc:
                raise NTStatusObjectNameNotFound() from exc
            if name is not None:
                self._ensure_file_unlocked(name)
                attributes = FILE_ATTRIBUTE.FILE_ATTRIBUTE_ARCHIVE
            else:
                attributes = FILE_ATTRIBUTE.FILE_ATTRIBUTE_DIRECTORY
            return attributes, self._default_sd.handle, self._default_sd.size

        @win_operation
        def create(
            self,
            file_name,
            create_options,
            granted_access,
            file_attributes,
            security_descriptor,
            allocation_size,
        ):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            try:
                name = windows_path_to_media_name(file_name)
            except ValueError as exc:
                raise NTStatusAccessDenied() from exc
            if name is None:
                raise NTStatusObjectNameCollision()
            if create_options & CREATE_FILE_CREATE_OPTIONS.FILE_DIRECTORY_FILE:
                raise NTStatusAccessDenied()
            if mediafs_file_exists(self.volume, name):
                raise NTStatusObjectNameCollision()
            # Windows may pass a large allocation hint here. The encrypted store
            # allocates blocks lazily on actual size/write operations.
            write_mediafs_file_bytes(self.volume, name, b"")
            return MountedMediaContext(name)

        @win_operation
        def open(self, file_name, create_options, granted_access):
            try:
                name = windows_path_to_media_name(file_name)
            except ValueError as exc:
                raise NTStatusObjectNameNotFound() from exc
            if name is not None:
                self._ensure_file_unlocked(name)
            return MountedMediaContext(name)

        @win_operation
        def close(self, file_context):
            pass

        @win_operation
        def get_security(self, file_context):
            return self._default_sd

        @win_operation
        def set_security(self, file_context, security_information, modification_descriptor):
            if self.read_only:
                raise NTStatusMediaWriteProtected()

        @win_operation
        def get_file_info(self, file_context):
            return self._file_info_unlocked(file_context.name)

        @win_operation
        def set_basic_info(
            self,
            file_context,
            file_attributes,
            creation_time,
            last_access_time,
            last_write_time,
            change_time,
            file_info,
        ) -> dict:
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            return self._file_info_unlocked(file_context.name)

        @win_operation
        def set_file_size(self, file_context, new_size, set_allocation_size):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            if file_context.is_root:
                raise NTStatusAccessDenied()
            resize_mediafs_file(self.volume, file_context.name, new_size)

        @win_operation
        def can_delete(self, file_context, file_name):
            if file_context.is_root:
                metadata = self._metadata_unlocked()
                if metadata["files"]:
                    raise NTStatusDirectoryNotEmpty()

        @win_operation
        def read_directory(self, file_context, marker):
            if not file_context.is_root:
                raise NTStatusNotADirectory()
            entries = [
                {"file_name": ".", **self._file_info_unlocked(None)},
                {"file_name": "..", **self._file_info_unlocked(None)},
            ]
            metadata = self._metadata_unlocked()
            for name in metadata["files"]:
                entries.append({"file_name": name, **self._file_info_unlocked(name)})
            entries = sorted(entries, key=lambda item: item["file_name"])
            if marker is None:
                return entries
            for index, entry in enumerate(entries):
                if entry["file_name"] == marker:
                    return entries[index + 1 :]
            return []

        @win_operation
        def get_dir_info_by_name(self, file_context, file_name):
            if not file_context.is_root:
                raise NTStatusNotADirectory()
            name = validate_mediafs_name(file_name)
            return {"file_name": name, **self._file_info_unlocked(name)}

        @win_operation
        def read(self, file_context, offset, length):
            if file_context.is_root:
                raise NTStatusAccessDenied()
            data = slice_mediafs_file(self.volume, file_context.name, offset, length)
            if not data and length and offset >= self._file_info_unlocked(file_context.name)["file_size"]:
                raise NTStatusEndOfFile()
            return data

        @win_operation
        def write(self, file_context, buffer, offset, write_to_end_of_file, constrained_io):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            if file_context.is_root:
                raise NTStatusAccessDenied()
            if constrained_io:
                size = self._file_info_unlocked(file_context.name)["file_size"]
                if offset >= size:
                    return 0
                buffer = buffer[: max(0, min(len(buffer), size - offset))]
            return patch_mediafs_file(
                self.volume,
                file_context.name,
                bytes(buffer),
                offset,
                write_to_end_of_file=write_to_end_of_file,
            )

        @win_operation
        def cleanup(self, file_context, file_name, flags):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            if file_context.is_root:
                return
            fsp_cleanup_delete = 0x01
            if flags & fsp_cleanup_delete:
                try:
                    remove_mediafs_file(self.volume, file_context.name)
                except ValueError:
                    raise NTStatusObjectNameNotFound()

        @win_operation
        def overwrite(
            self,
            file_context,
            file_attributes,
            replace_file_attributes,
            allocation_size,
        ):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            if file_context.is_root:
                raise NTStatusAccessDenied()
            write_mediafs_file_bytes(self.volume, file_context.name, b"\0" * allocation_size)

        @win_operation
        def rename(self, file_context, file_name, new_file_name, replace_if_exists):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            if file_context.is_root:
                raise NTStatusAccessDenied()
            try:
                old_name = windows_path_to_media_name(file_name)
                new_name = windows_path_to_media_name(new_file_name)
                if old_name is None or new_name is None:
                    raise ValueError("cannot rename root")
                rename_mediafs_file(self.volume, old_name, new_name, replace_if_exists)
                file_context.name = new_name
            except ValueError as exc:
                raise NTStatusAccessDenied() from exc

        @win_operation
        def flush(self, file_context):
            self.volume.store.flush()

    mount_path = Path(mountpoint)
    is_drive = mount_path.parent == mount_path
    reject_irp_prior_to_transact0 = not is_drive
    operations = MediaFileSystemOperations()
    return FileSystem(
        str(mount_path),
        operations,
        sector_size=512,
        sectors_per_allocation_unit=8,
        volume_creation_time=filetime_now(),
        volume_serial_number=0,
        file_info_timeout=1000,
        case_sensitive_search=0,
        case_preserved_names=1,
        unicode_on_disk=1,
        persistent_acls=1,
        post_cleanup_when_modified_only=1,
        um_file_context_is_user_context2=1,
        file_system_name="MediaFS",
        debug=debug,
        reject_irp_prior_to_transact0=reject_irp_prior_to_transact0,
    )


def read_flac_metadata(path: Path) -> tuple[list[FlacMetadataBlock], int]:
    blocks: list[FlacMetadataBlock] = []

    with path.open("rb") as handle:
        if handle.read(4) != b"fLaC":
            raise ValueError(f"not a native FLAC file: {path}")

        while True:
            header = handle.read(FLAC_METADATA_HEADER_SIZE)
            if len(header) != FLAC_METADATA_HEADER_SIZE:
                raise ValueError(f"truncated FLAC metadata: {path}")

            is_last = bool(header[0] & 0x80)
            block_type = header[0] & 0x7F
            block_length = int.from_bytes(header[1:4], "big")
            payload = handle.read(block_length)
            if len(payload) != block_length:
                raise ValueError(f"truncated FLAC metadata block: {path}")

            blocks.append(FlacMetadataBlock(block_type=block_type, payload=payload))
            if is_last:
                return blocks, handle.tell()


def capture_carrier_identity(span: Span) -> CarrierIdentity:
    try:
        size = span.file_path.stat().st_size
    except OSError as exc:
        raise ValueError(f"cannot stat carrier: {span.file_path}") from exc

    if span.offset < 0 or span.length <= 0:
        raise ValueError(f"invalid span bounds: {span.carrier_id}")
    if span.offset + span.length > size:
        raise ValueError(f"span extends beyond carrier size: {span.carrier_id}")

    marker = "unknown"
    if span.carrier_type == "flac-padding":
        try:
            with span.file_path.open("rb") as handle:
                marker = handle.read(4).decode("ascii", errors="replace")
        except OSError as exc:
            raise ValueError(f"cannot read carrier marker: {span.file_path}") from exc
        if marker != "fLaC":
            raise ValueError(f"FLAC padding span is not in a FLAC file: {span.file_path}")

    return CarrierIdentity(path=span.file_path.resolve(), size=size, marker=marker)


def iter_padding_block_lengths(
    total_size: int,
    block_size: int = DEFAULT_BLOCK_SIZE,
) -> Iterable[int]:
    if block_size <= 0:
        raise ValueError("block size must be greater than zero")
    if total_size % block_size != 0:
        raise ValueError("padding size must be a multiple of the logical block size")

    max_aligned_block_size = (FLAC_MAX_METADATA_BLOCK_SIZE // block_size) * block_size
    if max_aligned_block_size <= 0:
        raise ValueError("logical block size is too large for FLAC metadata blocks")

    remaining = total_size
    while remaining:
        padding_block_size = min(remaining, max_aligned_block_size)
        yield padding_block_size
        remaining -= padding_block_size


def write_flac_metadata_block(
    handle,
    block_type: int,
    payload_length: int,
    is_last: bool,
    payload: bytes | None = None,
) -> None:
    if payload_length > FLAC_MAX_METADATA_BLOCK_SIZE:
        raise ValueError("FLAC metadata block payload is too large")

    first_byte = block_type | (0x80 if is_last else 0)
    handle.write(bytes([first_byte]))
    handle.write(payload_length.to_bytes(3, "big"))

    if payload is None:
        remaining = payload_length
        zero_chunk = b"\0" * min(COPY_BUFFER_SIZE, payload_length)
        while remaining:
            chunk_size = min(remaining, len(zero_chunk))
            handle.write(zero_chunk[:chunk_size])
            remaining -= chunk_size
    else:
        if len(payload) != payload_length:
            raise ValueError("payload length does not match metadata header length")
        handle.write(payload)


def copy_stream_range(source, target, start_offset: int) -> None:
    source.seek(start_offset)
    while True:
        chunk = source.read(COPY_BUFFER_SIZE)
        if not chunk:
            return
        target.write(chunk)


def create_flac_padding_copy(input_path: Path, output_path: Path, padding_size: int) -> tuple[Span, ...]:
    """Copy a FLAC and append new legal PADDING blocks before audio frames."""
    if input_path.resolve() == output_path.resolve():
        raise ValueError("input and output must be different paths")
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")

    blocks, audio_start = read_flac_metadata(input_path)
    if not blocks:
        raise ValueError(f"FLAC file has no metadata blocks: {input_path}")
    if blocks[0].block_type != 0:
        raise ValueError(f"first FLAC metadata block is not STREAMINFO: {input_path}")

    padding_lengths = tuple(iter_padding_block_lengths(padding_size))
    output_path.parent.mkdir(parents=True, exist_ok=True)

    with input_path.open("rb") as source, output_path.open("wb") as target:
        target.write(b"fLaC")

        for block in blocks:
            write_flac_metadata_block(
                target,
                block.block_type,
                len(block.payload),
                is_last=False,
                payload=block.payload,
            )

        for index, block_length in enumerate(padding_lengths):
            write_flac_metadata_block(
                target,
                1,
                block_length,
                is_last=index == len(padding_lengths) - 1,
            )

        copy_stream_range(source, target, audio_start)

    all_spans = parse_flac_padding_spans(output_path)
    created_spans = all_spans[-len(padding_lengths) :]
    created_span_bytes = sum(span.length for span in created_spans)
    if created_span_bytes != padding_size:
        raise ValueError(
            "created FLAC padding does not match requested size: "
            f"{created_span_bytes} != {padding_size}"
        )
    return created_spans


def parse_flac_padding_spans(path: Path) -> tuple[Span, ...]:
    """Return existing FLAC PADDING metadata blocks as fixed writable spans."""
    spans: list[Span] = []

    try:
        with path.open("rb") as handle:
            if handle.read(4) != b"fLaC":
                return ()

            offset = 4
            block_index = 0
            while True:
                header = handle.read(4)
                if len(header) != 4:
                    return tuple(spans)

                is_last = bool(header[0] & 0x80)
                block_type = header[0] & 0x7F
                block_length = int.from_bytes(header[1:4], "big")
                payload_offset = offset + 4

                if block_type == 1 and block_length > 0:
                    spans.append(
                        Span(
                            file_path=path,
                            offset=payload_offset,
                            length=block_length,
                            carrier_type="flac-padding",
                            carrier_id=f"{path.name}:padding:{block_index}",
                        )
                    )

                handle.seek(block_length, 1)
                offset = payload_offset + block_length
                block_index += 1

                if is_last:
                    return tuple(spans)
    except OSError:
        return ()


def clamp(value: int, lower: int, upper: int) -> int:
    return max(lower, min(value, upper))


def with_unique_name(path: Path, used_paths: set[Path]) -> Path:
    candidate = path
    index = 2
    while candidate.resolve() in used_paths:
        candidate = path.with_name(f"{path.stem} {index}{path.suffix}")
        index += 1
    used_paths.add(candidate.resolve())
    return candidate


def estimate_flac_padding_copy(media: MediaFile) -> CarrierStrategy:
    technical = clamp(media.size // 2, 64 * MIB, 2 * GIB)
    recommended = clamp(media.size // 4, 32 * MIB, 512 * MIB)
    return CarrierStrategy(
        source_path=media.path,
        carrier_path=media.path.with_name(f"{media.path.stem} audio master.flac"),
        name="Prepared FLAC padding copy",
        carrier_type="flac-padding",
        technical_bytes=technical,
        recommended_bytes=min(recommended, technical),
        tools=("ffmpeg", "metaflac"),
        note="Preparation would create/copy a FLAC and add a legal PADDING block.",
    )


def estimate_video_remux(media: MediaFile) -> CarrierStrategy:
    technical = clamp(media.size // 4, 128 * MIB, 2 * GIB)
    recommended = clamp(media.size // 10, 64 * MIB, 768 * MIB)
    return CarrierStrategy(
        source_path=media.path,
        carrier_path=media.path.with_name(f"{media.path.stem} archive.mkv"),
        name="Conservative video remux with opaque region",
        carrier_type="mkv-void",
        technical_bytes=technical,
        recommended_bytes=min(recommended, technical),
        tools=("ffmpeg", "mkvmerge"),
        note="Dry-run estimate for a remuxed carrier with MKV Void or equivalent padding.",
    )


def estimate_video_audio_extract(media: MediaFile) -> CarrierStrategy:
    technical = clamp(media.size // 8, 64 * MIB, 1 * GIB)
    recommended = clamp(media.size // 12, 32 * MIB, 512 * MIB)
    return CarrierStrategy(
        source_path=media.path,
        carrier_path=media.path.with_name(f"{media.path.stem} soundtrack.flac"),
        name="Extracted audio FLAC padding carrier",
        carrier_type="flac-padding",
        technical_bytes=technical,
        recommended_bytes=min(recommended, technical),
        tools=("ffmpeg", "metaflac"),
        note="Audio would be extracted before mount time, then wrapped as a FLAC carrier.",
    )


def estimate_aggressive_video_proxy(media: MediaFile) -> CarrierStrategy:
    technical = max(0, int(media.size * 0.70))
    recommended = max(0, int(media.size * 0.50))
    return CarrierStrategy(
        source_path=media.path,
        carrier_path=media.path.with_name(f"{media.path.stem} 480p.mkv"),
        name="Aggressive low-bitrate 480p/460p proxy carrier",
        carrier_type="mkv-void",
        technical_bytes=technical,
        recommended_bytes=min(recommended, technical),
        tools=("ffmpeg", "mkvmerge"),
        note=(
            "Opt-in quality-loss mode: re-encode a smaller proxy copy and use the "
            "saved byte budget for legal carrier regions. Originals stay untouched."
        ),
    )


def estimate_image_private_chunk(media: MediaFile) -> CarrierStrategy:
    technical = clamp(media.size // 10, 1 * MIB, 32 * MIB)
    recommended = clamp(media.size // 20, 1 * MIB, 8 * MIB)
    return CarrierStrategy(
        source_path=media.path,
        carrier_path=media.path.with_name(f"{media.path.stem} edited{media.path.suffix}"),
        name="Small private image chunk",
        carrier_type="image-private-chunk",
        technical_bytes=technical,
        recommended_bytes=min(recommended, technical),
        tools=("exiftool",),
        note="Supplemental capacity only; large image private chunks become obvious quickly.",
    )


def build_strategies(media_files: list[MediaFile], mode: str) -> list[CarrierStrategy]:
    strategies: list[CarrierStrategy] = []

    for media in media_files:
        if media.kind == "audio":
            if media.path.suffix.lower() == ".flac":
                spans = parse_flac_padding_spans(media.path)
                if spans:
                    span_bytes = sum(span.length for span in spans)
                    strategies.append(
                        CarrierStrategy(
                            source_path=media.path,
                            carrier_path=media.path,
                            name="Existing FLAC padding spans",
                            carrier_type="flac-padding",
                            technical_bytes=span_bytes,
                            recommended_bytes=span_bytes,
                            note="Read-only discovery of PADDING blocks already present.",
                            spans=spans,
                        )
                    )
                strategies.append(estimate_flac_padding_copy(media))
            else:
                strategies.append(estimate_flac_padding_copy(media))

        elif media.kind == "video":
            if mode == "aggressive":
                strategies.append(estimate_aggressive_video_proxy(media))
            else:
                strategies.append(estimate_video_remux(media))
            strategies.append(estimate_video_audio_extract(media))

        elif media.kind == "image":
            strategies.append(estimate_image_private_chunk(media))

    used_generated_paths = {
        media.path.resolve() for media in media_files
    }
    unique_strategies: list[CarrierStrategy] = []
    for strategy in strategies:
        if strategy.carrier_path.resolve() == strategy.source_path.resolve():
            unique_strategies.append(strategy)
            continue
        unique_strategies.append(
            CarrierStrategy(
                source_path=strategy.source_path,
                carrier_path=with_unique_name(strategy.carrier_path, used_generated_paths),
                name=strategy.name,
                carrier_type=strategy.carrier_type,
                technical_bytes=strategy.technical_bytes,
                recommended_bytes=strategy.recommended_bytes,
                tools=strategy.tools,
                note=strategy.note,
                spans=strategy.spans,
            )
        )

    return unique_strategies


def build_prepare_report(folder: Path, mode: str, recursive: bool) -> PrepareReport:
    media_files, unknown_files = discover_media(folder, recursive)
    report = PrepareReport(
        folder=folder,
        mode=mode,
        recursive=recursive,
        files=media_files,
        unknown_files=unknown_files,
    )
    report.strategies = build_strategies(media_files, mode)

    if mode == "aggressive":
        report.warnings.append(
            "Aggressive mode is a dry-run estimate for quality-loss proxy copies; "
            "no files are changed by prepare."
        )
    if unknown_files:
        report.warnings.append(
            f"{len(unknown_files)} unknown file(s) were ignored by extension-only scanning."
        )
    if not media_files:
        report.warnings.append("No supported media files were found.")

    return report


def discover_existing_spans(folder: Path, recursive: bool) -> tuple[Span, ...]:
    media_files, _unknown_files = discover_media(folder, recursive)
    spans: list[Span] = []
    for media in media_files:
        if media.path.suffix.lower() == ".flac":
            spans.extend(parse_flac_padding_spans(media.path))
    return tuple(sorted(spans, key=lambda span: (str(span.file_path).lower(), span.offset)))


def open_span_store(folder: Path, recursive: bool, block_size: int) -> SpanStore:
    return SpanStore(discover_existing_spans(folder, recursive), block_size=block_size)


def format_bytes(size: int) -> str:
    if size >= GIB:
        return f"{size / GIB:.2f} GiB"
    if size >= MIB:
        return f"{size / MIB:.2f} MiB"
    if size >= 1024:
        return f"{size / 1024:.2f} KiB"
    return f"{size} B"


def format_path(path: Path) -> str:
    return str(path)


def print_report(report: PrepareReport) -> None:
    print("MediaFS prepare report")
    print(f"Folder: {format_path(report.folder)}")
    print(f"Mode: {report.mode}")
    print(f"Recursive: {'yes' if report.recursive else 'no'}")
    print(f"Recognized media files: {len(report.files)}")
    print(f"Carrier strategies: {len(report.strategies)}")
    print(f"Technical max: {format_bytes(report.technical_total)}")
    print(f"Recommended max: {format_bytes(report.recommended_total)}")

    if report.required_tools:
        print(f"Required tools: {', '.join(report.required_tools)}")
    else:
        print("Required tools: none for discovered existing spans")

    if report.warnings:
        print()
        print("Warnings:")
        for warning in report.warnings:
            print(f"  - {warning}")

    print()
    print("Strategies:")
    if not report.strategies:
        print("  (none)")
        return

    for strategy in report.strategies:
        print(f"  Source: {format_path(strategy.source_path)}")
        print(f"    Strategy: {strategy.name}")
        print(f"    Carrier: {format_path(strategy.carrier_path)}")
        print(f"    Type: {strategy.carrier_type}")
        print(f"    Technical writable: {format_bytes(strategy.technical_bytes)}")
        print(f"    Recommended writable: {format_bytes(strategy.recommended_bytes)}")
        if strategy.tools:
            print(f"    Tools: {', '.join(strategy.tools)}")
        if strategy.spans:
            print(f"    Existing spans: {len(strategy.spans)}")
            for span in strategy.spans:
                print(
                    "      - "
                    f"{span.carrier_id}: offset={span.offset}, length={format_bytes(span.length)}"
                )
        if strategy.note:
            print(f"    Note: {strategy.note}")


def prepare_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    report = build_prepare_report(folder, args.mode, args.recursive)
    print_report(report)
    return 0


def flac_add_padding_command(args: argparse.Namespace) -> int:
    input_path = Path(args.input).expanduser().resolve()
    output_path = Path(args.output).expanduser().resolve()

    if not input_path.exists():
        raise SystemExit(f"Input FLAC does not exist: {input_path}")
    if not input_path.is_file():
        raise SystemExit(f"Input is not a file: {input_path}")

    try:
        spans = create_flac_padding_copy(input_path, output_path, args.padding_size)
    except (OSError, ValueError, FileExistsError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Created FLAC padding carrier")
    print(f"Input: {format_path(input_path)}")
    print(f"Output: {format_path(output_path)}")
    print(f"Requested padding: {format_bytes(args.padding_size)}")
    print(f"Created padding spans: {len(spans)}")
    print(f"Created padding total: {format_bytes(sum(span.length for span in spans))}")
    for span in spans:
        print(
            "  - "
            f"{span.carrier_id}: offset={span.offset}, length={format_bytes(span.length)}"
        )
    return 0


def span_info_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    try:
        store = SpanStore(
            discover_existing_spans(folder, args.recursive),
            block_size=args.block_size,
        )
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc

    print("MediaFS span store")
    print(f"Folder: {format_path(folder)}")
    print(f"Recursive: {'yes' if args.recursive else 'no'}")
    print(f"Block size: {format_bytes(store.block_size)}")
    print(f"Spans: {len(store.spans)}")
    print(f"Raw span bytes: {format_bytes(store.total_size)}")
    print(f"Usable bytes: {format_bytes(store.usable_size)}")
    print(f"Logical blocks: {store.block_count}")

    if not store.spans:
        print()
        print("No existing writable spans found.")
        return 0

    print()
    print("Span map:")
    logical_offset = 0
    for index, span in enumerate(store.spans):
        print(f"  [{index}] {span.carrier_id}")
        print(f"      File: {format_path(span.file_path)}")
        print(f"      Carrier offset: {span.offset}")
        print(f"      Logical offset: {logical_offset}")
        print(f"      Length: {format_bytes(span.length)}")
        print(f"      Type: {span.carrier_type}")
        logical_offset += span.length

    return 0


def crypto_format_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")
    if not args.yes:
        raise SystemExit(
            "crypto-format writes encrypted metadata into logical block 0; "
            "rerun with --yes to confirm"
        )

    try:
        store = open_span_store(folder, args.recursive, args.block_size)
        password = prompt_password(confirm=True)
        encrypted_superblock = create_encrypted_superblock(store, args.label, password)
        store.write_block(SUPERBLOCK_BLOCK_INDEX, encrypted_superblock)
        volume = open_encrypted_volume(store, password)
        format_minimal_filesystem(volume)
        store.flush()
    except (OSError, RuntimeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Formatted encrypted MediaFS metadata")
    print(f"Folder: {format_path(folder)}")
    print(f"Label: {args.label}")
    print(f"Block size: {format_bytes(store.block_size)}")
    print(f"Usable bytes: {format_bytes(store.usable_size)}")
    print(f"Logical blocks: {store.block_count}")
    print("Superblock: logical block 0")
    print("Filesystem metadata: logical block 1")
    print(f"First data block: {FIRST_DATA_BLOCK_INDEX}")
    return 0


def crypto_open_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    try:
        store = open_span_store(folder, args.recursive, args.block_size)
        password = prompt_password(confirm=False)
        public_header, superblock = decrypt_superblock(store, password)
    except (OSError, RuntimeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Opened encrypted MediaFS metadata")
    print(f"Folder: {format_path(folder)}")
    print(f"Label: {superblock['label']}")
    print(f"Format version: {superblock['version']}")
    print(f"AEAD: {public_header['aead']}")
    print(f"KDF: {public_header['kdf']['name']}")
    print(f"Block size: {format_bytes(superblock['block_size'])}")
    print(f"Usable bytes: {format_bytes(superblock['usable_bytes'])}")
    print(f"Logical blocks: {superblock['block_count']}")
    print(f"First data block: {superblock['first_data_block']}")
    print(f"Spans at format time: {superblock['span_count']}")
    print(f"Carriers at format time: {superblock['carrier_count']}")
    return 0


def open_volume_from_args(args: argparse.Namespace) -> EncryptedVolume:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")
    store = open_span_store(folder, args.recursive, args.block_size)
    password = prompt_password(confirm=False)
    return open_encrypted_volume(store, password)


def fs_ls_command(args: argparse.Namespace) -> int:
    try:
        volume = open_volume_from_args(args)
        metadata = list_mediafs_files(volume)
    except (OSError, RuntimeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    files = metadata["files"]
    print("MediaFS files")
    print(f"Count: {len(files)}")
    if not files:
        print("  (empty)")
        return 0

    for name in sorted(files):
        entry = files[name]
        print(
            f"  {name}  size={format_bytes(entry['size'])}  "
            f"blocks={len(entry['blocks'])}"
        )
    return 0


def fs_put_command(args: argparse.Namespace) -> int:
    source_path = Path(args.source).expanduser().resolve()
    name = args.name or source_path.name
    try:
        volume = open_volume_from_args(args)
        entry = put_mediafs_file(volume, source_path, name)
    except (OSError, RuntimeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Stored file in MediaFS")
    print(f"Name: {validate_mediafs_name(name)}")
    print(f"Size: {format_bytes(entry['size'])}")
    print(f"Blocks: {len(entry['blocks'])}")
    return 0


def fs_get_command(args: argparse.Namespace) -> int:
    output_path = Path(args.output).expanduser().resolve()
    try:
        volume = open_volume_from_args(args)
        entry = get_mediafs_file(volume, args.name, output_path)
    except (OSError, RuntimeError, ValueError, FileExistsError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Extracted file from MediaFS")
    print(f"Name: {validate_mediafs_name(args.name)}")
    print(f"Output: {format_path(output_path)}")
    print(f"Size: {format_bytes(entry['size'])}")
    return 0


def fs_rm_command(args: argparse.Namespace) -> int:
    try:
        volume = open_volume_from_args(args)
        entry = remove_mediafs_file(volume, args.name)
    except (OSError, RuntimeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Removed file from MediaFS")
    print(f"Name: {validate_mediafs_name(args.name)}")
    print(f"Freed blocks: {len(entry['blocks'])}")
    return 0


def mount_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    try:
        password = prompt_password(confirm=False)
        fs = create_media_file_system(
            args.mountpoint,
            folder,
            password,
            label=args.label,
            recursive=args.recursive,
            block_size=args.block_size,
            verbose=args.verbose,
            debug=args.debug,
        )
    except ImportError as exc:
        raise SystemExit(
            "winfspy is required for mounting; install WinFsp and the Python winfspy package"
        ) from exc
    except (OSError, RuntimeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    try:
        print(f"Starting MediaFS from {folder}")
        fs.start()
        print(f"Mounted at {args.mountpoint}. Press Enter or Ctrl+C to stop.")
        try:
            input()
        except (EOFError, KeyboardInterrupt):
            pass
    finally:
        print("Stopping MediaFS")
        fs.stop()
        print("MediaFS stopped")
    return 0


def add_volume_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("folder", help="folder containing prepared carrier files")
    parser.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    parser.add_argument(
        "--block-size",
        type=parse_size,
        default=DEFAULT_BLOCK_SIZE,
        help="logical block size, default 4096",
    )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="mediafs",
        description="Prepare and inspect media carrier candidates for MediaFS.",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    prepare = subparsers.add_parser(
        "prepare",
        help="scan a media folder and estimate carrier capacity without modifying files",
    )
    prepare.add_argument("folder", help="folder containing source media files")
    prepare.add_argument(
        "--mode",
        choices=("conservative", "aggressive"),
        default="conservative",
        help="capacity planning mode; aggressive estimates quality-loss proxy video copies",
    )
    prepare.add_argument(
        "--aggressive",
        action="store_true",
        help="shortcut for --mode aggressive",
    )
    prepare.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    prepare.set_defaults(func=prepare_command)

    flac_add_padding = subparsers.add_parser(
        "flac-add-padding",
        help="copy a FLAC and append legal PADDING metadata blocks",
    )
    flac_add_padding.add_argument("input", help="source native FLAC file")
    flac_add_padding.add_argument("output", help="new FLAC file to create")
    flac_add_padding.add_argument(
        "--padding-size",
        required=True,
        type=parse_size,
        help="padding payload to add, e.g. 64MiB, 512MiB, 1GiB",
    )
    flac_add_padding.set_defaults(func=flac_add_padding_command)

    span_info = subparsers.add_parser(
        "span-info",
        help="inspect existing carrier spans as one logical block store",
    )
    span_info.add_argument("folder", help="folder containing prepared carrier files")
    span_info.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    span_info.add_argument(
        "--block-size",
        type=parse_size,
        default=DEFAULT_BLOCK_SIZE,
        help="logical block size, default 4096",
    )
    span_info.set_defaults(func=span_info_command)

    crypto_format = subparsers.add_parser(
        "crypto-format",
        help="write encrypted authenticated metadata into logical block 0",
    )
    crypto_format.add_argument("folder", help="folder containing prepared carrier files")
    crypto_format.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    crypto_format.add_argument(
        "--block-size",
        type=parse_size,
        default=DEFAULT_BLOCK_SIZE,
        help="logical block size, default 4096",
    )
    crypto_format.add_argument(
        "--label",
        default="MediaFS",
        help="encrypted volume label",
    )
    crypto_format.add_argument(
        "--yes",
        action="store_true",
        help="confirm writing encrypted metadata into the first logical block",
    )
    crypto_format.set_defaults(func=crypto_format_command)

    crypto_open = subparsers.add_parser(
        "crypto-open",
        help="decrypt and authenticate the encrypted metadata superblock",
    )
    crypto_open.add_argument("folder", help="folder containing prepared carrier files")
    crypto_open.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    crypto_open.add_argument(
        "--block-size",
        type=parse_size,
        default=DEFAULT_BLOCK_SIZE,
        help="logical block size, default 4096",
    )
    crypto_open.set_defaults(func=crypto_open_command)

    fs_ls = subparsers.add_parser(
        "fs-ls",
        help="list files stored in the encrypted minimal filesystem",
    )
    add_volume_arguments(fs_ls)
    fs_ls.set_defaults(func=fs_ls_command)

    fs_put = subparsers.add_parser(
        "fs-put",
        help="store a host file in the encrypted minimal filesystem",
    )
    add_volume_arguments(fs_put)
    fs_put.add_argument("source", help="host file to store")
    fs_put.add_argument(
        "--name",
        help="flat MediaFS file name; defaults to the source file name",
    )
    fs_put.set_defaults(func=fs_put_command)

    fs_get = subparsers.add_parser(
        "fs-get",
        help="extract a file from the encrypted minimal filesystem",
    )
    add_volume_arguments(fs_get)
    fs_get.add_argument("name", help="flat MediaFS file name to extract")
    fs_get.add_argument("output", help="new host output file to create")
    fs_get.set_defaults(func=fs_get_command)

    fs_rm = subparsers.add_parser(
        "fs-rm",
        help="remove a file from the encrypted minimal filesystem",
    )
    add_volume_arguments(fs_rm)
    fs_rm.add_argument("name", help="flat MediaFS file name to remove")
    fs_rm.set_defaults(func=fs_rm_command)

    mount = subparsers.add_parser(
        "mount",
        help="mount the encrypted flat filesystem through WinFsp",
    )
    mount.add_argument("folder", help="folder containing prepared carrier files")
    mount.add_argument("mountpoint", help="drive or directory mount point, e.g. X:")
    mount.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    mount.add_argument(
        "--block-size",
        type=parse_size,
        default=DEFAULT_BLOCK_SIZE,
        help="logical block size, default 4096",
    )
    mount.add_argument(
        "--label",
        default=DEFAULT_VOLUME_LABEL,
        help="mounted volume label",
    )
    mount.add_argument(
        "--verbose",
        action="store_true",
        help="enable WinFsp operation logging",
    )
    mount.add_argument(
        "--debug",
        action="store_true",
        help="enable WinFsp debug logging",
    )
    mount.set_defaults(func=mount_command)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if getattr(args, "aggressive", False):
        args.mode = "aggressive"
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
