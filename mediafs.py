"""Preparation and carrier discovery CLI for the media-backed disk prototype.

This is the new implementation entrypoint. It does not mount a filesystem yet;
`blobfs.py` remains a working WinFsp reference while this file builds the
media preparation, span discovery, and capacity-estimation layers.
"""

from __future__ import annotations

import argparse
import bisect
import getpass
import hashlib
import hmac
import importlib
import logging
import json
import mmap
import os
import secrets
import subprocess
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
FLAC_MEDIAFS_APPLICATION_ID = b"MFS1"
WAV_HEADER_SIZE = 44
WAV_MAX_RIFF_SIZE = 0xFFFFFFFF
MP4_MAX_BOX_SIZE = 0xFFFFFFFF
MEDIAFS_MP4_UUID = bytes.fromhex("7f4f8d6f8f5b4f7aa6b04fd4a6d4d601")
EBML_HEADER_ID = bytes.fromhex("1A45DFA3")
MKV_SEGMENT_ID = bytes.fromhex("18538067")
MKV_VOID_ID = bytes.fromhex("EC")
MKV_TRACKS_ID = bytes.fromhex("1654AE6B")
MKV_TRACK_ENTRY_ID = bytes.fromhex("AE")
MKV_TRACK_NUMBER_ID = bytes.fromhex("D7")
MKV_TRACK_TYPE_ID = bytes.fromhex("83")
MKV_CODEC_ID_ID = bytes.fromhex("86")
MKV_TRACK_NAME_ID = bytes.fromhex("536E")
MKV_CLUSTER_ID = bytes.fromhex("1F43B675")
MKV_SIMPLE_BLOCK_ID = bytes.fromhex("A3")
MKV_BLOCK_GROUP_ID = bytes.fromhex("A0")
MKV_BLOCK_ID = bytes.fromhex("A1")
MKV_PCM_STORAGE_TRACK_NAMES = (
    "translation pcm",
    "commentary pcm",
    "alternate pcm",
)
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
GENERATED_SOURCE_SUFFIXES = (
    " archive",
    " audio master",
    " soundtrack",
    " 480p",
    " 460p",
    " 480p.proxy.tmp",
    " 460p.proxy.tmp",
    " proxy.tmp",
    " edited",
)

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
        self._span_starts: list[int] = []
        running = 0
        for span in self.spans:
            self._span_starts.append(running)
            running += span.length
        self.total_size = running
        self.usable_size = (self.total_size // block_size) * block_size
        self.block_count = self.usable_size // block_size
        self.identity_spans: dict[tuple[Path, str], Span] = {}
        self.identities: dict[tuple[Path, str], CarrierIdentity] = {}
        for span in self.spans:
            key = (span.file_path.resolve(), span.carrier_type)
            if key not in self.identities:
                self.identity_spans[key] = span
                self.identities[key] = capture_carrier_identity(span)
        self._validated = False
        self._handles: dict[Path, object] = {}

    def validate(self) -> None:
        if self._validated:
            return
        for key, identity in self.identities.items():
            span = self.identity_spans[key]
            current = capture_carrier_identity(span)
            if current != identity:
                raise ValueError(f"carrier changed since span store creation: {span.file_path}")
        self._validated = True

    def _handle_for(self, path: Path):
        resolved = path.resolve()
        handle = self._handles.get(resolved)
        if handle is None:
            handle = path.open("r+b")
            self._handles[resolved] = handle
        return handle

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
        idx = bisect.bisect_right(self._span_starts, offset) - 1
        span_count = len(self.spans)

        while remaining > 0 and 0 <= idx < span_count:
            span = self.spans[idx]
            span_start = self._span_starts[idx]
            span_offset = max(0, offset - span_start)
            available = span.length - span_offset
            if available <= 0:
                idx += 1
                continue
            chunk_length = min(remaining, available)
            locations.append(
                SpanLocation(span=span, span_offset=span_offset, length=chunk_length)
            )
            remaining -= chunk_length
            offset += chunk_length
            idx += 1

        if remaining > 0:
            raise ValueError("span store mapping failed before satisfying I/O")
        return tuple(locations)

    def read(self, offset: int, length: int) -> bytes:
        self.validate()
        chunks: list[bytes] = []
        for location in self.locate(offset, length):
            handle = self._handle_for(location.span.file_path)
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
            handle = self._handle_for(location.span.file_path)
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
        for handle in self._handles.values():
            handle.flush()
            os.fsync(handle.fileno())

    def close(self) -> None:
        for handle in self._handles.values():
            handle.close()
        self._handles.clear()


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


@dataclass(frozen=True)
class PlannedCarrier:
    strategy: CarrierStrategy
    planned_bytes: int
    capacity_basis: str


@dataclass
class PreparationPlan:
    folder: Path
    mode: str
    recursive: bool
    requested_bytes: int
    capacity_basis: str
    selected: list[PlannedCarrier] = field(default_factory=list)
    skipped: list[CarrierStrategy] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)

    @property
    def planned_total(self) -> int:
        return sum(carrier.planned_bytes for carrier in self.selected)

    @property
    def gap(self) -> int:
        return max(0, self.requested_bytes - self.planned_total)

    @property
    def required_tools(self) -> tuple[str, ...]:
        tools = {tool for carrier in self.selected for tool in carrier.strategy.tools}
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
    if superblock.get("block_size") != store.block_size:
        raise ValueError("current block size does not match formatted volume")
    if superblock.get("block_count") != store.block_count:
        raise ValueError("current span set does not match formatted volume block count")
    if superblock.get("span_count") != len(store.spans):
        raise ValueError("current span set does not match formatted volume span count")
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


def normalize_created_mediafs_name(name: str) -> str:
    name = validate_mediafs_name(name)
    stem, dot, suffix = name.partition(".")
    if dot and name.upper() == name and stem and suffix:
        return name.lower()
    return name


def resolve_mediafs_name(metadata: dict, name: str) -> str:
    name = validate_mediafs_name(name)
    if name in metadata["files"]:
        return name
    folded = name.casefold()
    for existing_name in metadata["files"]:
        if existing_name.casefold() == folded:
            return existing_name
    raise ValueError(f"file not found: {name}")


def compress_block_extents(blocks: list[int]) -> list[list[int]]:
    if not blocks:
        return []

    extents: list[list[int]] = []
    start = blocks[0]
    previous = blocks[0]
    length = 1
    for block_index in blocks[1:]:
        if block_index == previous + 1:
            length += 1
        else:
            extents.append([start, length])
            start = block_index
            length = 1
        previous = block_index
    extents.append([start, length])
    return extents


def iter_entry_blocks(entry: dict):
    if "extents" in entry:
        for start, length in entry["extents"]:
            yield from range(start, start + length)
        return
    yield from entry.get("blocks", [])


def entry_block_count(entry: dict) -> int:
    if "extents" in entry:
        return sum(length for _start, length in entry["extents"])
    return len(entry.get("blocks", []))


def entry_blocks(entry: dict) -> list[int]:
    return list(iter_entry_blocks(entry))


def update_entry_blocks(entry: dict, blocks: list[int]) -> None:
    entry.pop("blocks", None)
    entry["extents"] = compress_block_extents(blocks)


def mediafs_name_exists(metadata: dict, name: str) -> bool:
    try:
        resolve_mediafs_name(metadata, name)
    except ValueError:
        return False
    return True


def used_data_blocks(metadata: dict) -> set[int]:
    used: set[int] = set()
    for entry in metadata["files"].values():
        used.update(iter_entry_blocks(entry))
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
        "extents": compress_block_extents(blocks),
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
        for block_index in iter_entry_blocks(entry):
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
    for block_index in iter_entry_blocks(entry):
        plaintext = decrypt_volume_block(volume, block_index)
        chunk = plaintext[: min(remaining, volume.plaintext_block_size)]
        chunks.append(chunk)
        remaining -= len(chunk)
        if remaining == 0:
            break
    return b"".join(chunks)


def read_file_range_from_blocks(
    volume: EncryptedVolume,
    blocks: list[int],
    file_size: int,
    offset: int,
    length: int,
) -> bytes:
    if offset < 0 or length < 0:
        raise ValueError("offset and length must not be negative")
    if length == 0 or offset >= file_size:
        return b""

    plaintext_block_size = volume.plaintext_block_size
    end = min(file_size, offset + length)
    chunks: list[bytes] = []
    cursor = offset
    while cursor < end:
        file_block_index = cursor // plaintext_block_size
        if file_block_index >= len(blocks):
            break
        block_offset = cursor % plaintext_block_size
        chunk_size = min(end - cursor, plaintext_block_size - block_offset)
        plaintext = decrypt_volume_block(volume, blocks[file_block_index])
        chunks.append(plaintext[block_offset : block_offset + chunk_size])
        cursor += chunk_size
    return b"".join(chunks)


def write_file_range_to_blocks(
    volume: EncryptedVolume,
    blocks: list[int],
    offset: int,
    data: bytes,
) -> None:
    if offset < 0:
        raise ValueError("offset must not be negative")
    if not data:
        return

    plaintext_block_size = volume.plaintext_block_size
    cursor = offset
    data_offset = 0
    while data_offset < len(data):
        file_block_index = cursor // plaintext_block_size
        block_offset = cursor % plaintext_block_size
        chunk_size = min(len(data) - data_offset, plaintext_block_size - block_offset)
        block_index = blocks[file_block_index]
        chunk = data[data_offset : data_offset + chunk_size]

        if block_offset == 0 and chunk_size == plaintext_block_size:
            write_volume_block(volume, block_index, chunk)
        else:
            try:
                plaintext = bytearray(decrypt_volume_block(volume, block_index))
            except ValueError:
                plaintext = bytearray(plaintext_block_size)
            plaintext[block_offset : block_offset + chunk_size] = chunk
            write_volume_block(volume, block_index, bytes(plaintext))

        cursor += chunk_size
        data_offset += chunk_size


def write_mediafs_file_bytes(
    volume: EncryptedVolume,
    name: str,
    data: bytes,
    *,
    flush: bool = True,
) -> dict:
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
        "extents": compress_block_extents(blocks),
        "created_at": old_entry["created_at"] if old_entry else now,
        "updated_at": now,
    }
    metadata["files"][storage_name] = entry
    save_fs_metadata(volume, metadata)
    if flush:
        volume.store.flush()
    return entry


def resize_mediafs_file(
    volume: EncryptedVolume,
    name: str,
    size: int,
    *,
    flush: bool = True,
) -> dict:
    if size < 0:
        raise ValueError("file size must not be negative")
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    try:
        storage_name = resolve_mediafs_name(metadata, name)
    except ValueError:
        storage_name = name

    now = int(time.time())
    entry = metadata["files"].get(storage_name)
    if entry is None:
        entry = {
            "size": 0,
            "extents": [],
            "created_at": now,
            "updated_at": now,
        }
        metadata["files"][storage_name] = entry

    old_size = entry["size"]
    blocks = entry_blocks(entry)
    old_block_count = len(blocks)
    new_block_count = (size + volume.plaintext_block_size - 1) // volume.plaintext_block_size

    if new_block_count < old_block_count:
        blocks = blocks[:new_block_count]
    elif new_block_count > old_block_count:
        new_blocks = allocate_data_blocks(volume, metadata, new_block_count - old_block_count)
        blocks.extend(new_blocks)

    if size > old_size and blocks:
        zero_start = old_size
        zero_end = min(size, ((old_size // volume.plaintext_block_size) + 1) * volume.plaintext_block_size)
        if zero_end > zero_start:
            write_file_range_to_blocks(volume, blocks, zero_start, b"\0" * (zero_end - zero_start))

    entry["size"] = size
    entry["updated_at"] = now
    update_entry_blocks(entry, blocks)
    save_fs_metadata(volume, metadata)
    if flush:
        volume.store.flush()
    return entry


def mediafs_file_exists(volume: EncryptedVolume, name: str) -> bool:
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    return mediafs_name_exists(metadata, name)


def rename_mediafs_file(
    volume: EncryptedVolume,
    old_name: str,
    new_name: str,
    replace: bool,
    *,
    flush: bool = True,
) -> dict:
    old_name = validate_mediafs_name(old_name)
    new_name = normalize_created_mediafs_name(new_name)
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
    if flush:
        volume.store.flush()
    return entry


def slice_mediafs_file(volume: EncryptedVolume, name: str, offset: int, length: int) -> bytes:
    if offset < 0 or length < 0:
        raise ValueError("offset and length must not be negative")
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    try:
        entry = metadata["files"][resolve_mediafs_name(metadata, name)]
    except ValueError as exc:
        raise ValueError(f"file not found: {name}") from exc
    return read_file_range_from_blocks(volume, entry_blocks(entry), entry["size"], offset, length)


def patch_mediafs_file(
    volume: EncryptedVolume,
    name: str,
    patch: bytes,
    offset: int,
    write_to_end_of_file: bool = False,
    *,
    flush: bool = True,
) -> int:
    if offset < 0:
        raise ValueError("offset must not be negative")
    name = validate_mediafs_name(name)
    metadata = load_fs_metadata(volume)
    try:
        storage_name = resolve_mediafs_name(metadata, name)
        entry = metadata["files"][storage_name]
        current_size = entry["size"]
    except ValueError:
        storage_name = name
        current_size = 0

    if write_to_end_of_file:
        offset = current_size
    new_size = max(current_size, offset + len(patch))
    if new_size != current_size or storage_name not in metadata["files"]:
        resize_mediafs_file(volume, storage_name, new_size, flush=False)
        metadata = load_fs_metadata(volume)
        storage_name = resolve_mediafs_name(metadata, storage_name)
        entry = metadata["files"][storage_name]

    write_file_range_to_blocks(volume, entry_blocks(entry), offset, patch)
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
    def __init__(
        self,
        name: str | None,
        size: int = 0,
        blocks: list[int] | None = None,
        created_at: int | None = None,
    ):
        self.name = name
        self.size = size
        self.blocks = blocks or []
        self.created_at = created_at or int(time.time())
        self.updated_at = self.created_at
        self.metadata_dirty = False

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
    include_pcm: bool = False,
    include_mp4_free: bool = False,
    include_mp4_uuid: bool = False,
    include_mkv_void: bool = False,
    include_mkv_pcm: bool = False,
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

    store = open_span_store(
        folder,
        recursive,
        block_size,
        include_pcm=include_pcm,
        include_mp4_free=include_mp4_free,
        include_mp4_uuid=include_mp4_uuid,
        include_mkv_void=include_mkv_void,
        include_mkv_pcm=include_mkv_pcm,
    )
    volume = open_encrypted_volume(store, password)

    class MediaFileSystemOperations(BaseFileSystemOperations):
        def __init__(self):
            super().__init__()
            self.volume = volume
            self.read_only = False
            self._thread_lock = threading.Lock()
            self._default_sd = SecurityDescriptor.from_string(DEFAULT_SDDL)
            self._metadata = load_fs_metadata(self.volume)
            self._used_blocks = used_data_blocks(self._metadata)
            self._volume_info = {
                "total_size": volume.superblock["usable_bytes"],
                "free_size": self._free_size_unlocked(),
                "volume_label": label[:31],
            }

        def _metadata_unlocked(self) -> dict:
            return self._metadata

        def _free_size_unlocked(self) -> int:
            data_blocks = max(0, self.volume.superblock["block_count"] - FIRST_DATA_BLOCK_INDEX)
            return max(0, data_blocks - len(self._used_blocks)) * self.volume.plaintext_block_size

        def _allocate_blocks_unlocked(self, count: int) -> list[int]:
            if count < 0:
                raise ValueError("block count must not be negative")
            blocks: list[int] = []
            for block_index in range(
                self.volume.superblock["first_data_block"],
                self.volume.superblock["block_count"],
            ):
                if block_index in self._used_blocks:
                    continue
                self._used_blocks.add(block_index)
                blocks.append(block_index)
                if len(blocks) == count:
                    return blocks
            raise ValueError("not enough free blocks")

        def _release_blocks_unlocked(self, blocks: list[int]) -> None:
            for block_index in blocks:
                self._used_blocks.discard(block_index)

        def _context_from_name_unlocked(self, name: str) -> MountedMediaContext:
            storage_name = resolve_mediafs_name(self._metadata, name)
            entry = self._metadata["files"][storage_name]
            return MountedMediaContext(
                storage_name,
                size=entry["size"],
                blocks=entry_blocks(entry),
                created_at=entry.get("created_at"),
            )

        def _save_context_unlocked(self, file_context: MountedMediaContext, flush: bool = False) -> None:
            if file_context.is_root or not file_context.metadata_dirty:
                if flush:
                    self.volume.store.flush()
                return
            self._metadata["files"][file_context.name] = {
                "size": file_context.size,
                "extents": compress_block_extents(file_context.blocks),
                "created_at": file_context.created_at,
                "updated_at": file_context.updated_at,
            }
            save_fs_metadata(self.volume, self._metadata)
            file_context.metadata_dirty = False
            if flush:
                self.volume.store.flush()

        def _resize_context_unlocked(self, file_context: MountedMediaContext, size: int) -> None:
            if size < 0:
                raise ValueError("file size must not be negative")
            old_block_count = len(file_context.blocks)
            new_block_count = (
                (size + self.volume.plaintext_block_size - 1)
                // self.volume.plaintext_block_size
            )
            if new_block_count < old_block_count:
                self._release_blocks_unlocked(file_context.blocks[new_block_count:])
                file_context.blocks = file_context.blocks[:new_block_count]
            elif new_block_count > old_block_count:
                file_context.blocks.extend(
                    self._allocate_blocks_unlocked(new_block_count - old_block_count)
                )
            file_context.size = size
            file_context.updated_at = int(time.time())
            file_context.metadata_dirty = True
            self._metadata["files"][file_context.name] = {
                "size": file_context.size,
                "extents": compress_block_extents(file_context.blocks),
                "created_at": file_context.created_at,
                "updated_at": file_context.updated_at,
            }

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

            try:
                storage_name = resolve_mediafs_name(self._metadata, name)
                entry = self._metadata["files"][storage_name]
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
            if not mediafs_name_exists(self._metadata, name):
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
            name = normalize_created_mediafs_name(name)
            if create_options & CREATE_FILE_CREATE_OPTIONS.FILE_DIRECTORY_FILE:
                raise NTStatusAccessDenied()
            if mediafs_name_exists(self._metadata, name):
                raise NTStatusObjectNameCollision()
            context = MountedMediaContext(name)
            context.metadata_dirty = True
            self._save_context_unlocked(context, flush=False)
            return context

        @win_operation
        def open(self, file_name, create_options, granted_access):
            try:
                name = windows_path_to_media_name(file_name)
            except ValueError as exc:
                raise NTStatusObjectNameNotFound() from exc
            if name is not None:
                return self._context_from_name_unlocked(name)
            return MountedMediaContext(None)

        @win_operation
        def close(self, file_context):
            if not file_context.is_root:
                self._save_context_unlocked(file_context, flush=False)
                self.volume.store.flush()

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
            if set_allocation_size:
                return
            self._resize_context_unlocked(file_context, new_size)

        @win_operation
        def can_delete(self, file_context, file_name):
            if file_context.is_root:
                if self._metadata["files"]:
                    raise NTStatusDirectoryNotEmpty()

        @win_operation
        def read_directory(self, file_context, marker):
            if not file_context.is_root:
                raise NTStatusNotADirectory()
            entries = [
                {"file_name": ".", **self._file_info_unlocked(None)},
                {"file_name": "..", **self._file_info_unlocked(None)},
            ]
            for name in self._metadata["files"]:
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
            data = read_file_range_from_blocks(
                self.volume,
                file_context.blocks,
                file_context.size,
                offset,
                length,
            )
            if not data and length and offset >= file_context.size:
                raise NTStatusEndOfFile()
            return data

        @win_operation
        def write(self, file_context, buffer, offset, write_to_end_of_file, constrained_io):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            if file_context.is_root:
                raise NTStatusAccessDenied()
            if constrained_io:
                size = file_context.size
                if offset >= size:
                    return 0
                buffer = buffer[: max(0, min(len(buffer), size - offset))]
            if write_to_end_of_file:
                offset = file_context.size
            end_offset = offset + len(buffer)
            if end_offset > file_context.size:
                self._resize_context_unlocked(file_context, end_offset)
            write_file_range_to_blocks(
                self.volume,
                file_context.blocks,
                offset,
                bytes(buffer),
            )
            file_context.updated_at = int(time.time())
            file_context.metadata_dirty = True
            return len(buffer)

        @win_operation
        def cleanup(self, file_context, file_name, flags):
            if self.read_only:
                raise NTStatusMediaWriteProtected()
            if file_context.is_root:
                return
            fsp_cleanup_delete = 0x01
            if flags & fsp_cleanup_delete:
                try:
                    storage_name = resolve_mediafs_name(self._metadata, file_context.name)
                    entry = self._metadata["files"].pop(storage_name)
                    self._release_blocks_unlocked(entry_blocks(entry))
                    save_fs_metadata(self.volume, self._metadata)
                    file_context.name = None
                    file_context.blocks = []
                    file_context.size = 0
                    file_context.metadata_dirty = False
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
            self._resize_context_unlocked(file_context, 0)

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
                new_name = normalize_created_mediafs_name(new_name)
                old_storage_name = resolve_mediafs_name(self._metadata, old_name)
                try:
                    existing_new_name = resolve_mediafs_name(self._metadata, new_name)
                except ValueError:
                    existing_new_name = None
                if existing_new_name is not None and not replace_if_exists:
                    raise ValueError(f"file already exists: {new_name}")
                entry = self._metadata["files"].pop(old_storage_name)
                if existing_new_name is not None:
                    replaced = self._metadata["files"].pop(existing_new_name)
                    self._release_blocks_unlocked(entry_blocks(replaced))
                self._metadata["files"][new_name] = entry
                save_fs_metadata(self.volume, self._metadata)
                file_context.name = new_name
                file_context.metadata_dirty = False
            except ValueError as exc:
                raise NTStatusAccessDenied() from exc

        @win_operation
        def flush(self, file_context):
            self._save_context_unlocked(file_context, flush=False)
            self.volume.store.flush()

    mount_path = Path(mountpoint)
    is_drive = mount_path.parent == mount_path
    reject_irp_prior_to_transact0 = not is_drive
    operations = MediaFileSystemOperations()
    file_system = FileSystem(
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
    setattr(file_system, "_mediafs_store", volume.store)
    return file_system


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
    if span.carrier_type in {"flac-padding", "flac-application"}:
        try:
            with span.file_path.open("rb") as handle:
                marker = handle.read(4).decode("ascii", errors="replace")
        except OSError as exc:
            raise ValueError(f"cannot read carrier marker: {span.file_path}") from exc
        if marker != "fLaC":
            raise ValueError(f"FLAC span is not in a FLAC file: {span.file_path}")
    elif span.carrier_type == "wav-pcm":
        try:
            with span.file_path.open("rb") as handle:
                riff = handle.read(4)
                handle.seek(8)
                wave = handle.read(4)
        except OSError as exc:
            raise ValueError(f"cannot read carrier marker: {span.file_path}") from exc
        marker = f"{riff.decode('ascii', errors='replace')}/{wave.decode('ascii', errors='replace')}"
        if marker != "RIFF/WAVE":
            raise ValueError(f"WAV PCM span is not in a RIFF/WAVE file: {span.file_path}")
    elif span.carrier_type == "mp4-free":
        try:
            with span.file_path.open("rb") as handle:
                box_size = int.from_bytes(handle.read(4), "big")
                box_type = handle.read(4)
        except OSError as exc:
            raise ValueError(f"cannot read carrier marker: {span.file_path}") from exc
        marker = box_type.decode("ascii", errors="replace")
        if box_size < 8 or marker not in {"ftyp", "free", "skip"}:
            raise ValueError(f"MP4 free span is not in an MP4-like file: {span.file_path}")
    elif span.carrier_type == "mp4-uuid":
        try:
            with span.file_path.open("rb") as handle:
                box_size = int.from_bytes(handle.read(4), "big")
                box_type = handle.read(4)
        except OSError as exc:
            raise ValueError(f"cannot read carrier marker: {span.file_path}") from exc
        marker = box_type.decode("ascii", errors="replace")
        if box_size < 24 or marker not in {"ftyp", "uuid"}:
            raise ValueError(f"MP4 uuid span is not in an MP4-like file: {span.file_path}")
    elif span.carrier_type in {"mkv-void", "mkv-pcm-track"}:
        try:
            with span.file_path.open("rb") as handle:
                marker = handle.read(4).hex()
        except OSError as exc:
            raise ValueError(f"cannot read carrier marker: {span.file_path}") from exc
        if marker.lower() != EBML_HEADER_ID.hex().lower():
            raise ValueError(f"MKV span is not in an EBML file: {span.file_path}")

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


def iter_flac_application_writable_lengths(
    total_size: int,
    block_size: int = DEFAULT_BLOCK_SIZE,
) -> Iterable[int]:
    if block_size <= 0:
        raise ValueError("block size must be greater than zero")
    if total_size <= 0:
        raise ValueError("application payload size must be greater than zero")
    if total_size % block_size != 0:
        raise ValueError("application payload size must be a multiple of the logical block size")

    max_writable_block_size = (
        (FLAC_MAX_METADATA_BLOCK_SIZE - len(FLAC_MEDIAFS_APPLICATION_ID)) // block_size
    ) * block_size
    if max_writable_block_size <= 0:
        raise ValueError("logical block size is too large for FLAC application blocks")

    remaining = total_size
    while remaining:
        writable_size = min(remaining, max_writable_block_size)
        yield writable_size
        remaining -= writable_size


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
    """Copy a FLAC and append legal APPLICATION metadata blocks before audio frames."""
    if input_path.resolve() == output_path.resolve():
        raise ValueError("input and output must be different paths")
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")

    blocks, audio_start = read_flac_metadata(input_path)
    if not blocks:
        raise ValueError(f"FLAC file has no metadata blocks: {input_path}")
    if blocks[0].block_type != 0:
        raise ValueError(f"first FLAC metadata block is not STREAMINFO: {input_path}")

    application_lengths = tuple(iter_flac_application_writable_lengths(padding_size))
    output_path.parent.mkdir(parents=True, exist_ok=True)

    with input_path.open("rb") as source, output_path.open("wb") as target:
        target.write(b"fLaC")

        for block in blocks:
            if block.block_type == 1:
                continue
            if (
                block.block_type == 2
                and block.payload.startswith(FLAC_MEDIAFS_APPLICATION_ID)
            ):
                continue
            write_flac_metadata_block(
                target,
                block.block_type,
                len(block.payload),
                is_last=False,
                payload=block.payload,
            )

        for index, writable_length in enumerate(application_lengths):
            write_flac_metadata_block(
                target,
                2,
                len(FLAC_MEDIAFS_APPLICATION_ID) + writable_length,
                is_last=index == len(application_lengths) - 1,
                payload=FLAC_MEDIAFS_APPLICATION_ID + (b"\0" * writable_length),
            )

        copy_stream_range(source, target, audio_start)

    all_spans = parse_flac_application_spans(output_path)
    created_spans = all_spans[-len(application_lengths) :]
    created_span_bytes = sum(span.length for span in created_spans)
    if created_span_bytes != padding_size:
        raise ValueError(
            "created FLAC application payload does not match requested size: "
            f"{created_span_bytes} != {padding_size}"
        )
    return created_spans


def extract_audio_to_flac(input_path: Path, output_path: Path, ffmpeg_command: str = "ffmpeg") -> None:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    output_path.parent.mkdir(parents=True, exist_ok=True)
    command = [
        ffmpeg_command,
        "-hide_banner",
        "-loglevel",
        "error",
        "-i",
        str(input_path),
        "-map",
        "0:a:0",
        "-vn",
        "-c:a",
        "flac",
        "-n",
        str(output_path),
    ]
    try:
        subprocess.run(command, check=True)
    except FileNotFoundError as exc:
        raise ValueError(f"ffmpeg executable not found: {ffmpeg_command}") from exc
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"ffmpeg failed to extract first audio stream from: {input_path}") from exc


def create_flac_padding_carrier_from_source(
    input_path: Path,
    output_path: Path,
    padding_size: int,
    ffmpeg_command: str = "ffmpeg",
) -> tuple[Span, ...]:
    if input_path.resolve() == output_path.resolve():
        raise ValueError("input and output must be different paths")
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    if input_path.suffix.lower() == ".flac":
        return create_flac_padding_copy(input_path, output_path, padding_size)

    temp_path = output_path.with_name(f"{output_path.stem}.audio-extract.tmp.flac")
    if temp_path.exists():
        raise FileExistsError(f"temporary extraction file already exists: {temp_path}")
    try:
        extract_audio_to_flac(input_path, temp_path, ffmpeg_command=ffmpeg_command)
        return create_flac_padding_copy(temp_path, output_path, padding_size)
    except Exception:
        if output_path.exists():
            output_path.unlink()
        raise
    finally:
        if temp_path.exists():
            temp_path.unlink()


def create_wav_pcm_carrier(
    output_path: Path,
    data_size: int,
    sample_rate: int = 48000,
    channels: int = 2,
    bits_per_sample: int = 16,
) -> Span:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    if data_size <= 0:
        raise ValueError("data size must be greater than zero")
    if data_size % DEFAULT_BLOCK_SIZE != 0:
        raise ValueError("data size must be a multiple of the logical block size")
    if channels <= 0:
        raise ValueError("channels must be greater than zero")
    if sample_rate <= 0:
        raise ValueError("sample rate must be greater than zero")
    if bits_per_sample not in {8, 16, 24, 32}:
        raise ValueError("bits per sample must be one of: 8, 16, 24, 32")
    if data_size > WAV_MAX_RIFF_SIZE:
        raise ValueError("standard RIFF/WAV data chunk is limited to 4 GiB")

    block_align = channels * bits_per_sample // 8
    if block_align <= 0:
        raise ValueError("invalid PCM block alignment")
    byte_rate = sample_rate * block_align
    riff_size = 4 + (8 + 16) + (8 + data_size)
    if riff_size > WAV_MAX_RIFF_SIZE:
        raise ValueError("standard RIFF/WAV file size is limited to 4 GiB")

    output_path.parent.mkdir(parents=True, exist_ok=True)
    with output_path.open("wb") as handle:
        handle.write(b"RIFF")
        handle.write(riff_size.to_bytes(4, "little"))
        handle.write(b"WAVE")
        handle.write(b"fmt ")
        handle.write((16).to_bytes(4, "little"))
        handle.write((1).to_bytes(2, "little"))  # PCM
        handle.write(channels.to_bytes(2, "little"))
        handle.write(sample_rate.to_bytes(4, "little"))
        handle.write(byte_rate.to_bytes(4, "little"))
        handle.write(block_align.to_bytes(2, "little"))
        handle.write(bits_per_sample.to_bytes(2, "little"))
        handle.write(b"data")
        handle.write(data_size.to_bytes(4, "little"))

        remaining = data_size
        zero_chunk = b"\0" * min(COPY_BUFFER_SIZE, data_size)
        while remaining:
            chunk_size = min(remaining, len(zero_chunk))
            handle.write(zero_chunk[:chunk_size])
            remaining -= chunk_size

    spans = parse_wav_pcm_spans(output_path)
    if len(spans) != 1 or spans[0].length != data_size:
        raise ValueError("created WAV carrier span does not match requested size")
    return spans[0]


def parse_wav_pcm_spans(path: Path) -> tuple[Span, ...]:
    spans: list[Span] = []
    try:
        with path.open("rb") as handle:
            if handle.read(4) != b"RIFF":
                return ()
            handle.seek(8)
            if handle.read(4) != b"WAVE":
                return ()

            offset = 12
            data_index = 0
            while True:
                handle.seek(offset)
                header = handle.read(8)
                if len(header) != 8:
                    return tuple(spans)
                chunk_id = header[:4]
                chunk_size = int.from_bytes(header[4:8], "little")
                payload_offset = offset + 8
                if chunk_id == b"data" and chunk_size > 0:
                    spans.append(
                        Span(
                            file_path=path,
                            offset=payload_offset,
                            length=chunk_size,
                            carrier_type="wav-pcm",
                            carrier_id=f"{path.name}:data:{data_index}",
                        )
                    )
                    data_index += 1
                offset = payload_offset + chunk_size + (chunk_size % 2)
    except OSError:
        return ()


def write_mp4_box_header(handle, box_type: bytes, payload_size: int) -> None:
    if len(box_type) != 4:
        raise ValueError("MP4 box type must be four bytes")
    box_size = payload_size + 8
    if box_size > MP4_MAX_BOX_SIZE:
        raise ValueError("MP4 box is too large for a 32-bit size field")
    handle.write(box_size.to_bytes(4, "big"))
    handle.write(box_type)


def ebml_vint_width(value: int) -> int:
    if value < 0:
        raise ValueError("EBML vint value must not be negative")
    for width in range(1, 9):
        if value <= (1 << (7 * width)) - 2:
            return width
    raise ValueError("EBML vint value is too large")


def encode_ebml_size(value: int, width: int | None = None) -> bytes:
    if width is None:
        width = ebml_vint_width(value)
    if not 1 <= width <= 8:
        raise ValueError("EBML vint width must be between 1 and 8")
    max_value = (1 << (7 * width)) - 2
    if value > max_value:
        raise ValueError("EBML vint value does not fit requested width")
    marker = 1 << (7 * width)
    return (marker | value).to_bytes(width, "big")


def read_ebml_size(handle) -> tuple[int, int] | None:
    first = handle.read(1)
    if not first:
        return None
    first_byte = first[0]
    mask = 0x80
    width = 1
    while width <= 8 and not (first_byte & mask):
        mask >>= 1
        width += 1
    if width > 8:
        return None
    remaining = handle.read(width - 1)
    if len(remaining) != width - 1:
        return None
    raw = bytes([first_byte]) + remaining
    value = int.from_bytes(raw, "big") & ((1 << (7 * width)) - 1)
    return value, width


def read_ebml_id(handle) -> tuple[bytes, int] | None:
    first = handle.read(1)
    if not first:
        return None
    first_byte = first[0]
    mask = 0x80
    width = 1
    while width <= 4 and not (first_byte & mask):
        mask >>= 1
        width += 1
    if width > 4:
        return None
    remaining = handle.read(width - 1)
    if len(remaining) != width - 1:
        return None
    return first + remaining, width


def read_ebml_vint_from_bytes(data: bytes, offset: int = 0) -> tuple[int, int] | None:
    if offset >= len(data):
        return None
    first_byte = data[offset]
    mask = 0x80
    width = 1
    while width <= 8 and not (first_byte & mask):
        mask >>= 1
        width += 1
    if width > 8 or offset + width > len(data):
        return None
    raw = data[offset : offset + width]
    value = int.from_bytes(raw, "big") & ((1 << (7 * width)) - 1)
    return value, width


def parse_ebml_uint(payload: bytes) -> int:
    return int.from_bytes(payload, "big") if payload else 0


def parse_ebml_text(payload: bytes) -> str:
    return payload.decode("utf-8", errors="replace")


def write_ebml_element(handle, element_id: bytes, payload: bytes) -> None:
    handle.write(element_id)
    handle.write(encode_ebml_size(len(payload)))
    handle.write(payload)


def build_minimal_ebml_header() -> bytes:
    payload = bytearray()
    payload += bytes.fromhex("4286") + encode_ebml_size(1) + b"\x01"  # EBMLVersion
    payload += bytes.fromhex("42F7") + encode_ebml_size(1) + b"\x01"  # EBMLReadVersion
    payload += bytes.fromhex("42F2") + encode_ebml_size(1) + b"\x04"  # EBMLMaxIDLength
    payload += bytes.fromhex("42F3") + encode_ebml_size(1) + b"\x08"  # EBMLMaxSizeLength
    payload += bytes.fromhex("4282") + encode_ebml_size(8) + b"matroska"  # DocType
    payload += bytes.fromhex("4287") + encode_ebml_size(1) + b"\x04"  # DocTypeVersion
    payload += bytes.fromhex("4285") + encode_ebml_size(1) + b"\x02"  # DocTypeReadVersion
    return bytes(payload)


def create_mkv_void_carrier(output_path: Path, void_size: int) -> Span:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    if void_size <= 0:
        raise ValueError("void size must be greater than zero")
    if void_size % DEFAULT_BLOCK_SIZE != 0:
        raise ValueError("void size must be a multiple of the logical block size")

    output_path.parent.mkdir(parents=True, exist_ok=True)
    with output_path.open("wb") as handle:
        write_ebml_element(handle, EBML_HEADER_ID, build_minimal_ebml_header())
        segment_payload_size = len(MKV_VOID_ID) + len(encode_ebml_size(void_size, 8)) + void_size
        handle.write(MKV_SEGMENT_ID)
        handle.write(encode_ebml_size(segment_payload_size, 8))
        handle.write(MKV_VOID_ID)
        handle.write(encode_ebml_size(void_size, 8))

        remaining = void_size
        zero_chunk = b"\0" * min(COPY_BUFFER_SIZE, void_size)
        while remaining:
            chunk_size = min(remaining, len(zero_chunk))
            handle.write(zero_chunk[:chunk_size])
            remaining -= chunk_size

    spans = parse_mkv_void_spans(output_path)
    if len(spans) != 1 or spans[0].length != void_size:
        raise ValueError("created MKV Void span does not match requested size")
    return spans[0]


def extract_first_ebml_element_size(path: Path) -> int:
    with path.open("rb") as handle:
        id_result = read_ebml_id(handle)
        if id_result is None:
            raise ValueError(f"not an EBML file: {path}")
        element_id, id_width = id_result
        if element_id != EBML_HEADER_ID:
            raise ValueError(f"first EBML element is not a header: {path}")
        size_result = read_ebml_size(handle)
        if size_result is None:
            raise ValueError(f"truncated EBML header: {path}")
        element_size, size_width = size_result
        return id_width + size_width + element_size


def write_mkv_void_element(handle, void_size: int) -> None:
    if void_size <= 0:
        raise ValueError("void size must be greater than zero")
    if void_size % DEFAULT_BLOCK_SIZE != 0:
        raise ValueError("void size must be a multiple of the logical block size")
    handle.write(MKV_VOID_ID)
    handle.write(encode_ebml_size(void_size, 8))
    remaining = void_size
    zero_chunk = b"\0" * min(COPY_BUFFER_SIZE, void_size)
    while remaining:
        chunk_size = min(remaining, len(zero_chunk))
        handle.write(zero_chunk[:chunk_size])
        remaining -= chunk_size


def copy_stream(source, target) -> None:
    while True:
        chunk = source.read(COPY_BUFFER_SIZE)
        if not chunk:
            return
        target.write(chunk)


def insert_mkv_void_after_header(input_path: Path, output_path: Path, void_size: int) -> Span:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    header_end = extract_first_ebml_element_size(input_path)
    output_path.parent.mkdir(parents=True, exist_ok=True)
    with input_path.open("rb") as source, output_path.open("wb") as target:
        remaining_header = header_end
        while remaining_header:
            chunk = source.read(min(COPY_BUFFER_SIZE, remaining_header))
            if not chunk:
                raise ValueError(f"truncated EBML header while copying: {input_path}")
            target.write(chunk)
            remaining_header -= len(chunk)
        write_mkv_void_element(target, void_size)
        copy_stream(source, target)

    spans = parse_mkv_void_spans(output_path)
    matching_spans = tuple(span for span in spans if span.length == void_size)
    if not matching_spans:
        raise ValueError("created MKV Void span does not match requested size")
    return matching_spans[0]


def remux_to_mkv(input_path: Path, output_path: Path, ffmpeg_command: str = "ffmpeg") -> None:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    output_path.parent.mkdir(parents=True, exist_ok=True)
    command = [
        ffmpeg_command,
        "-hide_banner",
        "-loglevel",
        "error",
        "-i",
        str(input_path),
        "-map",
        "0",
        "-c",
        "copy",
        "-f",
        "matroska",
        "-n",
        str(output_path),
    ]
    try:
        subprocess.run(command, check=True)
    except FileNotFoundError as exc:
        raise ValueError(f"ffmpeg executable not found: {ffmpeg_command}") from exc
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"ffmpeg failed to remux source into MKV: {input_path}") from exc


def encode_480p_proxy_mkv(
    input_path: Path,
    output_path: Path,
    ffmpeg_command: str = "ffmpeg",
) -> None:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    output_path.parent.mkdir(parents=True, exist_ok=True)

    command = [
        ffmpeg_command,
        "-hide_banner",
        "-loglevel",
        "error",
        "-i",
        str(input_path),
        "-map",
        "0:v:0",
        "-map",
        "0:a:0?",
    ]
    command.extend(
        [
            "-map",
            "0:s?",
        ]
    )
    command.extend(
        [
        "-vf",
        "scale=-2:480",
        "-c:v",
        "libx264",
        "-preset",
        "medium",
        "-crf",
        "30",
        "-c:a",
        "aac",
        "-b:a",
        "96k",
        "-ac:a",
        "2",
        "-c:s",
        "copy",
        "-metadata:s:a:0",
        "title=Original audio",
        "-metadata:s:a:0",
        "language=und",
        ]
    )
    command.extend(
        [
        "-disposition:a:0",
        "default",
        "-f",
        "matroska",
        "-n",
        str(output_path),
        ]
    )
    try:
        subprocess.run(command, check=True)
    except FileNotFoundError as exc:
        raise ValueError(f"ffmpeg executable not found: {ffmpeg_command}") from exc
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"ffmpeg failed to encode 480p proxy MKV: {input_path}") from exc


def encode_480p_proxy_pcm_storage_mkv(
    input_path: Path,
    output_path: Path,
    pcm_payload_size: int,
    ffmpeg_command: str = "ffmpeg",
) -> None:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    if pcm_payload_size <= 0:
        raise ValueError("PCM storage payload size must be greater than zero")
    output_path.parent.mkdir(parents=True, exist_ok=True)

    sample_rate = 48000
    channels = 2
    bytes_per_sample = 2
    bytes_per_frame = channels * bytes_per_sample
    byte_rate = sample_rate * bytes_per_frame
    samples_per_block = DEFAULT_BLOCK_SIZE // bytes_per_frame
    blocks_per_packet = max(1, (sample_rate + samples_per_block - 1) // samples_per_block)
    nb_samples = samples_per_block * blocks_per_packet
    duration = max(1, (pcm_payload_size + byte_rate - 1) // byte_rate + 1)
    command = [
        ffmpeg_command,
        "-hide_banner",
        "-loglevel",
        "error",
        "-i",
        str(input_path),
        "-f",
        "lavfi",
        "-t",
        str(duration),
        "-i",
        f"anullsrc=channel_layout=stereo:sample_rate={sample_rate}:nb_samples={nb_samples}",
        "-map",
        "0:v:0",
        "-map",
        "0:a:0?",
        "-map",
        "1:a:0",
        "-map",
        "0:s?",
        "-vf",
        "scale=-2:480",
        "-c:v",
        "libx264",
        "-preset",
        "medium",
        "-crf",
        "30",
        "-c:a:0",
        "aac",
        "-b:a:0",
        "96k",
        "-ac:a:0",
        "2",
        "-c:a:1",
        "pcm_s16le",
        "-c:s",
        "copy",
        "-metadata:s:a:0",
        "title=Original audio",
        "-metadata:s:a:1",
        "title=Translation PCM",
        "-metadata:s:a:1",
        "language=eng",
        "-disposition:a:0",
        "default",
        "-disposition:a:1",
        "0",
        "-f",
        "matroska",
        "-n",
        str(output_path),
    ]
    try:
        subprocess.run(command, check=True)
    except FileNotFoundError as exc:
        raise ValueError(f"ffmpeg executable not found: {ffmpeg_command}") from exc
    except subprocess.CalledProcessError as exc:
        raise ValueError(f"ffmpeg failed to encode MKV with PCM storage track: {input_path}") from exc


def create_mkv_void_carrier_from_source(
    input_path: Path,
    output_path: Path,
    void_size: int,
    ffmpeg_command: str = "ffmpeg",
) -> Span:
    if input_path.resolve() == output_path.resolve():
        raise ValueError("input and output must be different paths")
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    temp_path = output_path.with_name(f"{output_path.stem}.remux.tmp.mkv")
    if temp_path.exists():
        raise FileExistsError(f"temporary remux file already exists: {temp_path}")
    try:
        remux_to_mkv(input_path, temp_path, ffmpeg_command=ffmpeg_command)
        return insert_mkv_void_after_header(temp_path, output_path, void_size)
    except Exception:
        if output_path.exists():
            output_path.unlink()
        raise
    finally:
        if temp_path.exists():
            temp_path.unlink()


def create_aggressive_mkv_proxy_void_carrier_from_source(
    input_path: Path,
    output_path: Path,
    void_size: int,
    ffmpeg_command: str = "ffmpeg",
) -> Span:
    if input_path.resolve() == output_path.resolve():
        raise ValueError("input and output must be different paths")
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    temp_path = output_path.with_name(f"{output_path.stem}.proxy.tmp.mkv")
    if temp_path.exists():
        raise FileExistsError(f"temporary proxy file already exists: {temp_path}")
    try:
        encode_480p_proxy_mkv(
            input_path,
            temp_path,
            ffmpeg_command=ffmpeg_command,
        )
        return insert_mkv_void_after_header(temp_path, output_path, void_size)
    except Exception:
        if output_path.exists():
            output_path.unlink()
        raise
    finally:
        if temp_path.exists():
            temp_path.unlink()


def create_aggressive_mkv_pcm_storage_carrier_from_source(
    input_path: Path,
    output_path: Path,
    payload_size: int,
    ffmpeg_command: str = "ffmpeg",
) -> tuple[Span, ...]:
    if input_path.resolve() == output_path.resolve():
        raise ValueError("input and output must be different paths")
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    temp_path = output_path.with_name(f"{output_path.stem}.pcm-storage.tmp.mkv")
    if temp_path.exists():
        raise FileExistsError(f"temporary PCM storage file already exists: {temp_path}")
    try:
        encode_480p_proxy_pcm_storage_mkv(
            input_path,
            temp_path,
            payload_size,
            ffmpeg_command=ffmpeg_command,
        )
        temp_path.replace(output_path)
        spans = parse_mkv_pcm_storage_spans(output_path)
        if sum(span.length for span in spans) < payload_size:
            raise ValueError("created MKV PCM storage spans are smaller than requested payload")
        return spans
    except Exception:
        if output_path.exists():
            output_path.unlink()
        raise
    finally:
        if temp_path.exists():
            temp_path.unlink()


def parse_mkv_void_spans(path: Path) -> tuple[Span, ...]:
    spans: list[Span] = []
    try:
        file_size = path.stat().st_size
        with path.open("rb") as handle:
            void_index = 0
            ranges_to_scan = [(0, file_size)]
            while ranges_to_scan:
                offset, end_offset = ranges_to_scan.pop()
                if offset >= end_offset:
                    continue
                handle.seek(offset)
                id_result = read_ebml_id(handle)
                if id_result is None:
                    continue
                element_id, id_width = id_result
                size_result = read_ebml_size(handle)
                if size_result is None:
                    continue
                element_size, size_width = size_result
                id_start = offset
                payload_offset = id_start + id_width + size_width
                next_offset = payload_offset + element_size
                if next_offset > end_offset or next_offset <= offset:
                    continue

                if element_id == MKV_VOID_ID and element_size >= DEFAULT_BLOCK_SIZE:
                    usable_size = element_size - (element_size % DEFAULT_BLOCK_SIZE)
                    if usable_size == 0:
                        ranges_to_scan.append((next_offset, end_offset))
                        continue
                    spans.append(
                        Span(
                            file_path=path,
                            offset=payload_offset,
                            length=usable_size,
                            carrier_type="mkv-void",
                            carrier_id=f"{path.name}:void:{void_index}",
                        )
                    )
                    void_index += 1
                elif element_id == MKV_SEGMENT_ID:
                    ranges_to_scan.append((payload_offset, next_offset))

                ranges_to_scan.append((next_offset, end_offset))
    except OSError:
        return ()
    return tuple(spans)


def parse_mkv_track_entry(payload: bytes) -> tuple[int | None, str, str]:
    offset = 0
    track_number: int | None = None
    codec_id = ""
    track_name = ""
    while offset < len(payload):
        id_result = read_ebml_id_from_bytes(payload, offset)
        if id_result is None:
            break
        element_id, id_width = id_result
        size_result = read_ebml_size_from_bytes(payload, offset + id_width)
        if size_result is None:
            break
        element_size, size_width = size_result
        element_payload_offset = offset + id_width + size_width
        next_offset = element_payload_offset + element_size
        if next_offset > len(payload):
            break
        element_payload = payload[element_payload_offset:next_offset]
        if element_id == MKV_TRACK_NUMBER_ID:
            track_number = parse_ebml_uint(element_payload)
        elif element_id == MKV_CODEC_ID_ID:
            codec_id = parse_ebml_text(element_payload)
        elif element_id == MKV_TRACK_NAME_ID:
            track_name = parse_ebml_text(element_payload)
        offset = next_offset
    return track_number, codec_id, track_name


def read_ebml_id_from_bytes(data: bytes, offset: int = 0) -> tuple[bytes, int] | None:
    if offset >= len(data):
        return None
    first_byte = data[offset]
    mask = 0x80
    width = 1
    while width <= 4 and not (first_byte & mask):
        mask >>= 1
        width += 1
    if width > 4 or offset + width > len(data):
        return None
    return data[offset : offset + width], width


def read_ebml_size_from_bytes(data: bytes, offset: int = 0) -> tuple[int, int] | None:
    return read_ebml_vint_from_bytes(data, offset)


def parse_mkv_tracks_payload(payload: bytes) -> set[int]:
    offset = 0
    pcm_tracks: set[int] = set()
    while offset < len(payload):
        id_result = read_ebml_id_from_bytes(payload, offset)
        if id_result is None:
            break
        element_id, id_width = id_result
        size_result = read_ebml_size_from_bytes(payload, offset + id_width)
        if size_result is None:
            break
        element_size, size_width = size_result
        element_payload_offset = offset + id_width + size_width
        next_offset = element_payload_offset + element_size
        if next_offset > len(payload):
            break
        if element_id == MKV_TRACK_ENTRY_ID:
            track_number, codec_id, track_name = parse_mkv_track_entry(
                payload[element_payload_offset:next_offset]
            )
            normalized_name = track_name.casefold()
            if (
                track_number is not None
                and codec_id == "A_PCM/INT/LIT"
                and any(marker in normalized_name for marker in MKV_PCM_STORAGE_TRACK_NAMES)
            ):
                pcm_tracks.add(track_number)
        offset = next_offset
    return pcm_tracks


def parse_mkv_block_payload_span(
    data,
    path: Path,
    payload_offset: int,
    element_size: int,
    pcm_track_numbers: set[int],
    span_index: int,
) -> Span | None:
    if element_size <= 4:
        return None
    head = bytes(data[payload_offset : payload_offset + min(16, element_size)])
    track_result = read_ebml_vint_from_bytes(head)
    if track_result is None:
        return None
    track_number, track_width = track_result
    if track_number not in pcm_track_numbers:
        return None
    header_length = track_width + 3
    if element_size <= header_length:
        return None
    flags = head[track_width + 2]
    lacing = flags & 0x06
    if lacing:
        return None
    frame_offset = payload_offset + header_length
    frame_size = element_size - header_length
    usable_size = (frame_size // DEFAULT_BLOCK_SIZE) * DEFAULT_BLOCK_SIZE
    if usable_size <= 0:
        return None
    return Span(
        file_path=path,
        offset=frame_offset,
        length=usable_size,
        carrier_type="mkv-pcm-track",
        carrier_id=f"{path.name}:pcm-track:{span_index}",
    )


def parse_mkv_pcm_storage_spans(path: Path) -> tuple[Span, ...]:
    spans: list[Span] = []
    pcm_track_numbers: set[int] = set()
    try:
        with path.open("rb") as handle:
            file_size = path.stat().st_size
            if file_size == 0:
                return ()
            with mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ) as data:
                span_index = 0
                ranges_to_scan = [(0, file_size)]
                while ranges_to_scan:
                    offset, end_offset = ranges_to_scan.pop()
                    if offset >= end_offset:
                        continue
                    id_result = read_ebml_id_from_bytes(data, offset)
                    if id_result is None:
                        continue
                    element_id, id_width = id_result
                    size_result = read_ebml_size_from_bytes(data, offset + id_width)
                    if size_result is None:
                        continue
                    element_size, size_width = size_result
                    payload_offset = offset + id_width + size_width
                    next_offset = payload_offset + element_size
                    if next_offset > end_offset or next_offset <= offset:
                        continue

                    if element_id == MKV_TRACKS_ID:
                        pcm_track_numbers.update(
                            parse_mkv_tracks_payload(bytes(data[payload_offset:next_offset]))
                        )
                    elif element_id in {MKV_SIMPLE_BLOCK_ID, MKV_BLOCK_ID} and pcm_track_numbers:
                        span = parse_mkv_block_payload_span(
                            data,
                            path,
                            payload_offset,
                            element_size,
                            pcm_track_numbers,
                            span_index,
                        )
                        if span is not None:
                            spans.append(span)
                            span_index += 1
                    elif element_id in {MKV_SEGMENT_ID, MKV_CLUSTER_ID, MKV_BLOCK_GROUP_ID}:
                        ranges_to_scan.append((payload_offset, next_offset))

                    ranges_to_scan.append((next_offset, end_offset))
    except (OSError, ValueError):
        return ()
    return tuple(spans)


def create_mp4_free_carrier(output_path: Path, free_size: int) -> Span:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    if free_size <= 0:
        raise ValueError("free box size must be greater than zero")
    if free_size % DEFAULT_BLOCK_SIZE != 0:
        raise ValueError("free box size must be a multiple of the logical block size")
    if free_size + 8 > MP4_MAX_BOX_SIZE:
        raise ValueError("single MP4 free box is limited to just under 4 GiB")

    output_path.parent.mkdir(parents=True, exist_ok=True)
    with output_path.open("wb") as handle:
        ftyp_payload = b"isom" + (0).to_bytes(4, "big") + b"isomiso2mp41"
        write_mp4_box_header(handle, b"ftyp", len(ftyp_payload))
        handle.write(ftyp_payload)

        write_mp4_box_header(handle, b"free", free_size)
        remaining = free_size
        zero_chunk = b"\0" * min(COPY_BUFFER_SIZE, free_size)
        while remaining:
            chunk_size = min(remaining, len(zero_chunk))
            handle.write(zero_chunk[:chunk_size])
            remaining -= chunk_size

        write_mp4_box_header(handle, b"mdat", 0)

    spans = parse_mp4_free_spans(output_path)
    if len(spans) != 1 or spans[0].length != free_size:
        raise ValueError("created MP4 free span does not match requested size")
    return spans[0]


def create_mp4_uuid_carrier(output_path: Path, payload_size: int) -> Span:
    if output_path.exists():
        raise FileExistsError(f"output already exists: {output_path}")
    if payload_size <= 0:
        raise ValueError("uuid payload size must be greater than zero")
    if payload_size % DEFAULT_BLOCK_SIZE != 0:
        raise ValueError("uuid payload size must be a multiple of the logical block size")
    if payload_size + 24 > MP4_MAX_BOX_SIZE:
        raise ValueError("single MP4 uuid box is limited to just under 4 GiB")

    output_path.parent.mkdir(parents=True, exist_ok=True)
    with output_path.open("wb") as handle:
        ftyp_payload = b"isom" + (0).to_bytes(4, "big") + b"isomiso2mp41"
        write_mp4_box_header(handle, b"ftyp", len(ftyp_payload))
        handle.write(ftyp_payload)

        write_mp4_box_header(handle, b"uuid", len(MEDIAFS_MP4_UUID) + payload_size)
        handle.write(MEDIAFS_MP4_UUID)
        remaining = payload_size
        zero_chunk = b"\0" * min(COPY_BUFFER_SIZE, payload_size)
        while remaining:
            chunk_size = min(remaining, len(zero_chunk))
            handle.write(zero_chunk[:chunk_size])
            remaining -= chunk_size

        write_mp4_box_header(handle, b"mdat", 0)

    spans = parse_mp4_uuid_spans(output_path)
    if len(spans) != 1 or spans[0].length != payload_size:
        raise ValueError("created MP4 uuid span does not match requested size")
    return spans[0]


def parse_mp4_free_spans(path: Path) -> tuple[Span, ...]:
    spans: list[Span] = []
    try:
        file_size = path.stat().st_size
        with path.open("rb") as handle:
            offset = 0
            box_index = 0
            while offset + 8 <= file_size:
                handle.seek(offset)
                size_bytes = handle.read(4)
                box_type = handle.read(4)
                if len(size_bytes) != 4 or len(box_type) != 4:
                    return tuple(spans)
                box_size = int.from_bytes(size_bytes, "big")
                header_size = 8
                if box_size == 1:
                    large_size_bytes = handle.read(8)
                    if len(large_size_bytes) != 8:
                        return tuple(spans)
                    box_size = int.from_bytes(large_size_bytes, "big")
                    header_size = 16
                elif box_size == 0:
                    box_size = file_size - offset
                if box_size < header_size:
                    return tuple(spans)

                payload_offset = offset + header_size
                payload_size = box_size - header_size
                if box_type in {b"free", b"skip"} and payload_size > 0:
                    spans.append(
                        Span(
                            file_path=path,
                            offset=payload_offset,
                            length=payload_size,
                            carrier_type="mp4-free",
                            carrier_id=f"{path.name}:{box_type.decode('ascii')}:{box_index}",
                        )
                    )
                    box_index += 1
                offset += box_size
    except OSError:
        return ()
    return tuple(spans)


def parse_mp4_uuid_spans(path: Path) -> tuple[Span, ...]:
    spans: list[Span] = []
    try:
        file_size = path.stat().st_size
        with path.open("rb") as handle:
            offset = 0
            box_index = 0
            while offset + 8 <= file_size:
                handle.seek(offset)
                size_bytes = handle.read(4)
                box_type = handle.read(4)
                if len(size_bytes) != 4 or len(box_type) != 4:
                    return tuple(spans)
                box_size = int.from_bytes(size_bytes, "big")
                header_size = 8
                if box_size == 1:
                    large_size_bytes = handle.read(8)
                    if len(large_size_bytes) != 8:
                        return tuple(spans)
                    box_size = int.from_bytes(large_size_bytes, "big")
                    header_size = 16
                elif box_size == 0:
                    box_size = file_size - offset
                if box_size < header_size:
                    return tuple(spans)

                payload_offset = offset + header_size
                payload_size = box_size - header_size
                if box_type == b"uuid" and payload_size > len(MEDIAFS_MP4_UUID):
                    handle.seek(payload_offset)
                    user_type = handle.read(len(MEDIAFS_MP4_UUID))
                    if user_type == MEDIAFS_MP4_UUID:
                        spans.append(
                            Span(
                                file_path=path,
                                offset=payload_offset + len(MEDIAFS_MP4_UUID),
                                length=payload_size - len(MEDIAFS_MP4_UUID),
                                carrier_type="mp4-uuid",
                                carrier_id=f"{path.name}:uuid:{box_index}",
                            )
                        )
                        box_index += 1
                offset += box_size
    except OSError:
        return ()
    return tuple(spans)


def parse_flac_padding_spans(path: Path) -> tuple[Span, ...]:
    """Return legacy FLAC PADDING spans; do not use for new writable carriers."""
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


def parse_flac_application_spans(path: Path) -> tuple[Span, ...]:
    """Return MediaFS FLAC APPLICATION metadata blocks as fixed writable spans."""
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

                if block_type == 2 and block_length > len(FLAC_MEDIAFS_APPLICATION_ID):
                    app_id = handle.read(len(FLAC_MEDIAFS_APPLICATION_ID))
                    if app_id == FLAC_MEDIAFS_APPLICATION_ID:
                        writable_length = block_length - len(FLAC_MEDIAFS_APPLICATION_ID)
                        aligned_length = (writable_length // DEFAULT_BLOCK_SIZE) * DEFAULT_BLOCK_SIZE
                        if aligned_length > 0:
                            spans.append(
                                Span(
                                    file_path=path,
                                    offset=payload_offset + len(FLAC_MEDIAFS_APPLICATION_ID),
                                    length=aligned_length,
                                    carrier_type="flac-application",
                                    carrier_id=f"{path.name}:application:{block_index}",
                                )
                            )
                        handle.seek(payload_offset + block_length)
                    else:
                        handle.seek(payload_offset + block_length)
                else:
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


def is_likely_generated_source(path: Path) -> bool:
    stem = path.stem.lower()
    name = path.name.lower()
    if name.endswith(".mediafs-replace-backup"):
        return True
    if ".proxy.tmp" in name or name.endswith(".tmp"):
        return True
    return any(stem.endswith(suffix) for suffix in GENERATED_SOURCE_SUFFIXES)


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


def estimate_aggressive_video_proxy(media: MediaFile) -> CarrierStrategy:
    technical = max(0, int(media.size * 0.70))
    recommended = max(0, int(media.size * 0.50))
    return CarrierStrategy(
        source_path=media.path,
        carrier_path=media.path.with_name(f"{media.path.stem} 480p.mkv"),
        name="Aggressive 480p proxy with fake PCM translation storage track",
        carrier_type="mkv-pcm-track",
        technical_bytes=technical,
        recommended_bytes=min(recommended, technical),
        tools=("ffmpeg", "mkvmerge"),
        note=(
            "Opt-in quality-loss mode: re-encode a smaller proxy MKV, transcode "
            "original audio to lower bitrate AAC, then add a fake PCM translation/commentary "
            "track whose sample payload provides writable storage spans. "
            "Originals stay untouched unless replace-originals output policy is explicitly selected."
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


def build_strategies(
    media_files: list[MediaFile],
    mode: str,
) -> list[CarrierStrategy]:
    strategies: list[CarrierStrategy] = []

    for media in media_files:
        if media.kind == "audio":
            continue

        elif media.kind == "video":
            if mode == "aggressive":
                strategies.append(estimate_aggressive_video_proxy(media))
            else:
                strategies.append(estimate_video_remux(media))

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


def build_prepare_report(
    folder: Path,
    mode: str,
    recursive: bool,
) -> PrepareReport:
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
    report.warnings.append(
        "Standalone FLAC/extracted-audio carriers are disabled; audio-derived output stays inside MKV only."
    )
    if mode == "aggressive":
        report.warnings.append(
            "Aggressive MKV output adds a fake PCM translation/commentary track; "
            "the PCM sample payload is used as writable storage."
        )
    if unknown_files:
        report.warnings.append(
            f"{len(unknown_files)} unknown file(s) were ignored by extension-only scanning."
        )
    if not media_files:
        report.warnings.append("No supported media files were found.")

    return report


def strategy_capacity(strategy: CarrierStrategy, capacity_basis: str) -> int:
    if capacity_basis == "technical":
        return strategy.technical_bytes
    if capacity_basis == "recommended":
        return strategy.recommended_bytes
    raise ValueError(f"unknown capacity basis: {capacity_basis}")


def strategy_priority(strategy: CarrierStrategy) -> tuple[int, int, str]:
    type_priority = {
        "mkv-void": 0,
        "mkv-pcm-track": 0,
        "mp4-free": 1,
        "mp4-uuid": 2,
        "flac-application": 3,
        "flac-padding": 4,
        "wav-pcm": 5,
        "image-private-chunk": 9,
    }.get(strategy.carrier_type, 8)
    is_existing = 1 if strategy.carrier_path.resolve() == strategy.source_path.resolve() else 0
    return (is_existing, type_priority, str(strategy.carrier_path).lower())


def build_preparation_plan(
    folder: Path,
    mode: str,
    recursive: bool,
    requested_bytes: int,
    capacity_basis: str,
    block_size: int = DEFAULT_BLOCK_SIZE,
    include_generated_sources: bool = False,
) -> PreparationPlan:
    if requested_bytes <= 0:
        raise ValueError("requested size must be greater than zero")
    if block_size <= 0:
        raise ValueError("block size must be greater than zero")

    report = build_prepare_report(folder, mode, recursive)
    plan = PreparationPlan(
        folder=folder,
        mode=mode,
        recursive=recursive,
        requested_bytes=(requested_bytes // block_size) * block_size,
        capacity_basis=capacity_basis,
        warnings=list(report.warnings),
    )
    if plan.requested_bytes == 0:
        raise ValueError("requested size is smaller than one logical block")

    candidate_strategies = report.strategies
    if not include_generated_sources:
        prepared_source_paths = {
            span.file_path.resolve()
            for span in discover_existing_spans(
                folder,
                recursive,
                include_pcm=True,
                include_mp4_free=True,
                include_mp4_uuid=True,
                include_mkv_void=True,
                include_mkv_pcm=True,
            )
        }
        before_count = len(candidate_strategies)
        candidate_strategies = [
            strategy
            for strategy in candidate_strategies
            if not is_likely_generated_source(strategy.source_path)
            and strategy.source_path.resolve() not in prepared_source_paths
            and strategy.source_path.exists()
        ]
        removed_count = before_count - len(candidate_strategies)
        if removed_count:
            plan.warnings.append(
                f"Excluded {removed_count} likely generated/prepared source candidate(s). "
                "Use --include-generated-sources to plan from them anyway."
            )

    candidates = sorted(
        candidate_strategies,
        key=lambda strategy: (
            strategy_priority(strategy),
            -strategy_capacity(strategy, capacity_basis),
        ),
    )

    remaining = plan.requested_bytes
    for strategy in candidates:
        available = (strategy_capacity(strategy, capacity_basis) // block_size) * block_size
        if available <= 0:
            plan.skipped.append(strategy)
            continue
        if remaining <= 0:
            plan.skipped.append(strategy)
            continue
        planned_bytes = min(available, remaining)
        planned_bytes = (planned_bytes // block_size) * block_size
        if planned_bytes <= 0:
            plan.skipped.append(strategy)
            continue
        plan.selected.append(
            PlannedCarrier(
                strategy=strategy,
                planned_bytes=planned_bytes,
                capacity_basis=capacity_basis,
            )
        )
        remaining -= planned_bytes

    if plan.gap:
        plan.warnings.append(
            f"Requested size exceeds {capacity_basis} capacity by {format_bytes(plan.gap)}."
        )
    if mode == "aggressive":
        plan.warnings.append(
            "Aggressive preparation re-encodes lower-quality proxy copies only when run with "
            "prepare-carriers --yes; originals stay untouched unless --output-policy "
            "replace-originals is explicitly selected."
        )
    if any(carrier.strategy.carrier_type == "flac-application" for carrier in plan.selected):
        plan.warnings.append(
            "FLAC APPLICATION blocks are format-legal but should stay supplemental; "
            "very large FLAC metadata regions are easy to notice with inspection tools."
        )
    if mode == "aggressive":
        plan.warnings.append(
            "Aggressive MKV creation transcodes original audio to AAC 96k and adds "
            "a fake PCM translation/commentary storage track."
        )
    return plan


def is_directly_buildable_planned_carrier(carrier: PlannedCarrier) -> bool:
    strategy = carrier.strategy
    if strategy.carrier_path.resolve() == strategy.source_path.resolve():
        return False
    return strategy.carrier_type in {"mkv-void", "mkv-pcm-track"}


def create_direct_planned_carrier(
    carrier: PlannedCarrier,
    ffmpeg_command: str = "ffmpeg",
) -> tuple[Span, ...]:
    strategy = carrier.strategy
    if strategy.carrier_type == "mkv-pcm-track":
        return create_aggressive_mkv_pcm_storage_carrier_from_source(
            strategy.source_path,
            strategy.carrier_path,
            carrier.planned_bytes,
            ffmpeg_command=ffmpeg_command,
        )
    if strategy.carrier_type == "mkv-void":
        if strategy.name.startswith("Aggressive "):
            return (
                create_aggressive_mkv_proxy_void_carrier_from_source(
                    strategy.source_path,
                    strategy.carrier_path,
                    carrier.planned_bytes,
                    ffmpeg_command=ffmpeg_command,
                ),
            )
        return (
            create_mkv_void_carrier_from_source(
                strategy.source_path,
                strategy.carrier_path,
                carrier.planned_bytes,
                ffmpeg_command=ffmpeg_command,
            ),
        )
    raise ValueError(f"planned carrier type is not directly buildable: {strategy.carrier_type}")


def preflight_direct_carrier_creation(plan: PreparationPlan) -> None:
    buildable = [carrier for carrier in plan.selected if is_directly_buildable_planned_carrier(carrier)]
    existing_paths = [
        carrier.strategy.carrier_path for carrier in buildable if carrier.strategy.carrier_path.exists()
    ]
    if existing_paths:
        formatted = "\n".join(f"  - {format_path(path)}" for path in existing_paths)
        raise ValueError(f"refusing to overwrite existing carrier file(s):\n{formatted}")


def preflight_replace_originals(plan: PreparationPlan) -> None:
    backup_conflicts = [
        carrier.strategy.source_path.with_name(f"{carrier.strategy.source_path.name}.mediafs-replace-backup")
        for carrier in carriers_that_replace_sources(plan)
        if carrier.strategy.source_path.with_name(
            f"{carrier.strategy.source_path.name}.mediafs-replace-backup"
        ).exists()
    ]
    if backup_conflicts:
        formatted = "\n".join(f"  - {format_path(path)}" for path in backup_conflicts)
        raise ValueError(f"refusing to replace originals; temporary backup path exists:\n{formatted}")


def carriers_that_replace_sources(plan: PreparationPlan) -> list[PlannedCarrier]:
    return [
        carrier
        for carrier in plan.selected
        if is_directly_buildable_planned_carrier(carrier)
        and carrier.strategy.carrier_type == "mkv-void"
        and carrier.strategy.source_path.suffix.lower() in VIDEO_EXTENSIONS
        and carrier.strategy.source_path.resolve() != carrier.strategy.carrier_path.resolve()
    ]


def replace_original_sources_after_creation(plan: PreparationPlan) -> list[tuple[Path, Path]]:
    replacements = carriers_that_replace_sources(plan)
    replaced: list[tuple[Path, Path]] = []

    for carrier in replacements:
        source_path = carrier.strategy.source_path
        carrier_path = carrier.strategy.carrier_path
        if not carrier_path.exists():
            raise FileNotFoundError(f"prepared replacement was not created: {carrier_path}")
        if not source_path.exists():
            continue

        backup_path = source_path.with_name(f"{source_path.name}.mediafs-replace-backup")
        if backup_path.exists():
            raise FileExistsError(f"temporary replacement backup already exists: {backup_path}")

        source_path.rename(backup_path)
        try:
            backup_path.unlink()
        except OSError:
            if not source_path.exists():
                backup_path.rename(source_path)
            raise
        replaced.append((source_path, carrier_path))

    return replaced


def summarize_spans(spans: list[Span] | tuple[Span, ...]) -> list[tuple[Path, str, int, int]]:
    summary: dict[tuple[Path, str], tuple[int, int]] = {}
    for span in spans:
        key = (span.file_path, span.carrier_type)
        count, total = summary.get(key, (0, 0))
        summary[key] = (count + 1, total + span.length)
    return [
        (path, carrier_type, count, total)
        for (path, carrier_type), (count, total) in sorted(
            summary.items(),
            key=lambda item: (str(item[0][0]).lower(), item[0][1]),
        )
    ]


def discover_existing_spans(
    folder: Path,
    recursive: bool,
    include_pcm: bool = False,
    include_mp4_free: bool = False,
    include_mp4_uuid: bool = False,
    include_mkv_void: bool = False,
    include_mkv_pcm: bool = False,
) -> tuple[Span, ...]:
    media_files, _unknown_files = discover_media(folder, recursive)
    spans: list[Span] = []
    for media in media_files:
        if include_pcm and media.path.suffix.lower() in {".wav", ".wave"}:
            spans.extend(parse_wav_pcm_spans(media.path))
        if media.path.suffix.lower() in {".mp4", ".m4v"}:
            if include_mp4_free:
                spans.extend(parse_mp4_free_spans(media.path))
            if include_mp4_uuid:
                spans.extend(parse_mp4_uuid_spans(media.path))
        if include_mkv_void and media.path.suffix.lower() in {".mkv", ".webm"}:
            spans.extend(parse_mkv_void_spans(media.path))
        if include_mkv_pcm and media.path.suffix.lower() in {".mkv", ".webm"}:
            spans.extend(parse_mkv_pcm_storage_spans(media.path))
    return tuple(sorted(spans, key=lambda span: (str(span.file_path).lower(), span.offset)))


def open_span_store(
    folder: Path,
    recursive: bool,
    block_size: int,
    include_pcm: bool = False,
    include_mp4_free: bool = False,
    include_mp4_uuid: bool = False,
    include_mkv_void: bool = False,
    include_mkv_pcm: bool = False,
) -> SpanStore:
    return SpanStore(
        discover_existing_spans(
            folder,
            recursive,
            include_pcm=include_pcm,
            include_mp4_free=include_mp4_free,
            include_mp4_uuid=include_mp4_uuid,
            include_mkv_void=include_mkv_void,
            include_mkv_pcm=include_mkv_pcm,
        ),
        block_size=block_size,
    )


def format_encrypted_mediafs(
    folder: Path,
    password: str,
    label: str,
    recursive: bool,
    block_size: int,
    *,
    include_pcm: bool = True,
    include_mp4_free: bool = True,
    include_mp4_uuid: bool = True,
    include_mkv_void: bool = True,
    include_mkv_pcm: bool = True,
) -> EncryptedVolume:
    store = open_span_store(
        folder,
        recursive,
        block_size,
        include_pcm=include_pcm,
        include_mp4_free=include_mp4_free,
        include_mp4_uuid=include_mp4_uuid,
        include_mkv_void=include_mkv_void,
        include_mkv_pcm=include_mkv_pcm,
    )
    encrypted_superblock = create_encrypted_superblock(store, label, password)
    store.write_block(SUPERBLOCK_BLOCK_INDEX, encrypted_superblock)
    volume = open_encrypted_volume(store, password)
    format_minimal_filesystem(volume)
    store.flush()
    return volume


def format_bytes(size: int) -> str:
    if size >= GIB:
        return f"{size / GIB:.2f} GB"
    if size >= MIB:
        return f"{size / MIB:.2f} MB"
    if size >= 1024:
        return f"{size / 1024:.2f} KB"
    return f"{size} B"


def format_size_token(size: int) -> str:
    if size >= GIB and size % GIB == 0:
        return f"{size // GIB}GB"
    if size >= MIB and size % MIB == 0:
        return f"{size // MIB}MB"
    return str(size)


def normalize_mountpoint(mountpoint: str) -> str:
    value = mountpoint.strip()
    if len(value) == 1 and value.isalpha():
        return f"{value.upper()}:"
    if len(value) == 2 and value[1] == ":" and value[0].isalpha():
        return f"{value[0].upper()}:"
    return value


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


def print_preparation_plan(plan: PreparationPlan) -> None:
    print("MediaFS preparation plan")
    print(f"Folder: {format_path(plan.folder)}")
    print(f"Mode: {plan.mode}")
    print(f"Recursive: {'yes' if plan.recursive else 'no'}")
    print(f"Capacity basis: {plan.capacity_basis}")
    print(f"Requested size: {format_bytes(plan.requested_bytes)}")
    print(f"Planned writable: {format_bytes(plan.planned_total)}")
    print(f"Remaining gap: {format_bytes(plan.gap)}")

    if plan.required_tools:
        print(f"Required tools: {', '.join(plan.required_tools)}")
    else:
        print("Required tools: none")

    if plan.warnings:
        print()
        print("Warnings:")
        for warning in plan.warnings:
            print(f"  - {warning}")

    print()
    print("Selected carriers:")
    if not plan.selected:
        print("  (none)")
    for index, carrier in enumerate(plan.selected, start=1):
        strategy = carrier.strategy
        available = strategy_capacity(strategy, plan.capacity_basis)
        print(f"  [{index}] {strategy.name}")
        print(f"      Source: {format_path(strategy.source_path)}")
        print(f"      Carrier: {format_path(strategy.carrier_path)}")
        print(f"      Type: {strategy.carrier_type}")
        print(f"      Planned writable: {format_bytes(carrier.planned_bytes)}")
        print(f"      {plan.capacity_basis.title()} available: {format_bytes(available)}")
        if strategy.tools:
            print(f"      Tools: {', '.join(strategy.tools)}")
        if strategy.note:
            print(f"      Note: {strategy.note}")

    if plan.skipped:
        print()
        print(f"Skipped candidate carriers: {len(plan.skipped)}")


def prepare_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    report = build_prepare_report(
        folder,
        args.mode,
        args.recursive,
    )
    print_report(report)
    return 0


def prepare_plan_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    try:
        plan = build_preparation_plan(
            folder=folder,
            mode=args.mode,
            recursive=args.recursive,
            requested_bytes=args.size,
            capacity_basis=args.capacity_basis,
            block_size=args.block_size,
            include_generated_sources=args.include_generated_sources,
        )
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc

    print_preparation_plan(plan)
    return 0


def prepare_carriers_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    try:
        plan = build_preparation_plan(
            folder=folder,
            mode=args.mode,
            recursive=args.recursive,
            requested_bytes=args.size,
            capacity_basis=args.capacity_basis,
            block_size=args.block_size,
            include_generated_sources=args.include_generated_sources,
        )
        preflight_direct_carrier_creation(plan)
        if args.output_policy == "replace-originals":
            preflight_replace_originals(plan)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc

    print_preparation_plan(plan)
    buildable = [carrier for carrier in plan.selected if is_directly_buildable_planned_carrier(carrier)]
    unsupported = [
        carrier for carrier in plan.selected if not is_directly_buildable_planned_carrier(carrier)
    ]

    print()
    print("Executable preparation:")
    print(f"  Buildable now: {len(buildable)}")
    print(f"  Not implemented yet: {len(unsupported)}")
    if unsupported:
        for carrier in unsupported:
            print(
                "  - "
                f"{carrier.strategy.carrier_type}: {format_path(carrier.strategy.carrier_path)} "
                f"({format_bytes(carrier.planned_bytes)})"
            )
    if args.output_policy == "replace-originals":
        replace_candidates = carriers_that_replace_sources(plan)
        print()
        print("Output policy: replace-originals")
        print(
            "  This deletes original video source files after their prepared MKV replacements "
            "are created successfully."
        )
        print(f"  Original videos to remove: {len(replace_candidates)}")
        for carrier in replace_candidates:
            print(
                "  - "
                f"{format_path(carrier.strategy.source_path)} -> "
                f"{format_path(carrier.strategy.carrier_path)}"
            )
    else:
        print()
        print("Output policy: copy")
        print("  Source media files stay untouched; prepared carriers are created beside them.")
    if not args.yes:
        print()
        print("No files were created. Rerun with --yes to create directly buildable carriers.")
        return 0

    created_spans: list[Span] = []
    try:
        for carrier in buildable:
            created_spans.extend(
                create_direct_planned_carrier(carrier, ffmpeg_command=args.ffmpeg)
            )
        replaced_sources = (
            replace_original_sources_after_creation(plan)
            if args.output_policy == "replace-originals"
            else []
        )
    except (OSError, ValueError, FileExistsError) as exc:
        raise SystemExit(str(exc)) from exc

    print()
    print("Created carriers:")
    if not created_spans:
        print("  (none)")
    for path, carrier_type, count, total in summarize_spans(created_spans):
        print(
            "  - "
            f"{format_path(path)}: {format_bytes(total)} across {count} span(s), "
            f"type={carrier_type}"
        )
    if replaced_sources:
        print()
        print("Removed original source videos:")
        for source_path, carrier_path in replaced_sources:
            print(f"  - {format_path(source_path)} (replacement: {format_path(carrier_path)})")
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

    print("Created FLAC application-block carrier")
    print(f"Input: {format_path(input_path)}")
    print(f"Output: {format_path(output_path)}")
    print(f"Requested writable payload: {format_bytes(args.padding_size)}")
    print(f"Created application spans: {len(spans)}")
    print(f"Created writable total: {format_bytes(sum(span.length for span in spans))}")
    for span in spans:
        print(
            "  - "
            f"{span.carrier_id}: offset={span.offset}, length={format_bytes(span.length)}"
        )
    return 0


def wav_create_carrier_command(args: argparse.Namespace) -> int:
    output_path = Path(args.output).expanduser().resolve()
    try:
        span = create_wav_pcm_carrier(
            output_path,
            args.data_size,
            sample_rate=args.sample_rate,
            channels=args.channels,
            bits_per_sample=args.bits_per_sample,
        )
    except (OSError, ValueError, FileExistsError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Created WAV PCM carrier")
    print(f"Output: {format_path(output_path)}")
    print(f"Data size: {format_bytes(args.data_size)}")
    print(f"Format: {args.channels} channel(s), {args.sample_rate} Hz, {args.bits_per_sample}-bit PCM")
    print(f"Writable span: {span.carrier_id}")
    print(f"  Offset: {span.offset}")
    print(f"  Length: {format_bytes(span.length)}")
    return 0


def mp4_create_free_carrier_command(args: argparse.Namespace) -> int:
    output_path = Path(args.output).expanduser().resolve()
    try:
        span = create_mp4_free_carrier(output_path, args.free_size)
    except (OSError, ValueError, FileExistsError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Created MP4 free-box carrier")
    print(f"Output: {format_path(output_path)}")
    print(f"Free box size: {format_bytes(args.free_size)}")
    print(f"Writable span: {span.carrier_id}")
    print(f"  Offset: {span.offset}")
    print(f"  Length: {format_bytes(span.length)}")
    return 0


def mp4_create_uuid_carrier_command(args: argparse.Namespace) -> int:
    output_path = Path(args.output).expanduser().resolve()
    try:
        span = create_mp4_uuid_carrier(output_path, args.payload_size)
    except (OSError, ValueError, FileExistsError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Created MP4 uuid-box carrier")
    print(f"Output: {format_path(output_path)}")
    print(f"UUID payload size: {format_bytes(args.payload_size)}")
    print(f"UUID: {MEDIAFS_MP4_UUID.hex()}")
    print(f"Writable span: {span.carrier_id}")
    print(f"  Offset: {span.offset}")
    print(f"  Length: {format_bytes(span.length)}")
    return 0


def span_info_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    try:
        store = SpanStore(
            discover_existing_spans(
                folder,
                args.recursive,
                include_pcm=args.include_pcm,
                include_mp4_free=args.include_mp4_free,
                include_mp4_uuid=args.include_mp4_uuid,
                include_mkv_void=args.include_mkv_void,
                include_mkv_pcm=args.include_mkv_pcm,
            ),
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
        volume = format_encrypted_mediafs(
            folder,
            prompt_password(confirm=True),
            args.label,
            args.recursive,
            args.block_size,
            include_pcm=args.include_pcm,
            include_mp4_free=args.include_mp4_free,
            include_mp4_uuid=args.include_mp4_uuid,
            include_mkv_void=args.include_mkv_void,
            include_mkv_pcm=args.include_mkv_pcm,
        )
    except (OSError, RuntimeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Formatted encrypted MediaFS metadata")
    print(f"Folder: {format_path(folder)}")
    print(f"Label: {args.label}")
    print(f"Block size: {format_bytes(volume.store.block_size)}")
    print(f"Usable bytes: {format_bytes(volume.store.usable_size)}")
    print(f"Logical blocks: {volume.store.block_count}")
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
        store = open_span_store(
            folder,
            args.recursive,
            args.block_size,
            include_pcm=args.include_pcm,
            include_mp4_free=args.include_mp4_free,
            include_mp4_uuid=args.include_mp4_uuid,
            include_mkv_void=args.include_mkv_void,
            include_mkv_pcm=args.include_mkv_pcm,
        )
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
    store = open_span_store(
        folder,
        args.recursive,
        args.block_size,
        include_pcm=args.include_pcm,
        include_mp4_free=args.include_mp4_free,
        include_mp4_uuid=args.include_mp4_uuid,
        include_mkv_void=args.include_mkv_void,
        include_mkv_pcm=args.include_mkv_pcm,
    )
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
            f"blocks={entry_block_count(entry)}"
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
    print(f"Blocks: {entry_block_count(entry)}")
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
    print(f"Freed blocks: {entry_block_count(entry)}")
    return 0


def mount_command(args: argparse.Namespace) -> int:
    folder = Path(args.folder).expanduser().resolve()
    if not folder.exists():
        raise SystemExit(f"Folder does not exist: {folder}")
    if not folder.is_dir():
        raise SystemExit(f"Path is not a folder: {folder}")

    try:
        password = prompt_password(confirm=False)
        mountpoint = normalize_mountpoint(args.mountpoint)
        fs = create_media_file_system(
            mountpoint,
            folder,
            password,
            label=args.label,
            recursive=args.recursive,
            block_size=args.block_size,
            include_pcm=args.include_pcm,
            include_mp4_free=args.include_mp4_free,
            include_mp4_uuid=args.include_mp4_uuid,
            include_mkv_void=args.include_mkv_void,
            include_mkv_pcm=args.include_mkv_pcm,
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
        print(f"Mounted at {mountpoint}. Press Enter or Ctrl+C to stop.")
        try:
            input()
        except (EOFError, KeyboardInterrupt):
            pass
    finally:
        print("Stopping MediaFS")
        fs.stop()
        store = getattr(fs, "_mediafs_store", None)
        if store is not None:
            store.close()
        print("MediaFS stopped")
    return 0


def rich_wizard_command(args: argparse.Namespace) -> int:
    try:
        rich_console = importlib.import_module("rich.console")
        rich_markup = importlib.import_module("rich.markup")
        rich_panel = importlib.import_module("rich.panel")
        rich_prompt = importlib.import_module("rich.prompt")
        rich_table = importlib.import_module("rich.table")
    except ImportError as exc:
        raise SystemExit("Rich is required for the wizard. Install it with: pip install rich") from exc

    Console = getattr(rich_console, "Console")
    escape_markup = getattr(rich_markup, "escape")
    Panel = getattr(rich_panel, "Panel")
    Confirm = getattr(rich_prompt, "Confirm")
    Prompt = getattr(rich_prompt, "Prompt")
    Table = getattr(rich_table, "Table")

    console = Console()

    def show_panel(title: str, body: str) -> None:
        console.print()
        console.print(Panel(body, title=title, expand=False))

    def rich_path(path: Path) -> str:
        return escape_markup(format_path(path))

    def command_path(path: Path) -> str:
        return f'"{format_path(path)}"'

    def print_command(command: str) -> None:
        console.print("COPY: " + escape_markup(command))

    def mount_volume_interactively(folder: Path, recursive: bool) -> None:
        mountpoint = normalize_mountpoint(Prompt.ask("Mount point", default="X:"))
        mount_password = getpass.getpass("Password: ")
        print_command(
            f"python .\\mediafs.py mount {command_path(folder)} {mountpoint}"
            f"{' --recursive' if recursive else ''} "
            "--include-mkv-void --include-mkv-pcm --include-pcm --include-mp4-free --include-mp4-uuid"
        )
        with console.status("Mounting through WinFsp..."):
            fs = create_media_file_system(
                mountpoint,
                folder,
                mount_password,
                recursive=recursive,
                block_size=DEFAULT_BLOCK_SIZE,
                include_pcm=True,
                include_mp4_free=True,
                include_mp4_uuid=True,
                include_mkv_void=True,
                include_mkv_pcm=True,
                verbose=False,
            )
            fs.start()
        console.print(f"[green]Mounted at {mountpoint}.[/green] Press Enter to unmount.")
        try:
            input()
        finally:
            fs.stop()
            store = getattr(fs, "_mediafs_store", None)
            if store is not None:
                store.close()
            console.print("Unmounted.")

    def show_reports(conservative: PrepareReport, aggressive: PrepareReport) -> None:
        table = Table(title="Maximum Size Estimate")
        table.add_column("Mode")
        table.add_column("Recommended")
        table.add_column("Technical Max")
        table.add_row(
            "Conservative",
            format_bytes(conservative.recommended_total),
            format_bytes(conservative.technical_total),
        )
        table.add_row(
            "Aggressive 480p",
            format_bytes(aggressive.recommended_total),
            format_bytes(aggressive.technical_total),
        )
        console.print(table)

    def show_plan(plan: PreparationPlan) -> None:
        table = Table(title="Preparation Plan")
        table.add_column("#", justify="right")
        table.add_column("Type")
        table.add_column("Size")
        table.add_column("Output")
        for index, carrier in enumerate(plan.selected, start=1):
            table.add_row(
                str(index),
                carrier.strategy.carrier_type,
                format_bytes(carrier.planned_bytes),
                rich_path(carrier.strategy.carrier_path),
            )
        console.print(table)
        console.print(f"Requested: {format_bytes(plan.requested_bytes)}")
        console.print(f"Planned:   {format_bytes(plan.planned_total)}")
        console.print(f"Gap:       {format_bytes(plan.gap)}")
        if plan.required_tools:
            console.print(f"Tools:     {', '.join(plan.required_tools)}")
        for warning in plan.warnings:
            console.print(f"[yellow]Warning:[/yellow] {warning}")

    show_panel(
        "MediaFS Setup Wizard",
        "This is a step-by-step text wizard.\n\n"
        "It will scan a clean media folder, show maximum possible sizes, ask what size "
        "you want, create prepared carrier files, optionally format the encrypted volume, "
        "and optionally mount it.\n\n"
        "Default output policy is safe copies. Replacing originals is optional, destructive, "
        "and requires an explicit confirmation.",
    )

    default_folder = Path.cwd() / "videos"
    folder_text = Prompt.ask(
        "Media folder",
        default=str(default_folder if default_folder.is_dir() else Path.cwd()),
    )
    folder = Path(folder_text).expanduser().resolve()
    if not folder.exists() or not folder.is_dir():
        raise SystemExit(f"Folder does not exist or is not a directory: {folder}")

    recursive = Confirm.ask("Scan subfolders too?", default=True)
    workflow = Prompt.ask(
        "What do you want to do? 1 prepare/setup, 2 mount existing prepared folder",
        choices=["1", "2"],
        default="1",
    )
    if workflow == "2":
        mount_volume_interactively(folder, recursive)
        return 0

    mode_choice = Prompt.ask(
        "Choose mode: 1 conservative recommended, 2 conservative max, 3 aggressive recommended, 4 aggressive max",
        choices=["1", "2", "3", "4"],
        default="1",
    )
    mode, capacity_basis = {
        "1": ("conservative", "recommended"),
        "2": ("conservative", "technical"),
        "3": ("aggressive", "recommended"),
        "4": ("aggressive", "technical"),
    }[mode_choice]
    print_command(
        f"python .\\mediafs.py prepare {command_path(folder)}"
        + (" --recursive" if recursive else "")
    )

    with console.status("Scanning folder and calculating maximum sizes..."):
        conservative_report = build_prepare_report(folder, "conservative", recursive)
        aggressive_report = build_prepare_report(
            folder,
            "aggressive",
            recursive,
        )

    show_reports(conservative_report, aggressive_report)
    for warning in (
        aggressive_report.warnings if mode == "aggressive" else conservative_report.warnings
    ):
        console.print(f"[yellow]Warning:[/yellow] {warning}")

    selected_report = aggressive_report if mode == "aggressive" else conservative_report
    selected_max = (
        selected_report.technical_total
        if capacity_basis == "technical"
        else selected_report.recommended_total
    )

    size_text = Prompt.ask(
        f"Virtual disk size, maximum shown is {format_bytes(selected_max)}",
        default=format_size_token(selected_max),
    )
    try:
        requested_size = parse_size(size_text)
    except argparse.ArgumentTypeError as exc:
        raise SystemExit(str(exc)) from exc

    print_command(
        f"python .\\mediafs.py prepare-plan {command_path(folder)} "
        f"--size {size_text} --mode {mode} --capacity-basis {capacity_basis}"
        f"{' --recursive' if recursive else ''}"
    )
    with console.status("Building preparation plan..."):
        plan = build_preparation_plan(
            folder=folder,
            mode=mode,
            recursive=recursive,
            requested_bytes=requested_size,
            capacity_basis=capacity_basis,
            block_size=DEFAULT_BLOCK_SIZE,
        )
    show_plan(plan)

    output_policy = Prompt.ask(
        "Output policy",
        choices=["copy", "replace"],
        default="copy",
    )
    if output_policy == "replace":
        replace_candidates = carriers_that_replace_sources(plan)
        console.print(
            "[yellow]Replace mode is destructive.[/yellow] "
            "It creates the prepared MKV replacement first, then removes the original video file. "
            "Audio extraction carriers do not replace video sources."
        )
        console.print(f"Original video files that would be removed: {len(replace_candidates)}")
        for carrier in replace_candidates:
            console.print(
                f"  {rich_path(carrier.strategy.source_path)} -> "
                f"{rich_path(carrier.strategy.carrier_path)}"
            )
        if not replace_candidates:
            console.print("[yellow]No replaceable video carriers are in this plan; using copy mode.[/yellow]")
            output_policy = "copy"
        else:
            confirmation = Prompt.ask("Type REPLACE to allow removing those originals", default="")
            if confirmation != "REPLACE":
                console.print("Using safe copy mode.")
                output_policy = "copy"
    if output_policy == "copy":
        console.print("Output policy: safe prepared copies")
    else:
        console.print(
            "Output policy: replace original videos after prepared replacements are created"
        )

    if Confirm.ask("Create prepared carriers now?", default=False):
        policy_arg = "replace-originals" if output_policy == "replace" else "copy"
        print_command(
            f"python .\\mediafs.py prepare-carriers {command_path(folder)} "
            f"--size {size_text} --mode {mode} --capacity-basis {capacity_basis}"
            f"{' --recursive' if recursive else ''} --output-policy {policy_arg} --yes"
        )
        with console.status("Creating carrier files. This may take a long time for video..."):
            preflight_direct_carrier_creation(plan)
            if output_policy == "replace":
                preflight_replace_originals(plan)
            created_spans: list[Span] = []
            for carrier in plan.selected:
                if is_directly_buildable_planned_carrier(carrier):
                    created_spans.extend(create_direct_planned_carrier(carrier))
            replaced_sources = (
                replace_original_sources_after_creation(plan)
                if output_policy == "replace"
                else []
            )
        console.print(
            f"[green]Done.[/green] Created {format_bytes(sum(span.length for span in created_spans))} "
            f"across {len(created_spans)} writable span(s)."
        )
        for path, carrier_type, count, total in summarize_spans(created_spans):
            console.print(
                f"  {rich_path(path)} - {format_bytes(total)} across {count} span(s), type={carrier_type}"
            )
        if replaced_sources:
            console.print("Removed original source videos:")
            for source_path, carrier_path in replaced_sources:
                console.print(
                    f"  {rich_path(source_path)} (replacement: {rich_path(carrier_path)})"
                )

    formatted_now = False
    if Confirm.ask("Format encrypted MediaFS metadata now?", default=False):
        label = Prompt.ask("Volume label", default=DEFAULT_VOLUME_LABEL)
        password = getpass.getpass("Password: ")
        confirm_password = getpass.getpass("Confirm password: ")
        if not password:
            raise SystemExit("Password must not be empty")
        if not hmac.compare_digest(password, confirm_password):
            raise SystemExit("Passwords do not match")
        with console.status("Formatting encrypted volume metadata..."):
            volume = format_encrypted_mediafs(
                folder,
                password,
                label,
                recursive,
                DEFAULT_BLOCK_SIZE,
            )
        console.print(f"[green]Formatted.[/green] Usable size: {format_bytes(volume.store.usable_size)}")
        formatted_now = True

    mount_question = (
        "Mount now?"
        if formatted_now
        else "Mount existing encrypted MediaFS metadata from this folder now?"
    )
    if Confirm.ask(mount_question, default=False):
        mount_volume_interactively(folder, recursive)

    return 0


def legacy_textual_tui_command(args: argparse.Namespace) -> int:
    try:
        textual_app = importlib.import_module("textual.app")
        textual_containers = importlib.import_module("textual.containers")
        textual_screen = importlib.import_module("textual.screen")
        textual_widgets = importlib.import_module("textual.widgets")
    except ImportError as exc:
        raise SystemExit(
            "Textual is required for the TUI. Install it with: pip install textual"
        ) from exc

    App = getattr(textual_app, "App")
    Container = getattr(textual_containers, "Container")
    Horizontal = getattr(textual_containers, "Horizontal")
    Vertical = getattr(textual_containers, "Vertical")
    VerticalScroll = getattr(textual_containers, "VerticalScroll")
    Screen = getattr(textual_screen, "Screen")
    Button = getattr(textual_widgets, "Button")
    Checkbox = getattr(textual_widgets, "Checkbox")
    Footer = getattr(textual_widgets, "Footer")
    Header = getattr(textual_widgets, "Header")
    Input = getattr(textual_widgets, "Input")
    RichLog = getattr(textual_widgets, "RichLog")
    Select = getattr(textual_widgets, "Select")
    Static = getattr(textual_widgets, "Static")

    class WizardScreen(Screen):
        def clean_log(self) -> None:
            self.query_one("#log", RichLog).clear()

        def write_log(self, message: str) -> None:
            self.query_one("#log", RichLog).write(message)

        def set_status(self, message: str) -> None:
            self.query_one("#status", Static).update(f"Status: {message}")

        def command_log(self, command: str) -> None:
            self.write_log(f"COPY: {command}")

        def run_background(self, label: str, target, on_success) -> None:
            self.set_status(f"WORKING - {label}. This may take a while for large media.")
            self.write_log(f"WORKING: {label}")

            def worker() -> None:
                try:
                    result = target()
                except Exception as exc:
                    self.app.call_from_thread(self._background_failed, label, exc)
                else:
                    self.app.call_from_thread(self._background_succeeded, label, on_success, result)

            threading.Thread(target=worker, daemon=True).start()

        def _background_failed(self, label: str, exc: Exception) -> None:
            self.set_status(f"ERROR - {label} failed")
            self.write_log(f"ERROR: {exc}")

        def _background_succeeded(self, label: str, on_success, result) -> None:
            self.set_status(f"DONE - {label} complete")
            on_success(result)

    class FolderScreen(WizardScreen):
        def compose(self):
            default_folder = Path.cwd() / "videos"
            default_folder_text = str(default_folder if default_folder.is_dir() else Path.cwd())
            yield Header()
            yield Container(
                Static("Step 1: Source Folder", classes="title"),
                Static("Choose the folder containing clean source media files."),
                Static("Tip: use a fresh test folder. Repeated runs in the same folder create numbered carrier names."),
                Static("Media folder path"),
                Input(value=default_folder_text, placeholder="D:\\media-folder", id="folder"),
                Checkbox("Scan recursively", value=True, id="recursive"),
                Horizontal(
                    Button("Scan", id="scan", variant="primary"),
                    Button("Next", id="next"),
                    classes="buttons",
                ),
                Static("Status: idle", id="status"),
                RichLog(id="log", wrap=True),
                classes="screen",
            )
            yield Footer()

        def on_mount(self) -> None:
            if self.app.folder is not None:
                self.query_one("#folder", Input).value = str(self.app.folder)
            self.query_one("#recursive", Checkbox).value = self.app.recursive
            self.write_log("This screen only scans and estimates. It does not create files.")
            self.write_log("Clean-folder warning: avoid generated * archive*.mkv and * 480p.mkv files.")

        def on_button_pressed(self, event) -> None:
            if event.button.id == "scan":
                self.scan_folder()
            elif event.button.id == "next":
                if self.app.folder is None:
                    self.scan_folder(push_next=True)
                else:
                    self.app.push_screen(PlanScreen())

        def scan_folder(self, push_next: bool = False) -> None:
            folder_text = self.query_one("#folder", Input).value.strip()
            recursive = bool(self.query_one("#recursive", Checkbox).value)
            folder = Path(folder_text).expanduser().resolve()
            self.clean_log()
            if not folder.exists() or not folder.is_dir():
                self.set_status("Folder is invalid")
                self.write_log(f"ERROR: Folder does not exist or is not a directory: {folder}")
                return
            self.command_log(
                f"python .\\mediafs.py prepare {format_path(folder)}"
                f"{' --recursive' if recursive else ''}"
            )

            def target():
                return build_prepare_report(folder, "conservative", recursive)

            def success(report: PrepareReport) -> None:
                self.app.folder = folder
                self.app.recursive = recursive
                self.app.report = report
                self.write_log(f"Recognized media files: {len(report.files)}")
                self.write_log(f"Carrier strategies: {len(report.strategies)}")
                self.write_log(f"Recommended max: {format_bytes(report.recommended_total)}")
                self.write_log(f"Technical max: {format_bytes(report.technical_total)}")
                for warning in report.warnings:
                    self.write_log(f"Warning: {warning}")
                if push_next:
                    self.app.push_screen(PlanScreen())

            self.run_background("Scanning folder", target, success)

    class PlanScreen(WizardScreen):
        def compose(self):
            yield Header()
            yield Container(
                Static("Step 2: Plan Capacity", classes="title"),
                Static("Pick the visible disk size you want. Use normal units like 512MB or 4GB."),
                Static("Target disk size"),
                Input(value="512MB", placeholder="512MB", id="size"),
                Static("Preparation mode"),
                Select(
                    [
                        ("Conservative: preserve quality, remux/copy media", "conservative"),
                        ("Aggressive: create lower-quality 480p proxy copies", "aggressive"),
                    ],
                    value="conservative",
                    id="mode",
                ),
                Static("Capacity estimate"),
                Select(
                    [
                        ("Recommended: less suspicious", "recommended"),
                        ("Technical maximum: more obvious", "technical"),
                    ],
                    value="recommended",
                    id="capacity",
                ),
                Horizontal(
                    Button("Back", id="back"),
                    Button("Build Plan", id="plan", variant="primary"),
                    Button("Next", id="next"),
                    classes="buttons",
                ),
                Static("Status: idle", id="status"),
                RichLog(id="log", wrap=True),
                classes="screen",
            )
            yield Footer()

        def on_mount(self) -> None:
            if self.app.plan is not None:
                self.render_plan(self.app.plan)
            else:
                self.write_log("Enter a target disk size, then build a plan.")

        def on_button_pressed(self, event) -> None:
            if event.button.id == "back":
                self.app.pop_screen()
            elif event.button.id == "plan":
                self.build_plan()
            elif event.button.id == "next":
                if self.app.plan is None:
                    self.build_plan(push_next=True)
                else:
                    self.app.push_screen(PrepareScreen())

        def build_plan(self, push_next: bool = False) -> None:
            if self.app.folder is None:
                self.write_log("ERROR: Select a folder first.")
                return
            try:
                size_text = self.query_one("#size", Input).value.strip()
                requested_size = parse_size(size_text)
            except argparse.ArgumentTypeError as exc:
                self.write_log(f"ERROR: {exc}")
                return
            mode = str(self.query_one("#mode", Select).value or "conservative")
            capacity_basis = str(self.query_one("#capacity", Select).value or "recommended")
            self.clean_log()
            self.command_log(
                f"python .\\mediafs.py prepare-plan {format_path(self.app.folder)} "
                f"--size {size_text} --mode {mode} --capacity-basis {capacity_basis}"
                f"{' --recursive' if self.app.recursive else ''}"
            )

            def target():
                return build_preparation_plan(
                    folder=self.app.folder,
                    mode=mode,
                    recursive=self.app.recursive,
                    requested_bytes=requested_size,
                    capacity_basis=capacity_basis,
                    block_size=DEFAULT_BLOCK_SIZE,
                    include_generated_sources=False,
                )

            def success(plan: PreparationPlan) -> None:
                self.app.plan = plan
                self.render_plan(plan)
                if push_next:
                    self.app.push_screen(PrepareScreen())

            self.run_background("Building plan", target, success)

        def render_plan(self, plan: PreparationPlan) -> None:
            self.write_log(f"Requested: {format_bytes(plan.requested_bytes)}")
            self.write_log(f"Planned writable: {format_bytes(plan.planned_total)}")
            self.write_log(f"Gap: {format_bytes(plan.gap)}")
            if plan.required_tools:
                self.write_log(f"Tools: {', '.join(plan.required_tools)}")
            for warning in plan.warnings:
                self.write_log(f"Warning: {warning}")
            for index, carrier in enumerate(plan.selected, start=1):
                strategy = carrier.strategy
                self.write_log(
                    f"[{index}] {strategy.carrier_type} {format_bytes(carrier.planned_bytes)} -> "
                    f"{format_path(strategy.carrier_path)}"
                )

    class PrepareScreen(WizardScreen):
        def compose(self):
            yield Header()
            yield Container(
                Static("Step 3: Create Carriers", classes="title"),
                Static("This creates new prepared media files. Originals are not modified."),
                Static("If you are testing repeatedly, delete old generated carriers first."),
                Horizontal(
                    Button("Back", id="back"),
                    Button("Create Carriers", id="create", variant="error"),
                    Button("Next", id="next"),
                    classes="buttons",
                ),
                Static("Status: idle", id="status"),
                RichLog(id="log", wrap=True),
                classes="screen",
            )
            yield Footer()

        def on_mount(self) -> None:
            plan = self.app.plan
            if plan is None:
                self.write_log("No plan yet.")
                return
            self.clean_log()
            self.write_log("Clean-folder warning: delete old generated carriers before repeating tests.")
            self.command_log(
                f"python .\\mediafs.py prepare-carriers {format_path(plan.folder)} "
                f"--size {format_bytes(plan.requested_bytes).replace(' ', '')} "
                f"--mode {plan.mode} --capacity-basis {plan.capacity_basis}"
                f"{' --recursive' if plan.recursive else ''} --yes"
            )
            buildable = [carrier for carrier in plan.selected if is_directly_buildable_planned_carrier(carrier)]
            unsupported = [
                carrier for carrier in plan.selected if not is_directly_buildable_planned_carrier(carrier)
            ]
            self.write_log(f"Buildable now: {len(buildable)}")
            if unsupported:
                self.write_log(f"Not implemented yet: {len(unsupported)}")
            for carrier in plan.selected:
                self.write_log(f"Will create: {format_path(carrier.strategy.carrier_path)}")

        def on_button_pressed(self, event) -> None:
            if event.button.id == "back":
                self.app.pop_screen()
            elif event.button.id == "create":
                self.create_carriers()
            elif event.button.id == "next":
                self.app.push_screen(FormatScreen())

        def create_carriers(self) -> None:
            plan = self.app.plan
            if plan is None:
                self.write_log("ERROR: Build a plan first.")
                return

            def target():
                preflight_direct_carrier_creation(plan)
                created_spans: list[Span] = []
                for carrier in plan.selected:
                    if is_directly_buildable_planned_carrier(carrier):
                        created_spans.extend(create_direct_planned_carrier(carrier))
                return created_spans

            def success(created_spans: list[Span]) -> None:
                self.app.created_spans = created_spans
                if not created_spans:
                    self.write_log("No carriers were created.")
                else:
                    self.write_log("DONE: Carrier creation finished.")
                for path, carrier_type, count, total in summarize_spans(created_spans):
                    self.write_log(
                        f"Created: {format_path(path)} {format_bytes(total)} "
                        f"across {count} span(s), type={carrier_type}"
                    )

            self.run_background("Creating carriers", target, success)

    class FormatScreen(WizardScreen):
        def compose(self):
            yield Header()
            yield Container(
                Static("Step 4: Format Encrypted Volume", classes="title"),
                Static("This writes encrypted MediaFS metadata into the prepared carrier spans."),
                Static("Volume label"),
                Input(value=DEFAULT_VOLUME_LABEL, placeholder="Volume label", id="label"),
                Static("Password"),
                Input(placeholder="Password", password=True, id="password"),
                Static("Confirm password"),
                Input(placeholder="Confirm password", password=True, id="confirm"),
                Horizontal(
                    Button("Back", id="back"),
                    Button("Format", id="format", variant="error"),
                    Button("Next", id="next"),
                    classes="buttons",
                ),
                Static("Status: idle", id="status"),
                RichLog(id="log", wrap=True),
                classes="screen",
            )
            yield Footer()

        def on_mount(self) -> None:
            self.write_log("Formatting writes encrypted metadata into the first logical block.")
            self.write_log("Carrier discovery uses parsed media spans; no manifest files are used.")

        def on_button_pressed(self, event) -> None:
            if event.button.id == "back":
                self.app.pop_screen()
            elif event.button.id == "format":
                self.format_volume()
            elif event.button.id == "next":
                self.app.push_screen(MountScreen())

        def format_volume(self) -> None:
            if self.app.folder is None:
                self.write_log("ERROR: Select a folder first.")
                return
            password = self.query_one("#password", Input).value
            confirm = self.query_one("#confirm", Input).value
            label = self.query_one("#label", Input).value.strip() or DEFAULT_VOLUME_LABEL
            self.clean_log()
            if not password:
                self.write_log("ERROR: Password must not be empty.")
                return
            if not hmac.compare_digest(password, confirm):
                self.write_log("ERROR: Passwords do not match.")
                return

            def target():
                return format_encrypted_mediafs(
                    self.app.folder,
                    password,
                    label,
                    self.app.recursive,
                    DEFAULT_BLOCK_SIZE,
                )

            def success(volume: EncryptedVolume) -> None:
                self.app.formatted = True
                self.write_log("DONE: Formatting finished.")
                self.write_log(f"Formatted label: {label}")
                self.write_log(f"Usable bytes: {format_bytes(volume.store.usable_size)}")
                self.write_log(f"Logical blocks: {volume.store.block_count}")

            self.run_background("Formatting volume", target, success)

    class MountScreen(WizardScreen):
        def compose(self):
            yield Header()
            yield Container(
                Static("Step 5: Mount", classes="title"),
                Static("Choose an unused Windows drive letter or mount point."),
                Static("Mount point"),
                Input(value="X:", placeholder="X:", id="mountpoint"),
                Static("Password"),
                Input(placeholder="Password", password=True, id="password"),
                Horizontal(
                    Button("Back", id="back"),
                    Button("Mount", id="mount", variant="primary"),
                    Button("Unmount", id="unmount"),
                    Button("Quit", id="quit"),
                    classes="buttons",
                ),
                Static("Status: idle", id="status"),
                RichLog(id="log", wrap=True),
                classes="screen",
            )
            yield Footer()

        def on_mount(self) -> None:
            self.write_log("Mount requires WinFsp and winfspy in this Python environment.")

        def on_button_pressed(self, event) -> None:
            if event.button.id == "back":
                self.app.pop_screen()
            elif event.button.id == "mount":
                self.mount_volume()
            elif event.button.id == "unmount":
                self.unmount_volume()
            elif event.button.id == "quit":
                self.unmount_volume()
                self.app.exit()

        def mount_volume(self) -> None:
            if self.app.folder is None:
                self.write_log("ERROR: Select a folder first.")
                return
            mountpoint = self.query_one("#mountpoint", Input).value.strip()
            password = self.query_one("#password", Input).value
            self.clean_log()
            if not mountpoint:
                self.write_log("ERROR: Mount point is required, e.g. X:")
                return
            if not password:
                self.write_log("ERROR: Password is required.")
                return
            self.command_log(
                f"python .\\mediafs.py mount {format_path(self.app.folder)} {mountpoint}"
                f"{' --recursive' if self.app.recursive else ''} --include-mkv-void --include-mkv-pcm --include-pcm --include-mp4-free --include-mp4-uuid"
            )

            def target():
                fs = create_media_file_system(
                    mountpoint,
                    self.app.folder,
                    password,
                    recursive=self.app.recursive,
                    block_size=DEFAULT_BLOCK_SIZE,
                    include_pcm=True,
                    include_mp4_free=True,
                    include_mp4_uuid=True,
                    include_mkv_void=True,
                    include_mkv_pcm=True,
                    verbose=False,
                )
                fs.start()
                return fs

            def success(fs) -> None:
                self.app.mounted_fs = fs
                self.write_log("DONE: Mount is active.")
                self.write_log(f"Mounted at {mountpoint}. Use Unmount before quitting.")

            self.run_background("Mounting volume", target, success)

        def unmount_volume(self) -> None:
            fs = self.app.mounted_fs
            if fs is None:
                self.write_log("No mounted filesystem to stop.")
                return
            try:
                fs.stop()
            except Exception as exc:
                self.write_log(f"ERROR: Failed to stop filesystem: {exc}")
                return
            self.app.mounted_fs = None
            self.write_log("Unmounted.")

    def tui_size_token(size: int) -> str:
        if size >= GIB and size % GIB == 0:
            return f"{size // GIB}GB"
        if size >= MIB and size % MIB == 0:
            return f"{size // MIB}MB"
        return str(size)

    class GuidedWizardScreen(WizardScreen):
        def compose(self):
            default_folder = Path.cwd() / "videos"
            default_folder_text = str(default_folder if default_folder.is_dir() else Path.cwd())
            yield Header()
            yield Container(
                Static("MediaFS Setup Wizard", classes="title"),
                Static("", id="guide"),
                Input(value=default_folder_text, id="answer"),
                Horizontal(
                    Button("Back", id="back"),
                    Button("Continue", id="continue", variant="primary"),
                    Button("Quit", id="quit"),
                    classes="buttons",
                ),
                Static("Status: idle", id="status"),
                RichLog(id="log", wrap=True),
                classes="screen",
            )
            yield Footer()

        def on_mount(self) -> None:
            self.step = "folder"
            self.history: list[str] = []
            self.selected_mode = "conservative"
            self.selected_basis = "recommended"
            self.selected_size = 0
            self.label = DEFAULT_VOLUME_LABEL
            self.password = ""
            self.mountpoint = "X:"
            self.render_step()

        def answer_input(self) -> str:
            return self.query_one("#answer", Input).value.strip()

        def set_answer(self, value: str, password: bool = False) -> None:
            input_widget = self.query_one("#answer", Input)
            input_widget.value = value
            input_widget.password = password

        def guide(self, text: str) -> None:
            self.query_one("#guide", Static).update(text)

        def transition(self, step: str) -> None:
            self.history.append(self.step)
            self.step = step
            self.render_step()

        def on_button_pressed(self, event) -> None:
            if event.button.id == "quit":
                self.app.exit()
            elif event.button.id == "back":
                self.go_back()
            elif event.button.id == "continue":
                self.continue_step()

        def go_back(self) -> None:
            if not self.history:
                self.write_log("Already at the first step.")
                return
            self.step = self.history.pop()
            self.render_step()

        def render_step(self) -> None:
            if self.step == "folder":
                self.guide(
                    "Step 1 of 7: Choose the folder with your clean source media.\n\n"
                    "Use a folder with normal videos/audio. For testing, avoid old generated "
                    "files like archive.mkv or 480p.mkv.\n\n"
                    "Press Continue to scan the folder and calculate maximum sizes."
                )
                if self.app.folder is not None:
                    self.set_answer(str(self.app.folder), password=False)
                else:
                    current = self.answer_input() or str(Path.cwd())
                    self.set_answer(current, password=False)
                self.set_status("idle - waiting for folder")
            elif self.step == "settings":
                self.guide(
                    "Step 2 of 7: Choose how cautious the plan should be.\n\n"
                    "The scan is done. Maximum capacity for this folder:\n\n"
                    f"1. Conservative, recommended: {format_bytes(self.app.conservative_report.recommended_total)}\n"
                    f"2. Conservative, technical max: {format_bytes(self.app.conservative_report.technical_total)}\n"
                    f"3. Aggressive 480p, recommended: {format_bytes(self.app.aggressive_report.recommended_total)}\n"
                    f"4. Aggressive 480p, technical max: {format_bytes(self.app.aggressive_report.technical_total)}\n\n"
                    "Type 1, 2, 3, or 4. Recommended means less suspicious. Technical max means more obvious."
                )
                self.set_answer("1", password=False)
                self.set_status("idle - choose capacity mode")
            elif self.step == "size":
                max_size = self.selected_max_size()
                self.guide(
                    "Step 3 of 7: Choose the virtual disk size.\n\n"
                    f"Selected maximum: {format_bytes(max_size)}.\n"
                    "Type the size you want, for example 512MB or 4GB. "
                    "The default below uses the selected maximum."
                )
                self.set_answer(tui_size_token(max_size), password=False)
                self.set_status("idle - choose disk size")
            elif self.step == "plan":
                plan = self.app.plan
                self.guide(
                    "Step 4 of 7: Review the plan.\n\n"
                    "The log below lists what will be created. Type yes and press Continue "
                    "to create carriers, or type no to skip creation and go to formatting."
                )
                self.set_answer("yes", password=False)
                self.set_status("idle - review plan")
                if plan is not None:
                    self.render_plan_summary(plan)
            elif self.step == "format_label":
                self.guide(
                    "Step 5 of 7: Format the encrypted volume.\n\n"
                    "Formatting writes encrypted MediaFS metadata into the prepared spans. "
                    "It does not create a manifest file.\n\n"
                    "Enter a volume label."
                )
                self.set_answer(DEFAULT_VOLUME_LABEL, password=False)
                self.set_status("idle - enter volume label")
            elif self.step == "format_password":
                self.guide("Enter the password for this MediaFS volume.")
                self.set_answer("", password=True)
                self.set_status("idle - enter password")
            elif self.step == "format_confirm":
                self.guide("Confirm the password.")
                self.set_answer("", password=True)
                self.set_status("idle - confirm password")
            elif self.step == "mount_point":
                self.guide(
                    "Step 6 of 7: Mount the volume.\n\n"
                    "Enter an unused Windows drive letter or mount point, for example X:."
                )
                self.set_answer(self.mountpoint, password=False)
                self.set_status("idle - enter mount point")
            elif self.step == "mount_password":
                self.guide("Enter the volume password to mount.")
                self.set_answer("", password=True)
                self.set_status("idle - enter mount password")
            elif self.step == "done":
                self.guide(
                    "Step 7 of 7: Done.\n\n"
                    "If mounted, keep this process open. Use Ctrl+Q or Quit when finished."
                )
                self.set_answer("", password=False)
                self.set_status("done")

        def selected_max_size(self) -> int:
            if self.selected_mode == "aggressive":
                report = self.app.aggressive_report
            else:
                report = self.app.conservative_report
            return report.technical_total if self.selected_basis == "technical" else report.recommended_total

        def continue_step(self) -> None:
            if self.step == "folder":
                self.scan_folder()
            elif self.step == "settings":
                self.choose_settings()
            elif self.step == "size":
                self.build_plan()
            elif self.step == "plan":
                if self.answer_input().lower() in {"y", "yes"}:
                    self.create_carriers()
                else:
                    self.transition("format_label")
            elif self.step == "format_label":
                self.label = self.answer_input() or DEFAULT_VOLUME_LABEL
                self.transition("format_password")
            elif self.step == "format_password":
                self.password = self.answer_input()
                if not self.password:
                    self.write_log("ERROR: Password must not be empty.")
                    return
                self.transition("format_confirm")
            elif self.step == "format_confirm":
                if not hmac.compare_digest(self.password, self.answer_input()):
                    self.write_log("ERROR: Passwords do not match.")
                    return
                self.format_volume()
            elif self.step == "mount_point":
                self.mountpoint = self.answer_input() or "X:"
                self.transition("mount_password")
            elif self.step == "mount_password":
                self.password = self.answer_input()
                if not self.password:
                    self.write_log("ERROR: Password is required.")
                    return
                self.mount_volume()

        def scan_folder(self) -> None:
            folder = Path(self.answer_input()).expanduser().resolve()
            self.clean_log()
            if not folder.exists() or not folder.is_dir():
                self.set_status("ERROR - invalid folder")
                self.write_log(f"ERROR: Folder does not exist or is not a directory: {folder}")
                return
            self.app.folder = folder
            self.app.recursive = True
            self.command_log(f"python .\\mediafs.py prepare {format_path(folder)} --recursive")

            def target():
                conservative = build_prepare_report(folder, "conservative", True)
                aggressive = build_prepare_report(folder, "aggressive", True)
                return conservative, aggressive

            def success(result) -> None:
                conservative, aggressive = result
                self.app.conservative_report = conservative
                self.app.aggressive_report = aggressive
                self.write_log(f"Source media files: {len(conservative.files)}")
                self.write_log(f"Conservative recommended max: {format_bytes(conservative.recommended_total)}")
                self.write_log(f"Conservative technical max: {format_bytes(conservative.technical_total)}")
                self.write_log(f"Aggressive recommended max: {format_bytes(aggressive.recommended_total)}")
                self.write_log(f"Aggressive technical max: {format_bytes(aggressive.technical_total)}")
                for warning in conservative.warnings:
                    self.write_log(f"Warning: {warning}")
                self.transition("settings")

            self.run_background("Scanning and calculating maximums", target, success)

        def choose_settings(self) -> None:
            choice = self.answer_input() or "1"
            options = {
                "1": ("conservative", "recommended"),
                "2": ("conservative", "technical"),
                "3": ("aggressive", "recommended"),
                "4": ("aggressive", "technical"),
            }
            if choice not in options:
                self.write_log("ERROR: Type 1, 2, 3, or 4.")
                return
            self.selected_mode, self.selected_basis = options[choice]
            self.write_log(f"Selected: {self.selected_mode}, {self.selected_basis}")
            self.transition("size")

        def build_plan(self) -> None:
            if self.app.folder is None:
                self.write_log("ERROR: Choose a folder first.")
                return
            try:
                size_text = self.answer_input()
                self.selected_size = parse_size(size_text)
            except argparse.ArgumentTypeError as exc:
                self.write_log(f"ERROR: {exc}")
                return
            self.clean_log()
            self.command_log(
                f"python .\\mediafs.py prepare-plan {format_path(self.app.folder)} "
                f"--recursive --size {size_text} --mode {self.selected_mode} "
                f"--capacity-basis {self.selected_basis}"
            )

            def target():
                return build_preparation_plan(
                    folder=self.app.folder,
                    mode=self.selected_mode,
                    recursive=True,
                    requested_bytes=self.selected_size,
                    capacity_basis=self.selected_basis,
                    block_size=DEFAULT_BLOCK_SIZE,
                )

            def success(plan: PreparationPlan) -> None:
                self.app.plan = plan
                self.transition("plan")

            self.run_background("Building preparation plan", target, success)

        def render_plan_summary(self, plan: PreparationPlan) -> None:
            self.clean_log()
            self.write_log(f"Requested size: {format_bytes(plan.requested_bytes)}")
            self.write_log(f"Planned writable size: {format_bytes(plan.planned_total)}")
            self.write_log(f"Remaining gap: {format_bytes(plan.gap)}")
            if plan.required_tools:
                self.write_log(f"Tools needed: {', '.join(plan.required_tools)}")
            for warning in plan.warnings:
                self.write_log(f"Warning: {warning}")
            for index, carrier in enumerate(plan.selected, start=1):
                self.write_log(
                    f"{index}. {carrier.strategy.carrier_type}: "
                    f"{format_bytes(carrier.planned_bytes)} -> {format_path(carrier.strategy.carrier_path)}"
                )

        def create_carriers(self) -> None:
            plan = self.app.plan
            if plan is None:
                self.write_log("ERROR: Build a plan first.")
                return
            self.clean_log()
            self.command_log(
                f"python .\\mediafs.py prepare-carriers {format_path(plan.folder)} "
                f"--recursive --size {tui_size_token(plan.requested_bytes)} "
                f"--mode {plan.mode} --capacity-basis {plan.capacity_basis} --yes"
            )

            def target():
                preflight_direct_carrier_creation(plan)
                created_spans: list[Span] = []
                for carrier in plan.selected:
                    if is_directly_buildable_planned_carrier(carrier):
                        created_spans.extend(create_direct_planned_carrier(carrier))
                return created_spans

            def success(created_spans: list[Span]) -> None:
                self.app.created_spans = created_spans
                self.write_log("DONE: Carrier creation finished.")
                for path, carrier_type, count, total in summarize_spans(created_spans):
                    self.write_log(
                        f"Created {format_bytes(total)} in {format_path(path)} "
                        f"across {count} span(s), type={carrier_type}"
                    )
                self.transition("format_label")

            self.run_background("Creating carrier files", target, success)

        def format_volume(self) -> None:
            if self.app.folder is None:
                self.write_log("ERROR: Choose a folder first.")
                return
            self.clean_log()
            self.write_log("Formatting encrypted metadata. This may take a moment.")

            def target():
                return format_encrypted_mediafs(
                    self.app.folder,
                    self.password,
                    self.label,
                    True,
                    DEFAULT_BLOCK_SIZE,
                )

            def success(volume: EncryptedVolume) -> None:
                self.app.formatted = True
                self.write_log("DONE: Volume formatted.")
                self.write_log(f"Usable size: {format_bytes(volume.store.usable_size)}")
                self.transition("mount_point")

            self.run_background("Formatting encrypted volume", target, success)

        def mount_volume(self) -> None:
            if self.app.folder is None:
                self.write_log("ERROR: Choose a folder first.")
                return
            self.clean_log()
            self.command_log(
                f"python .\\mediafs.py mount {format_path(self.app.folder)} {self.mountpoint} "
                "--recursive --include-mkv-void --include-mkv-pcm --include-pcm --include-mp4-free --include-mp4-uuid"
            )

            def target():
                fs = create_media_file_system(
                    self.mountpoint,
                    self.app.folder,
                    self.password,
                    recursive=True,
                    block_size=DEFAULT_BLOCK_SIZE,
                    include_pcm=True,
                    include_mp4_free=True,
                    include_mp4_uuid=True,
                    include_mkv_void=True,
                    include_mkv_pcm=True,
                    verbose=False,
                )
                fs.start()
                return fs

            def success(fs) -> None:
                self.app.mounted_fs = fs
                self.write_log(f"DONE: Mounted at {self.mountpoint}. Keep this window open.")
                self.transition("done")

            self.run_background("Mounting volume", target, success)

    class MediaFSTuiApp(App):
        TITLE = "MediaFS"
        CSS = """
        .screen {
            padding: 1 2;
        }
        .title {
            text-style: bold;
            margin-bottom: 1;
        }
        .buttons {
            height: auto;
            margin: 1 0;
        }
        Input, Select {
            margin-bottom: 1;
        }
        #status {
            margin: 1 0;
            text-style: bold;
        }
        RichLog {
            height: 1fr;
            border: solid $primary;
        }
        """
        BINDINGS = [("q", "quit", "Quit")]

        def __init__(self):
            super().__init__()
            self.folder: Path | None = None
            self.recursive = True
            self.report: PrepareReport | None = None
            self.conservative_report: PrepareReport | None = None
            self.aggressive_report: PrepareReport | None = None
            self.plan: PreparationPlan | None = None
            self.created_spans: list[Span] = []
            self.formatted = False
            self.mounted_fs = None

        def on_mount(self) -> None:
            self.push_screen(GuidedWizardScreen())

        def action_quit(self) -> None:
            if self.mounted_fs is not None:
                try:
                    self.mounted_fs.stop()
                except Exception:
                    pass
            self.exit()

    MediaFSTuiApp().run()
    return 0


def mkv_create_void_carrier_command(args: argparse.Namespace) -> int:
    output_path = Path(args.output).expanduser().resolve()
    try:
        void_size = args.void_size
        span = create_mkv_void_carrier(output_path, void_size)
    except (OSError, ValueError, FileExistsError) as exc:
        raise SystemExit(str(exc)) from exc

    print("Created MKV Void carrier")
    print(f"Output: {format_path(output_path)}")
    print(f"Writable Void span: {format_bytes(span.length)} at offset {span.offset}")
    print("Note: this creates a minimal MKV-like carrier with an EBML header and Void payload.")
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
    parser.add_argument(
        "--include-pcm",
        action="store_true",
        help="include WAV PCM data spans; only use with prepared PCM carrier files",
    )
    parser.add_argument(
        "--include-mp4-free",
        action="store_true",
        help="include MP4 free/skip box spans; only use with prepared MP4 carrier files",
    )
    parser.add_argument(
        "--include-mp4-uuid",
        action="store_true",
        help="include MediaFS MP4 uuid box spans; only use with prepared MP4 carrier files",
    )
    parser.add_argument(
        "--include-mkv-void",
        action="store_true",
        help="include MKV/WebM Void spans; only use with prepared MKV carrier files",
    )
    parser.add_argument(
        "--include-mkv-pcm",
        action="store_true",
        help="include fake PCM translation/commentary track spans in prepared MKV files",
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

    tui = subparsers.add_parser(
        "tui",
        help="open the interactive rich text wizard",
    )
    tui.set_defaults(func=rich_wizard_command)

    prepare_plan = subparsers.add_parser(
        "prepare-plan",
        help="dry-run carrier selection for a requested concealed disk size",
    )
    prepare_plan.add_argument("folder", help="folder containing source media files")
    prepare_plan.add_argument(
        "--size",
        required=True,
        type=parse_size,
        help="requested concealed disk size, e.g. 256MB, 4GB",
    )
    prepare_plan.add_argument(
        "--mode",
        choices=("conservative", "aggressive"),
        default="conservative",
        help="planning mode; aggressive may include quality-loss proxy estimates",
    )
    prepare_plan.add_argument(
        "--aggressive",
        action="store_true",
        help="shortcut for --mode aggressive",
    )
    prepare_plan.add_argument(
        "--capacity-basis",
        choices=("recommended", "technical"),
        default="recommended",
        help="choose recommended naturalness limits or technical maximums",
    )
    prepare_plan.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    prepare_plan.add_argument(
        "--block-size",
        type=parse_size,
        default=DEFAULT_BLOCK_SIZE,
        help="logical block size for alignment, default 4096",
    )
    prepare_plan.add_argument(
        "--include-generated-sources",
        action="store_true",
        help="allow likely prepared/generated carrier files to be used as planning sources",
    )
    prepare_plan.set_defaults(func=prepare_plan_command)

    prepare_carriers = subparsers.add_parser(
        "prepare-carriers",
        help="create directly buildable carriers from a preparation plan",
    )
    prepare_carriers.add_argument("folder", help="folder containing source media files")
    prepare_carriers.add_argument(
        "--size",
        required=True,
        type=parse_size,
        help="requested concealed disk size, e.g. 256MB, 4GB",
    )
    prepare_carriers.add_argument(
        "--mode",
        choices=("conservative", "aggressive"),
        default="conservative",
        help="planning mode; aggressive may include quality-loss proxy estimates",
    )
    prepare_carriers.add_argument(
        "--aggressive",
        action="store_true",
        help="shortcut for --mode aggressive",
    )
    prepare_carriers.add_argument(
        "--capacity-basis",
        choices=("recommended", "technical"),
        default="recommended",
        help="choose recommended naturalness limits or technical maximums",
    )
    prepare_carriers.add_argument(
        "--recursive",
        action="store_true",
        help="scan folder recursively",
    )
    prepare_carriers.add_argument(
        "--block-size",
        type=parse_size,
        default=DEFAULT_BLOCK_SIZE,
        help="logical block size for alignment, default 4096",
    )
    prepare_carriers.add_argument(
        "--include-generated-sources",
        action="store_true",
        help="allow likely prepared/generated carrier files to be used as planning sources",
    )
    prepare_carriers.add_argument(
        "--output-policy",
        choices=("copy", "replace-originals"),
        default="copy",
        help="copy creates prepared carriers beside sources; replace-originals removes original videos after replacement carriers are created",
    )
    prepare_carriers.add_argument(
        "--yes",
        action="store_true",
        help="create directly buildable carrier files",
    )
    prepare_carriers.add_argument(
        "--ffmpeg",
        default="ffmpeg",
        help="ffmpeg executable for remux/proxy MKV workflows",
    )
    prepare_carriers.set_defaults(func=prepare_carriers_command)

    wav_create = subparsers.add_parser(
        "wav-create-carrier",
        help="create a plausible PCM WAV file whose data chunk is a writable span",
    )
    wav_create.add_argument("output", help="new WAV file to create")
    wav_create.add_argument(
        "--data-size",
        required=True,
        type=parse_size,
        help="PCM data chunk size, e.g. 64MB, 512MB, 1GB",
    )
    wav_create.add_argument(
        "--sample-rate",
        type=int,
        default=48000,
        help="PCM sample rate, default 48000",
    )
    wav_create.add_argument(
        "--channels",
        type=int,
        default=2,
        help="PCM channel count, default 2",
    )
    wav_create.add_argument(
        "--bits-per-sample",
        type=int,
        default=16,
        help="PCM bits per sample, default 16",
    )
    wav_create.set_defaults(func=wav_create_carrier_command)

    mp4_create = subparsers.add_parser(
        "mp4-create-free-carrier",
        help="create an MP4-like file containing a large writable free box",
    )
    mp4_create.add_argument("output", help="new MP4 file to create")
    mp4_create.add_argument(
        "--free-size",
        required=True,
        type=parse_size,
        help="MP4 free box payload size, e.g. 64MB, 512MB, 1GB",
    )
    mp4_create.set_defaults(func=mp4_create_free_carrier_command)

    mp4_uuid_create = subparsers.add_parser(
        "mp4-create-uuid-carrier",
        help="create an MP4-like file containing a large writable uuid box",
    )
    mp4_uuid_create.add_argument("output", help="new MP4 file to create")
    mp4_uuid_create.add_argument(
        "--payload-size",
        required=True,
        type=parse_size,
        help="MP4 uuid box payload size, e.g. 64MB, 512MB, 1GB",
    )
    mp4_uuid_create.set_defaults(func=mp4_create_uuid_carrier_command)

    mkv_void_create = subparsers.add_parser(
        "mkv-create-void-carrier",
        help="create a minimal MKV-like file containing a large writable Void element",
    )
    mkv_void_create.add_argument("output", help="new MKV file to create")
    mkv_void_create.add_argument(
        "--void-size",
        required=True,
        type=parse_size,
        help="MKV Void payload size, e.g. 64MB, 512MB, 1GB",
    )
    mkv_void_create.set_defaults(func=mkv_create_void_carrier_command)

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
    span_info.add_argument(
        "--include-pcm",
        action="store_true",
        help="include WAV PCM data spans; only use with prepared PCM carrier files",
    )
    span_info.add_argument(
        "--include-mp4-free",
        action="store_true",
        help="include MP4 free/skip box spans; only use with prepared MP4 carrier files",
    )
    span_info.add_argument(
        "--include-mp4-uuid",
        action="store_true",
        help="include MediaFS MP4 uuid box spans; only use with prepared MP4 carrier files",
    )
    span_info.add_argument(
        "--include-mkv-void",
        action="store_true",
        help="include MKV/WebM Void spans; only use with prepared MKV carrier files",
    )
    span_info.add_argument(
        "--include-mkv-pcm",
        action="store_true",
        help="include fake PCM translation/commentary track spans in prepared MKV files",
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
        "--include-pcm",
        action="store_true",
        help="include WAV PCM data spans; only use with prepared PCM carrier files",
    )
    crypto_format.add_argument(
        "--include-mp4-free",
        action="store_true",
        help="include MP4 free/skip box spans; only use with prepared MP4 carrier files",
    )
    crypto_format.add_argument(
        "--include-mp4-uuid",
        action="store_true",
        help="include MediaFS MP4 uuid box spans; only use with prepared MP4 carrier files",
    )
    crypto_format.add_argument(
        "--include-mkv-void",
        action="store_true",
        help="include MKV/WebM Void spans; only use with prepared MKV carrier files",
    )
    crypto_format.add_argument(
        "--include-mkv-pcm",
        action="store_true",
        help="include fake PCM translation/commentary track spans in prepared MKV files",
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
    crypto_open.add_argument(
        "--include-pcm",
        action="store_true",
        help="include WAV PCM data spans; only use with prepared PCM carrier files",
    )
    crypto_open.add_argument(
        "--include-mp4-free",
        action="store_true",
        help="include MP4 free/skip box spans; only use with prepared MP4 carrier files",
    )
    crypto_open.add_argument(
        "--include-mp4-uuid",
        action="store_true",
        help="include MediaFS MP4 uuid box spans; only use with prepared MP4 carrier files",
    )
    crypto_open.add_argument(
        "--include-mkv-void",
        action="store_true",
        help="include MKV/WebM Void spans; only use with prepared MKV carrier files",
    )
    crypto_open.add_argument(
        "--include-mkv-pcm",
        action="store_true",
        help="include fake PCM translation/commentary track spans in prepared MKV files",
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
        "--include-pcm",
        action="store_true",
        help="include WAV PCM data spans; only use with prepared PCM carrier files",
    )
    mount.add_argument(
        "--include-mp4-free",
        action="store_true",
        help="include MP4 free/skip box spans; only use with prepared MP4 carrier files",
    )
    mount.add_argument(
        "--include-mp4-uuid",
        action="store_true",
        help="include MediaFS MP4 uuid box spans; only use with prepared MP4 carrier files",
    )
    mount.add_argument(
        "--include-mkv-void",
        action="store_true",
        help="include MKV/WebM Void spans; only use with prepared MKV carrier files",
    )
    mount.add_argument(
        "--include-mkv-pcm",
        action="store_true",
        help="include fake PCM translation/commentary track spans in prepared MKV files",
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
