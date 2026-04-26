"""Preparation and carrier discovery CLI for the media-backed disk prototype.

This is the new implementation entrypoint. It does not mount a filesystem yet;
`blobfs.py` remains a working WinFsp reference while this file builds the
media preparation, span discovery, and capacity-estimation layers.
"""

from __future__ import annotations

import argparse
import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable


MIB = 1024 * 1024
GIB = 1024 * MIB
FLAC_METADATA_HEADER_SIZE = 4
FLAC_MAX_METADATA_BLOCK_SIZE = 0xFFFFFF
DEFAULT_BLOCK_SIZE = 4096
COPY_BUFFER_SIZE = 1024 * 1024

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

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if getattr(args, "aggressive", False):
        args.mode = "aggressive"
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
