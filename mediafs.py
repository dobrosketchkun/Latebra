"""Preparation and carrier discovery CLI for the media-backed disk prototype.

This is the new implementation entrypoint. It does not mount a filesystem yet;
`blobfs.py` remains a working WinFsp reference while this file builds the
media preparation, span discovery, and capacity-estimation layers.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable


MIB = 1024 * 1024
GIB = 1024 * MIB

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


def estimate_flac_padding_copy(media: MediaFile) -> CarrierStrategy:
    technical = clamp(media.size // 2, 64 * MIB, 2 * GIB)
    recommended = clamp(media.size // 4, 32 * MIB, 512 * MIB)
    return CarrierStrategy(
        source_path=media.path,
        carrier_path=media.path.with_name(f"{media.path.stem}.prepared.flac"),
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
        carrier_path=media.path.with_name(f"{media.path.stem}.carrier.mkv"),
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
        carrier_path=media.path.with_name(f"{media.path.stem}.audio-master.flac"),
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
        carrier_path=media.path.with_name(f"{media.path.stem}.proxy-480p.carrier.mkv"),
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
        carrier_path=media.path.with_name(f"{media.path.stem}.carrier{media.path.suffix}"),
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

    return strategies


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

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if getattr(args, "aggressive", False):
        args.mode = "aggressive"
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
