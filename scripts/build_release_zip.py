#!/usr/bin/env python3
"""Deterministic closed-manifest release archiver and verifier for gupb24-three-ququarts.

Builds:
  1. `CHECKSUMS.sha256` covering the exact closed manifest of shipped files.
  2. `dist/gupb24-three-ququarts-v1.0.zip` with fixed timestamps and deterministic
     POSIX permissions (no blind directory walking; excludes `.git/`, `.lake/`,
     `__pycache__/`, `.venv/`, `.DS_Store`, `dist/`).

Verification (`--verify`) enforces:
  - Closed manifest allowlist & exact set parity
  - Zero control characters or path traversal in archive entries
  - Zero encrypted entries
  - Streaming byte and compression-ratio caps before full extraction
  - Manifest validation of `CHECKSUMS.sha256` target paths before hashing
  - Privacy/hygiene scan on all text files (no local home-directory paths)
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import sys
import zipfile

REPO_ROOT = Path(__file__).resolve().parent.parent
CHECKSUMS_PATH = REPO_ROOT / "CHECKSUMS.sha256"
DIST_ZIP = REPO_ROOT / "dist" / "gupb24-three-ququarts-v1.1.1.zip"
ARCHIVE_PREFIX = "gupb24-three-ququarts"

# Explicit closed canonical manifest (alphabetical order inside each group)
CANONICAL_FILES = [
    "LICENSE",
    "NOTICE.md",
    "README.md",
    "requirements.txt",
    "data/gupb24_witness.json",
    "data/summary_metrics.json",
    "lean/Gupb24.lean",
    "lean/Gupb24/CertA1.lean",
    "lean/Gupb24/CertA2.lean",
    "lean/Gupb24/CertA3.lean",
    "lean/Gupb24/CertB1.lean",
    "lean/Gupb24/CertB2.lean",
    "lean/Gupb24/CertB3.lean",
    "lean/Gupb24/CertC1.lean",
    "lean/Gupb24/CertC2.lean",
    "lean/Gupb24/CertC3.lean",
    "lean/Gupb24/CertDefs.lean",
    "lean/Gupb24/LinearAlgebra.lean",
    "lean/Gupb24/SubsetsA.lean",
    "lean/Gupb24/SubsetsB.lean",
    "lean/Gupb24/SubsetsC.lean",
    "lean/Gupb24/TriplesA.lean",
    "lean/Gupb24/TriplesB.lean",
    "lean/Gupb24/TriplesC.lean",
    "lean/Gupb24/WitnessData.lean",
    "lean/lake-manifest.json",
    "lean/lakefile.toml",
    "lean/lean-toolchain",
    "lts/three-ququart-genuinely-unextendible-product-basis.lean",
    "paper/fig1_orthogonality_anatomy.tex",
    "paper/generated_tables.tex",
    "paper/gupb24_three_ququarts.pdf",
    "paper/gupb24_three_ququarts.tex",
    "paper/render_fig1_tikz.py",
    "paper/render_macros.py",
    "scripts/audit_lean_policy.py",
    "scripts/build_release_zip.py",
    "scripts/build_single_file_lts.py",
    "scripts/generate_lean_certs.py",
    "scripts/mutation_audit.py",
    "scripts/verify_gupb24.py",
    "tests/test_gupb24.py",
]

EXECUTABLE_SUFFIXES = {".py"}
FIXED_ZIP_TIME = (2026, 12, 22, 0, 0, 0)
MAX_ARCHIVE_UNCOMPRESSED = 25 * 1024 * 1024  # 25 MB cap
MAX_COMPRESSION_RATIO = 100.0

TEXT_EXTENSIONS = {".md", ".txt", ".json", ".lean", ".toml", ".py", ".tex", ".sha256", ""}
LEAK_RE = re.compile(r"/Users/[A-Za-z0-9_.-]+|/home/[A-Za-z0-9_.-]+|C:\\\\Users\\\\")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def render_checksums() -> str:
    lines = []
    for rel in CANONICAL_FILES:
        p = REPO_ROOT / rel
        if not p.is_file():
            raise FileNotFoundError(f"Missing canonical file: {rel}")
        digest = sha256_bytes(p.read_bytes())
        lines.append(f"{digest}  {rel}")
    return "\n".join(lines) + "\n"


def check_text_hygiene(rel: str, raw: bytes) -> list[str]:
    errs: list[str] = []
    ext = Path(rel).suffix
    if ext not in TEXT_EXTENSIONS:
        return errs
    try:
        txt = raw.decode("utf-8")
    except UnicodeDecodeError:
        errs.append(f"{rel}: expected UTF-8 text")
        return errs
    # Skip self-regex definition line in build_release_zip.py
    for lineno, line in enumerate(txt.splitlines(), 1):
        if rel == "scripts/build_release_zip.py" and "LEAK_RE" in line:
            continue
        if LEAK_RE.search(line):
            errs.append(f"{rel}:{lineno}: local path leak detected")
    return errs


def build_archive() -> None:
    checksums_text = render_checksums()
    CHECKSUMS_PATH.write_text(checksums_text, encoding="utf-8", newline="\n")

    DIST_ZIP.parent.mkdir(parents=True, exist_ok=True)
    all_entries = CANONICAL_FILES + ["CHECKSUMS.sha256"]

    with zipfile.ZipFile(DIST_ZIP, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for rel in all_entries:
            src = REPO_ROOT / rel
            data = src.read_bytes()
            hygiene_errs = check_text_hygiene(rel, data)
            if hygiene_errs:
                raise RuntimeError("Hygiene check failed:\n" + "\n".join(hygiene_errs))
            zi = zipfile.ZipInfo(f"{ARCHIVE_PREFIX}/{rel}", date_time=FIXED_ZIP_TIME)
            mode = 0o755 if (rel.startswith("scripts/") and src.suffix in EXECUTABLE_SUFFIXES) else 0o644
            zi.external_attr = (0o100000 | mode) << 16
            zi.create_system = 3  # Unix
            zf.writestr(zi, data)

    print(f"Built {DIST_ZIP.relative_to(REPO_ROOT)} ({DIST_ZIP.stat().st_size:,} bytes, {len(all_entries)} files)")
    print(f"Archive SHA-256: {sha256_bytes(DIST_ZIP.read_bytes())}")


def verify_archive(zip_path: Path = DIST_ZIP) -> int:
    expected_set = {f"{ARCHIVE_PREFIX}/{rel}" for rel in CANONICAL_FILES + ["CHECKSUMS.sha256"]}
    total_bytes = 0
    extracted: dict[str, bytes] = {}

    with zipfile.ZipFile(zip_path, "r") as zf:
        infos = zf.infolist()
        names = [zi.filename for zi in infos]
        if len(names) != len(set(names)):
            print("ERROR: duplicate archive entries", file=sys.stderr)
            return 1
        for zi in infos:
            if zi.flag_bits & 0x1:
                print(f"ERROR: encrypted entry {zi.filename}", file=sys.stderr)
                return 1
            if any(ord(ch) < 32 or ord(ch) == 127 for ch in zi.filename):
                print(f"ERROR: control character in entry name {zi.filename!r}", file=sys.stderr)
                return 1
            if ".." in Path(zi.filename).parts or zi.filename.startswith("/"):
                print(f"ERROR: unsafe path {zi.filename}", file=sys.stderr)
                return 1
            if zi.filename not in expected_set:
                print(f"ERROR: unexpected archive entry {zi.filename}", file=sys.stderr)
                return 1
            if zi.compress_size > 0 and (zi.file_size / zi.compress_size) > MAX_COMPRESSION_RATIO:
                print(f"ERROR: excessive compression ratio on {zi.filename}", file=sys.stderr)
                return 1
            # Streaming read with strict cap
            chunks = []
            with zf.open(zi, "r") as fp:
                while True:
                    buf = fp.read(65536)
                    if not buf:
                        break
                    total_bytes += len(buf)
                    if total_bytes > MAX_ARCHIVE_UNCOMPRESSED:
                        print("ERROR: uncompressed size cap exceeded", file=sys.stderr)
                        return 1
                    chunks.append(buf)
            rel = zi.filename[len(ARCHIVE_PREFIX) + 1 :]
            raw = b"".join(chunks)
            hygiene_errs = check_text_hygiene(rel, raw)
            if hygiene_errs:
                for e in hygiene_errs:
                    print(f"ERROR: {e}", file=sys.stderr)
                return 1
            extracted[rel] = raw

    if set(f"{ARCHIVE_PREFIX}/{k}" for k in extracted) != expected_set:
        missing = sorted(expected_set - {f"{ARCHIVE_PREFIX}/{k}" for k in extracted})
        print(f"ERROR: missing archive entries: {missing}", file=sys.stderr)
        return 1

    # Validate CHECKSUMS.sha256 paths against closed manifest BEFORE hashing
    manifest_set = set(CANONICAL_FILES)
    seen_targets: set[str] = set()
    for lineno, line in enumerate(extracted["CHECKSUMS.sha256"].decode("utf-8").splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not m:
            print(f"ERROR: malformed checksum line {lineno}: {line!r}", file=sys.stderr)
            return 1
        expected_hash, target = m.group(1), m.group(2)
        if target not in manifest_set:
            print(f"ERROR: checksum target outside closed manifest: {target}", file=sys.stderr)
            return 1
        if target in seen_targets:
            print(f"ERROR: duplicate checksum target: {target}", file=sys.stderr)
            return 1
        seen_targets.add(target)
        actual_hash = sha256_bytes(extracted[target])
        if actual_hash != expected_hash:
            print(f"ERROR: checksum mismatch for {target}", file=sys.stderr)
            return 1

    if seen_targets != manifest_set:
        print(f"ERROR: CHECKSUMS.sha256 missing targets: {sorted(manifest_set - seen_targets)}", file=sys.stderr)
        return 1

    print(
        f"ARCHIVE VERIFY PASS: {len(extracted)} entries, {total_bytes:,} uncompressed bytes, "
        f"{len(seen_targets)}/{len(manifest_set)} SHA-256 checksums verified, zero leaks."
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="Verify existing release zip")
    args = parser.parse_args()
    if args.verify:
        return verify_archive()
    build_archive()
    return verify_archive()


if __name__ == "__main__":
    raise SystemExit(main())
