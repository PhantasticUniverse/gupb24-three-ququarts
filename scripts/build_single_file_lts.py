#!/usr/bin/env python3
"""Deterministically bundle the 19 modular Lean 4 files into a single-file proof.

Output: lts/three-ququart-genuinely-unextendible-product-basis.lean (< 500 KB),
matching the single-file physics proof format (`physics/proofs/<id>.lean`).
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
OUT_PATH = REPO_ROOT / "lts" / "three-ququart-genuinely-unextendible-product-basis.lean"

MODULE_ORDER = [
    "Gupb24/CertDefs.lean",
    "Gupb24/LinearAlgebra.lean",
    "Gupb24/WitnessData.lean",
    "Gupb24/SubsetsA.lean",
    "Gupb24/SubsetsB.lean",
    "Gupb24/SubsetsC.lean",
    "Gupb24/CertA1.lean",
    "Gupb24/CertA2.lean",
    "Gupb24/CertA3.lean",
    "Gupb24/CertB1.lean",
    "Gupb24/CertB2.lean",
    "Gupb24/CertB3.lean",
    "Gupb24/CertC1.lean",
    "Gupb24/CertC2.lean",
    "Gupb24/CertC3.lean",
    "Gupb24/TriplesA.lean",
    "Gupb24/TriplesB.lean",
    "Gupb24/TriplesC.lean",
    "Gupb24.lean",
]


def render_single_file() -> str:
    parts: list[str] = ["import Mathlib\n"]
    for rel in MODULE_ORDER:
        src = (LEAN_DIR / rel).read_text(encoding="utf-8")
        kept: list[str] = []
        for line in src.splitlines():
            stripped = line.strip()
            if stripped.startswith("import "):
                continue
            kept.append(line)
        body = "\n".join(kept).strip()
        parts.append(f"\n-- ===== BEGIN {rel} =====\n{body}\n-- ===== END {rel} =====\n")
    return "".join(parts)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify existing file matches generated output byte-for-byte")
    args = parser.parse_args()

    rendered = render_single_file()
    if args.check:
        if not OUT_PATH.exists():
            print(f"ERROR: missing {OUT_PATH}", file=sys.stderr)
            return 1
        if OUT_PATH.read_text(encoding="utf-8") != rendered:
            print(f"ERROR: drift in {OUT_PATH}", file=sys.stderr)
            return 1
        print(f"SINGLE-FILE DRIFT CHECK PASS ({len(rendered.encode('utf-8')):,} bytes).")
        return 0

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(rendered, encoding="utf-8", newline="\n")
    size = OUT_PATH.stat().st_size
    print(f"Wrote {OUT_PATH.relative_to(REPO_ROOT)} ({size:,} bytes).")
    if size > 500_000:
        print(f"ERROR: exceeds 500,000 byte limit ({size})", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
