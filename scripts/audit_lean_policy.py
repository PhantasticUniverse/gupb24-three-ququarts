#!/usr/bin/env python3
"""Lean 4 policy, statement-parity, and kernel-axiom auditor for gupb24-three-ququarts.

Checks:
  1. Zero forbidden tokens / metaprogramming escape hatches across all Lean files
     (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `extern`,
     `implemented_by`, `macro`, `elab`, `syntax`, `run_cmd`, `#eval`).
  2. Exact theorem-statement parity on `Gupb24.lean` (and single-file LTS export
     when present) against the canonical formal specification.
  3. Optional `--kernel` mode: runs isolated `lake env lean --stdin` to verify
     `#print axioms OMA.Physics.three_ququart_genuinely_unextendible_product_basis.main`
     uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
     plus `lake env leanchecker Gupb24`.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
LTS_FILE = REPO_ROOT / "lts" / "three-ququart-genuinely-unextendible-product-basis.lean"

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|partial|extern|implemented_by|macro|elab|syntax|run_cmd)\b|#eval\b"
)

CANONICAL_DECLS = [
    "namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis",
    "noncomputable def hermInner {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=\n  ∑ x : α, starRingEnd ℂ (u x) * v x",
    "def tensor2 (y z : Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ :=\n  fun (j, k) => y j * z k",
    "def tensor3 (a b c : Fin 4 → ℂ) : Fin 4 × Fin 4 × Fin 4 → ℂ :=\n  fun (i, j, k) => a i * b j * c k",
    (
        "def IsGenuinelyUnextendibleProductBasis24\n"
        "    (a b c : Fin 24 → Fin 4 → ℂ) : Prop :=\n"
        "  (∀ i : Fin 24, tensor3 (a i) (b i) (c i) ≠ 0) ∧\n"
        "  (∀ i j : Fin 24, i ≠ j →\n"
        "    hermInner (tensor3 (a i) (b i) (c i)) (tensor3 (a j) (b j) (c j)) = 0) ∧\n"
        "  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →\n"
        "    ∃ i : Fin 24, hermInner u (a i) * hermInner w (tensor2 (b i) (c i)) ≠ 0) ∧\n"
        "  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →\n"
        "    ∃ i : Fin 24, hermInner u (b i) * hermInner w (tensor2 (c i) (a i)) ≠ 0) ∧\n"
        "  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →\n"
        "    ∃ i : Fin 24, hermInner u (c i) * hermInner w (tensor2 (a i) (b i)) ≠ 0)"
    ),
    "theorem main :\n    ∃ a b c : Fin 24 → Fin 4 → ℂ, IsGenuinelyUnextendibleProductBasis24 a b c := by",
    "end OMA.Physics.three_ququart_genuinely_unextendible_product_basis",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def scan_files(files: list[Path]) -> list[str]:
    errs: list[str] = []
    for f in files:
        cleaned = strip_comments(f.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            m = FORBIDDEN_RE.search(line)
            if m:
                label = f.relative_to(REPO_ROOT) if f.is_relative_to(REPO_ROOT) else f.name
                errs.append(f"{label}:{lineno}: forbidden token '{m.group(0)}'")
    return errs


def check_statement_parity(path: Path) -> list[str]:
    txt = path.read_text(encoding="utf-8")
    errs: list[str] = []
    label = path.relative_to(REPO_ROOT) if path.is_relative_to(REPO_ROOT) else path.name
    for block in CANONICAL_DECLS:
        if block not in txt:
            errs.append(f"{label}: missing exact canonical block starting with {block.splitlines()[0]!r}")
    return errs


def run_kernel_audit() -> list[str]:
    errs: list[str] = []
    probe = (
        "import Gupb24\n"
        "#print axioms OMA.Physics.three_ququart_genuinely_unextendible_product_basis.main\n"
    )
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=LEAN_DIR,
        input=probe,
        text=True,
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        errs.append(f"lean --stdin axiom probe failed (rc={res.returncode}): {res.stderr.strip()}")
        return errs
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", res.stdout, re.S)
    if not m:
        errs.append(f"Could not parse axiom output: {res.stdout!r}")
        return errs
    found = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
    extra = found - ALLOWED_AXIOMS
    if extra:
        errs.append(f"Disallowed axioms found: {sorted(extra)}")
    print(f"KERNEL AXIOM AUDIT PASS: {sorted(found)}")

    lc = subprocess.run(
        ["lake", "env", "leanchecker", "Gupb24"],
        cwd=LEAN_DIR,
        text=True,
        capture_output=True,
        check=False,
    )
    if lc.returncode != 0:
        errs.append(f"leanchecker failed (rc={lc.returncode}): {lc.stderr.strip()} {lc.stdout.strip()}")
    else:
        print("LEANCHECKER AUDIT PASS: Gupb24 verified with exit code 0.")
    return errs


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", action="store_true", help="Run isolated lean --stdin axiom audit and leanchecker")
    args = parser.parse_args()

    lean_files = sorted(LEAN_DIR.glob("*.lean")) + sorted((LEAN_DIR / "Gupb24").glob("*.lean"))
    if LTS_FILE.exists():
        lean_files.append(LTS_FILE)

    errs = scan_files(lean_files)
    errs.extend(check_statement_parity(LEAN_DIR / "Gupb24.lean"))
    if LTS_FILE.exists():
        errs.extend(check_statement_parity(LTS_FILE))
        size = LTS_FILE.stat().st_size
        if size > 500_000:
            errs.append(f"LTS single-file proof exceeds 500,000 bytes ({size} bytes)")
        else:
            print(f"LTS SINGLE-FILE SIZE PASS: {size:,} bytes (<= 500,000 byte limit)")

    if args.kernel and not errs:
        errs.extend(run_kernel_audit())

    if errs:
        for e in errs:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1

    print(f"LEAN POLICY AUDIT PASS: {len(lean_files)} Lean files clean (0 forbidden tokens, exact statement parity).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
