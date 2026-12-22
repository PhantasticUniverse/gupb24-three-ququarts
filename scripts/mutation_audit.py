#!/usr/bin/env python3
"""Fault-injection gate for the GUPB-24 exact verifier and Lean policy auditor.

Fast-fails if the unmutated baseline fails, then runs targeted adversarial
faults in isolated temporary copies of the witness and Lean statement/proof
files to verify every invariant catches real corruption.
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import audit_lean_policy  # noqa: E402
import verify_gupb24  # noqa: E402


def main() -> int:
    # 0. Baseline must pass before any mutation test is trusted.
    baseline = verify_gupb24.verify_witness(sympy_crosscheck=False)
    assert baseline["gupb_cardinality"] == 24
    assert audit_lean_policy.scan_files([REPO_ROOT / "lean" / "Gupb24.lean"]) == []
    assert audit_lean_policy.check_statement_parity(REPO_ROOT / "lean" / "Gupb24.lean") == []

    base_witness = json.loads((REPO_ROOT / "data" / "gupb24_witness.json").read_text(encoding="utf-8"))
    base_lean = (REPO_ROOT / "lean" / "Gupb24.lean").read_text(encoding="utf-8")

    mutants: list[tuple[str, str]] = []

    with tempfile.TemporaryDirectory() as tmp:
        tdir = Path(tmp)

        # Mutant 1: Zero out a vector in party A
        w1 = copy.deepcopy(base_witness)
        w1["A"][0] = [0, 0, 0, 0]
        p1 = tdir / "m1.json"
        p1.write_text(json.dumps(w1), encoding="utf-8")
        try:
            verify_gupb24.verify_witness(p1)
            raise RuntimeError("Mutant 1 (zero vector) survived!")
        except AssertionError:
            mutants.append(("zero_vector_A0", "KILLED"))

        # Mutant 2: Break pairwise orthogonality (perturb one integer coordinate)
        w2 = copy.deepcopy(base_witness)
        w2["A"][0][1] = 1
        p2 = tdir / "m2.json"
        p2.write_text(json.dumps(w2), encoding="utf-8")
        try:
            verify_gupb24.verify_witness(p2)
            raise RuntimeError("Mutant 2 (broken orthogonality) survived!")
        except AssertionError:
            mutants.append(("broken_orthogonality_A0", "KILLED"))

        # Mutant 3: Duplicate a projective line in party B (scale B[1] = 2 * B[0])
        w3 = copy.deepcopy(base_witness)
        w3["B"][1] = [2 * x for x in w3["B"][0]]
        p3 = tdir / "m3.json"
        p3.write_text(json.dumps(w3), encoding="utf-8")
        try:
            verify_gupb24.verify_witness(p3)
            raise RuntimeError("Mutant 3 (duplicate line) survived!")
        except AssertionError:
            mutants.append(("duplicate_line_B", "KILLED"))

        # Mutant 4: Drop a vector (cardinality 23 instead of 24)
        w4 = copy.deepcopy(base_witness)
        w4["C"].pop()
        p4 = tdir / "m4.json"
        p4.write_text(json.dumps(w4), encoding="utf-8")
        try:
            verify_gupb24.verify_witness(p4)
            raise RuntimeError("Mutant 4 (cardinality 23) survived!")
        except AssertionError:
            mutants.append(("cardinality_23", "KILLED"))

        # Mutant 5: Inject `native_decide` into a Lean file
        l5 = tdir / "m5.lean"
        l5.write_text(base_lean.replace("by decide", "by native_decide", 1), encoding="utf-8")
        if not audit_lean_policy.scan_files([l5]):
            raise RuntimeError("Mutant 5 (native_decide injection) survived!")
        mutants.append(("lean_native_decide_injection", "KILLED"))

        # Mutant 6: Inject `sorry` into a Lean file
        l6 = tdir / "m6.lean"
        l6.write_text(base_lean + "\ntheorem sneaky : True := by sorry\n", encoding="utf-8")
        if not audit_lean_policy.scan_files([l6]):
            raise RuntimeError("Mutant 6 (sorry injection) survived!")
        mutants.append(("lean_sorry_injection", "KILLED"))

        # Mutant 7: Mutate theorem statement quantifier (`Fin 24` -> `Fin 25`)
        l7 = tdir / "m7.lean"
        l7.write_text(base_lean.replace("Fin 24 → Fin 4 → ℂ", "Fin 25 → Fin 4 → ℂ", 1), encoding="utf-8")
        if not audit_lean_policy.check_statement_parity(l7):
            raise RuntimeError("Mutant 7 (statement drift) survived!")
        mutants.append(("lean_statement_drift", "KILLED"))

    print(f"MUTATION AUDIT PASS: {len(mutants)}/{len(mutants)} faults killed:")
    for name, status in mutants:
        print(f"  - {name}: {status}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
