#!/usr/bin/env python3
"""Deterministic Lean 4 witness and mod-23 certificate generator.

Reads `data/gupb24_witness.json`, builds compressed mod-23 right-inverse
certificates covering all maximal hyperplanes across A|BC, B|CA, and C|AB,
and either writes or drift-checks (`--check`) the generated modules under
`lean/Gupb24/`.
"""
from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
import sys
import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
WITNESS_PATH = REPO_ROOT / "data" / "gupb24_witness.json"
GUPB_DIR = REPO_ROOT / "lean" / "Gupb24"

P = 23
Q = 65537


def dot4(u: tuple[int, ...], v: tuple[int, ...]) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def det3(a0: int, a1: int, a2: int, b0: int, b1: int, b2: int, c0: int, c1: int, c2: int) -> int:
    return a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)


def cross4(u: tuple[int, ...], v: tuple[int, ...], w: tuple[int, ...]) -> tuple[int, int, int, int]:
    return (
        det3(u[1], u[2], u[3], v[1], v[2], v[3], w[1], w[2], w[3]),
        -det3(u[0], u[2], u[3], v[0], v[2], v[3], w[0], w[2], w[3]),
        det3(u[0], u[1], u[3], v[0], v[1], v[3], w[0], w[1], w[3]),
        -det3(u[0], u[1], u[2], v[0], v[1], v[2], w[0], w[1], w[2]),
    )


def det4(r0: tuple[int, ...], r1: tuple[int, ...], r2: tuple[int, ...], r3: tuple[int, ...]) -> int:
    return dot4(cross4(r1, r2, r3), r0)


def tensor2(y: tuple[int, ...], z: tuple[int, ...]) -> list[int]:
    return [y[j] * z[k] for j in range(4) for k in range(4)]


def inv_mod_p(mat: list[list[int]], p: int) -> list[list[int]] | None:
    n = len(mat)
    aug = [[x % p for x in mat[i]] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if aug[i][c] != 0:
                piv = i
                break
        if piv == -1:
            return None
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = pow(aug[c][c], p - 2, p)
        rowc = aug[c]
        for j in range(c, 2 * n):
            rowc[j] = (rowc[j] * inv) % p
        for i in range(n):
            if i != c and aug[i][c] != 0:
                f = aug[i][c]
                rowi = aug[i]
                for j in range(c, 2 * n):
                    rowi[j] = (rowi[j] - f * rowc[j]) % p
    inv_mat = [row[n:] for row in aug]
    for r in range(n):
        for c in range(n):
            s = sum((mat[r][t] % p) * inv_mat[t][c] for t in range(n)) % p
            if s != (1 if r == c else 0):
                raise RuntimeError("Inverse check failed")
    return inv_mat


def find_span4(X: list[tuple[int, ...]]) -> tuple[int, int, int, int]:
    for comb in itertools.combinations(range(24), 4):
        if det4(X[comb[0]], X[comb[1]], X[comb[2]], X[comb[3]]) != 0:
            return comb
    raise RuntimeError("No 4 linearly independent vectors found")


def build_cut_certs(
    X: list[tuple[int, ...]],
    YZ: list[list[int]],
    seed: int,
) -> tuple[list[tuple[tuple[int, ...], list[list[int]]]], list[int]]:
    rng = np.random.default_rng(seed)
    max_hyps: set[frozenset[int]] = set()
    for comb in itertools.combinations(range(24), 3):
        u = cross4(X[comb[0]], X[comb[1]], X[comb[2]])
        if u != (0, 0, 0, 0):
            max_hyps.add(frozenset(i for i in range(24) if dot4(u, X[i]) == 0))

    uncov = list(max_hyps)
    certs_p: list[tuple[int, ...]] = []
    for M in sorted([m for m in uncov if len(m) == 8], key=lambda s: sorted(s)):
        P_sub = tuple(sorted(set(range(24)) - M))
        if inv_mod_p([YZ[i] for i in P_sub], P) is None:
            raise RuntimeError(f"Mandatory size-8 complement {P_sub} is singular mod {P}")
        certs_p.append(P_sub)
    uncov = [M for M in uncov if not any(M.isdisjoint(P_sub) for P_sub in certs_p)]

    while uncov:
        uncov.sort(key=lambda s: (-len(s), sorted(s)))
        seed_M = uncov[0]
        best_P, best_hit = None, -1
        rem_verts = sorted(set(range(24)) - seed_M)
        need = 8 - len(seed_M)
        cand_excl = []

        cur = set(seed_M)
        while len(cur) < 8:
            best_v = max(
                set(range(24)) - cur,
                key=lambda v: sum(1 for M in uncov if M <= cur | {v}) * 100
                + sum(1 for M in uncov if v in M),
            )
            cur.add(best_v)
        cand_excl.append(frozenset(cur))

        for M2 in uncov[1:250]:
            u2 = seed_M | M2
            if len(u2) <= 8:
                u2 = set(u2)
                for M3 in uncov[1:250]:
                    if len(u2 | M3) <= 8:
                        u2 |= M3
                        if len(u2) == 8:
                            break
                while len(u2) < 8:
                    best_v = max(
                        set(range(24)) - u2,
                        key=lambda v: sum(1 for M in uncov if M <= u2 | {v}) * 100
                        + sum(1 for M in uncov if v in M),
                    )
                    u2.add(best_v)
                cand_excl.append(frozenset(u2))
                if len(cand_excl) >= 60:
                    break

        for _ in range(60):
            add = set(rng.choice(rem_verts, size=need, replace=False).tolist())
            cand_excl.append(frozenset(seed_M | add))

        for excl in sorted(set(cand_excl), key=lambda s: sorted(s)):
            P_sub = tuple(sorted(set(range(24)) - excl))
            hits = sum(1 for M in uncov if M <= excl)
            if hits > best_hit and inv_mod_p([YZ[i] for i in P_sub], P) is not None:
                best_hit, best_P = hits, P_sub
        if best_P is None:
            raise RuntimeError(f"Failed to cover hyperplane {seed_M}")
        certs_p.append(best_P)
        uncov = [M for M in uncov if not M.isdisjoint(best_P)]

    pruned = list(certs_p)
    for c in list(pruned):
        test = [x for x in pruned if x != c]
        if all(any(M.isdisjoint(P_sub) for P_sub in test) for M in max_hyps):
            pruned = test

    certs_with_inv: list[tuple[tuple[int, ...], list[list[int]]]] = []
    for P_sub in pruned:
        inv = inv_mod_p([YZ[i] for i in P_sub], P)
        if inv is None:
            raise RuntimeError("Pruned certificate unexpectedly singular")
        certs_with_inv.append((P_sub, inv))

    triple_ks: list[int] = []
    for i1 in range(24):
        for i2 in range(i1 + 1, 24):
            for i3 in range(i2 + 1, 24):
                n = cross4(X[i1], X[i2], X[i3])
                if n == (0, 0, 0, 0):
                    triple_ks.append(255)
                else:
                    k_found = None
                    for idx, (P_sub, _) in enumerate(certs_with_inv):
                        if all(dot4(n, X[x]) % Q != 0 for x in P_sub):
                            k_found = idx
                            break
                    if k_found is None:
                        raise RuntimeError(f"No mod-{Q} covering certificate for triple {(i1, i2, i3)}")
                    triple_ks.append(k_found)
    return certs_with_inv, triple_ks


def build_bst(items: list[tuple[int, ...]], lo: int, hi: int, indent: str = "  ") -> str:
    if hi - lo == 1:
        return f"{indent}{list(items[lo])}"
    mid = (lo + hi) // 2
    left = build_bst(items, lo, mid, indent + "  ")
    right = build_bst(items, mid, hi, indent + "  ")
    return f"{indent}if k < {mid} then\n{left}\n{indent}else\n{right}"


def generate_modules(witness_path: Path = WITNESS_PATH) -> dict[str, str]:
    data = json.loads(witness_path.read_text(encoding="utf-8"))
    A = [tuple(int(x) for x in v) for v in data["A"]]
    B = [tuple(int(x) for x in v) for v in data["B"]]
    C = [tuple(int(x) for x in v) for v in data["C"]]
    if not (len(A) == len(B) == len(C) == 24):
        raise ValueError("Witness must contain 24 vectors per party")

    BC = [tensor2(B[i], C[i]) for i in range(24)]
    CA = [tensor2(C[i], A[i]) for i in range(24)]
    AB = [tensor2(A[i], B[i]) for i in range(24)]

    for i in range(24):
        if dot4(A[i], A[i]) <= 0 or dot4(B[i], B[i]) <= 0 or dot4(C[i], C[i]) <= 0:
            raise ValueError(f"Zero vector at index {i}")
        for j in range(i + 1, 24):
            if dot4(A[i], A[j]) * dot4(B[i], B[j]) * dot4(C[i], C[j]) != 0:
                raise ValueError(f"Non-orthogonal pair ({i}, {j})")

    spanA = find_span4(A)
    spanB = find_span4(B)
    spanC = find_span4(C)

    files: dict[str, str] = {}

    w_lines = [
        "import Gupb24.CertDefs",
        "",
        "/-!",
        "Exact 24-vector real integer witness (`max |entry| = 6`) for the three-ququart GUPB,",
        "along with pre-reduced mod-65537 vectors and mod-23 tensor rows verified equal by `rfl`.",
        "-/",
        "",
        "namespace Gupb24",
        "",
    ]
    for name, vecs in (("vecAZ", A), ("vecBZ", B), ("vecCZ", C)):
        w_lines.append(f"def {name} : Nat → Vec4Z")
        for i, v in enumerate(vecs):
            w_lines.append(f"  | {i} => ⟨{v[0]}, {v[1]}, {v[2]}, {v[3]}⟩")
        w_lines.append("  | _ => ⟨0, 0, 0, 0⟩")
        w_lines.append("")
    for name, vecs in (("vecAQ", A), ("vecBQ", B), ("vecCQ", C)):
        w_lines.append(f"def {name} : Nat → Vec4N")
        for i, v in enumerate(vecs):
            w_lines.append(f"  | {i} => ⟨{v[0] % Q}, {v[1] % Q}, {v[2] % Q}, {v[3] % Q}⟩")
        w_lines.append("  | _ => ⟨0, 0, 0, 0⟩")
        w_lines.append("")
    for name, mats in (("rowBC", BC), ("rowCA", CA), ("rowAB", AB)):
        w_lines.append(f"def {name} : Nat → Vec16")
        for i, row in enumerate(mats):
            vals = ", ".join(str(x % P) for x in row)
            w_lines.append(f"  | {i} => ⟨{vals}⟩")
        w_lines.append("  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩")
        w_lines.append("")
    w_lines.extend([
        "theorem vecAQ_eq : ∀ i : Fin 24, vecAQ i.val = vec4ZToQ (vecAZ i.val) := by decide",
        "theorem vecBQ_eq : ∀ i : Fin 24, vecBQ i.val = vec4ZToQ (vecBZ i.val) := by decide",
        "theorem vecCQ_eq : ∀ i : Fin 24, vecCQ i.val = vec4ZToQ (vecCZ i.val) := by decide",
        "",
        "theorem rowBC_eq : ∀ i : Fin 24, rowBC i.val = tensor2Vec16ModP (vecBZ i.val) (vecCZ i.val) := by decide",
        "theorem rowCA_eq : ∀ i : Fin 24, rowCA i.val = tensor2Vec16ModP (vecCZ i.val) (vecAZ i.val) := by decide",
        "theorem rowAB_eq : ∀ i : Fin 24, rowAB i.val = tensor2Vec16ModP (vecAZ i.val) (vecBZ i.val) := by decide",
        "",
        "theorem witness_nonzero_A : ∀ i : Fin 24, dot4Z (vecAZ i.val) (vecAZ i.val) ≠ 0 := by decide",
        "theorem witness_nonzero_B : ∀ i : Fin 24, dot4Z (vecBZ i.val) (vecBZ i.val) ≠ 0 := by decide",
        "theorem witness_nonzero_C : ∀ i : Fin 24, dot4Z (vecCZ i.val) (vecCZ i.val) ≠ 0 := by decide",
        "",
        "theorem witness_ortho :",
        "    ∀ i j : Fin 24, i ≠ j →",
        "      dot4Z (vecAZ i.val) (vecAZ j.val) *",
        "      dot4Z (vecBZ i.val) (vecBZ j.val) *",
        "      dot4Z (vecCZ i.val) (vecCZ j.val) = 0 := by decide",
        "",
        f"theorem span_det_A : det4Z (vecAZ {spanA[0]}) (vecAZ {spanA[1]}) (vecAZ {spanA[2]}) (vecAZ {spanA[3]}) ≠ 0 := by decide",
        f"theorem span_det_B : det4Z (vecBZ {spanB[0]}) (vecBZ {spanB[1]}) (vecBZ {spanB[2]}) (vecBZ {spanB[3]}) ≠ 0 := by decide",
        f"theorem span_det_C : det4Z (vecCZ {spanC[0]}) (vecCZ {spanC[1]}) (vecCZ {spanC[2]}) (vecCZ {spanC[3]}) ≠ 0 := by decide",
        "",
        "end Gupb24",
        "",
    ])
    files["WitnessData.lean"] = "\n".join(w_lines)

    cut_specs = [
        ("A", "A|BC", A, BC, "vecAZ", "vecAQ", "rowBC", 2026),
        ("B", "B|CA", B, CA, "vecBZ", "vecBQ", "rowCA", 2027),
        ("C", "C|AB", C, AB, "vecCZ", "vecCQ", "rowAB", 2028),
    ]
    for tag, _label, X, YZ, vecZ_name, vecQ_name, row_name, seed in cut_specs:
        certs, triple_ks = build_cut_certs(X, YZ, seed)
        K = len(certs)
        sub_lines = [
            "namespace Gupb24",
            "",
            f"abbrev numCerts{tag} : Nat := {K}",
            "",
            f"def subsets{tag} (k : Nat) : List Nat :=",
            build_bst([c[0] for c in certs], 0, K),
            "",
            "end Gupb24",
            "",
        ]
        files[f"Subsets{tag}.lean"] = "\n".join(sub_lines)

        n1 = K // 3
        n2 = (2 * K) // 3
        for part, chunk in ((1, certs[:n1]), (2, certs[n1:n2]), (3, certs[n2:])):
            c_lines = [
                "import Gupb24.WitnessData",
                "",
                "namespace Gupb24",
                "",
                f"def certs{tag}{part} : List (List Nat × List Vec16) := [",
            ]
            for idx, (P_sub, inv) in enumerate(chunk):
                cols = ["⟨" + ",".join(str(inv[r][c]) for r in range(16)) + "⟩" for c in range(16)]
                sep = "," if idx + 1 < len(chunk) else ""
                c_lines.append(f"  ({list(P_sub)}, [" + ", ".join(cols) + f"]){sep}")
            c_lines.extend([
                "]",
                "",
                f"theorem certs{tag}{part}_ok : checkCertList {row_name} certs{tag}{part} = true := rfl",
                "",
                "end Gupb24",
                "",
            ])
            files[f"Cert{tag}{part}.lean"] = "\n".join(c_lines)

        t_lines = [
            "import Gupb24.WitnessData",
            f"import Gupb24.Subsets{tag}",
            "",
            "namespace Gupb24",
            "",
            f"def tripleKs{tag} : List Nat := {triple_ks}",
            "",
            f"theorem triples{tag}_ok :",
            f"    (checkLoop1 {vecZ_name} {vecQ_name} subsets{tag} numCerts{tag} 0 22 tripleKs{tag}).1 = true := rfl",
            "",
            "end Gupb24",
            "",
        ]
        files[f"Triples{tag}.lean"] = "\n".join(t_lines)

    return files


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify generated Lean modules match disk byte-for-byte")
    args = parser.parse_args()

    rendered = generate_modules(WITNESS_PATH)
    if args.check:
        mismatches = []
        for name, expected in sorted(rendered.items()):
            path = GUPB_DIR / name
            if not path.exists() or path.read_text(encoding="utf-8") != expected:
                mismatches.append(name)
        if mismatches:
            print(f"ERROR: drift in generated Lean modules: {mismatches}", file=sys.stderr)
            return 1
        print(f"LEAN GENERATOR DRIFT CHECK PASS: all {len(rendered)} generated modules match byte-for-byte.")
        return 0

    GUPB_DIR.mkdir(parents=True, exist_ok=True)
    for name, content in sorted(rendered.items()):
        (GUPB_DIR / name).write_text(content, encoding="utf-8", newline="\n")
    print(f"Generated {len(rendered)} deterministic Lean 4 modules in {GUPB_DIR.relative_to(REPO_ROOT)}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
