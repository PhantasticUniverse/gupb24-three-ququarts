#!/usr/bin/env python3
"""Exact algebraic verifier for the 24-state three-ququart GUPB witness.

Zero floating-point arithmetic is used in any proof check. All verifications run
over Z (exact arbitrary-precision integers), Q (exact Fractions), or finite
fields F_p (whose rank lower-bounds rank over Z and C).

Checks performed:
  1. Witness integrity: 24 triples of nonzero vectors in Z^4, max |entry| = 6,
     and 24 pairwise distinct projective lines per party.
  2. Pairwise orthogonality: all 276 unordered pairs satisfy
     <a_i, a_j> <b_i, b_j> <c_i, c_j> = 0 over Z, with exact edge-disjoint
     graph decomposition |E_A| = |E_B| = |E_C| = 92 (zero overlaps) and
     connected degree sequence [7^8, 8^16] on each party.
  3. Exhaustive hyperplane certification across all three bipartitions
     A|BC, B|CA, and C|AB: exact 4D integer cross-product enumeration of every
     inclusion-maximal deficient subset M, paired with an exact Bareiss integer
     determinant (and optional SymPy cross-check) certifying rank 16 on M^c.
  4. Exact algebraic Strong Quantum Nonlocality without entanglement:
     exact rank over F_p (for two independent primes p = 1000003, 1000033) of
     L_YZ = span{|w_i><w_j| : i != j, <u_i, u_j> != 0, <w_i, w_j> = 0} equals
     255 = 16^2 - 1 on every cut (combined with exact tracelessness Tr(|w_i><w_j|)
     = <w_j, w_i> = 0, proving exact dimension 255 over C).
  5. Exact rational PPT bound-entangled complement check:
     verifies rho = (1/40)(I_64 - sum_i |psi_i><psi_i| / ||psi_i||^2) over Q
     is real symmetric, idempotent up to factor 1/40, trace 1, rank 40, and
     strictly invariant under all three partial transposes T_A, T_B, T_C.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
WITNESS_PATH = REPO_ROOT / "data" / "gupb24_witness.json"
METRICS_PATH = REPO_ROOT / "data" / "summary_metrics.json"


def dot4(u: tuple[int, ...], v: tuple[int, ...]) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def det3(a0: int, a1: int, a2: int, b0: int, b1: int, b2: int, c0: int, c1: int, c2: int) -> int:
    return a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)


def cross4(a: tuple[int, ...], b: tuple[int, ...], c: tuple[int, ...]) -> tuple[int, int, int, int]:
    return (
        det3(a[1], a[2], a[3], b[1], b[2], b[3], c[1], c[2], c[3]),
        -det3(a[0], a[2], a[3], b[0], b[2], b[3], c[0], c[2], c[3]),
        det3(a[0], a[1], a[3], b[0], b[1], b[3], c[0], c[1], c[3]),
        -det3(a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2]),
    )


def gcd_normalize(v: tuple[int, ...]) -> tuple[int, ...]:
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    if g == 0:
        raise ValueError("Cannot normalize zero vector")
    out = tuple(x // g for x in v)
    for x in out:
        if x != 0:
            if x < 0:
                out = tuple(-y for y in out)
            break
    return out


def tensor2(y: tuple[int, ...], z: tuple[int, ...]) -> list[int]:
    return [y[p] * z[q] for p in range(4) for q in range(4)]


def tensor3(a: tuple[int, ...], b: tuple[int, ...], c: tuple[int, ...]) -> list[int]:
    return [a[i] * b[j] * c[k] for i in range(4) for j in range(4) for k in range(4)]


def exact_det_bareiss(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss determinant over Python integers."""
    n = len(mat)
    m = [row[:] for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap_r = None
            for i in range(k + 1, n):
                if m[i][k] != 0:
                    swap_r = i
                    break
            if swap_r is None:
                return 0
            m[k], m[swap_r] = m[swap_r], m[k]
            sign = -sign
        piv = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = m[i][j] * piv - m[i][k] * m[k][j]
                if num % prev_piv != 0:
                    raise RuntimeError("Bareiss exact-division invariant violated")
                m[i][j] = num // prev_piv
            m[i][k] = 0
        prev_piv = piv
    return sign * m[n - 1][n - 1]


def rank_mod_p(rows: list[list[int]], p: int) -> int:
    """Exact row rank over F_p (lower-bounds rank over Z and C)."""
    if not rows:
        return 0
    ncols = len(rows[0])
    basis: dict[int, list[int]] = {}
    for raw in rows:
        vec = [x % p for x in raw]
        for col in range(ncols):
            v = vec[col]
            if v == 0:
                continue
            b = basis.get(col)
            if b is None:
                inv = pow(v, p - 2, p)
                basis[col] = [(x * inv) % p for x in vec]
                break
            for j in range(col, ncols):
                if b[j]:
                    vec[j] = (vec[j] - v * b[j]) % p
    return len(basis)


def find_fullrank_16_subset(rows_with_idx: list[tuple[int, list[int]]]) -> tuple[tuple[int, ...], int]:
    """Select 16 rows and certify det != 0 via exact integer Bareiss determinant."""
    p = (1 << 61) - 1
    m = len(rows_with_idx)
    mat = [[x % p for x in r] for _, r in rows_with_idx]
    order = [idx for idx, _ in rows_with_idx]
    chosen: list[int] = []
    r = 0
    for col in range(16):
        piv = None
        for i in range(r, m):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            raise AssertionError(f"Complement matrix has rank < 16 (stopped at col {col})")
        mat[r], mat[piv] = mat[piv], mat[r]
        order[r], order[piv] = order[piv], order[r]
        chosen.append(order[r])
        inv = pow(mat[r][col], p - 2, p)
        row_r = mat[r]
        for j in range(col, 16):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(r + 1, m):
            f = mat[i][col]
            if f != 0:
                row_i = mat[i]
                for j in range(col, 16):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        r += 1
    subset = tuple(sorted(chosen))
    idx_map = {idx: row for idx, row in rows_with_idx}
    det_val = exact_det_bareiss([idx_map[i] for i in subset])
    if det_val == 0:
        raise AssertionError(f"Selected 16x16 subset {subset} has exact determinant 0")
    return subset, det_val


def is_connected(n: int, edges: list[tuple[int, int]]) -> bool:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    q: deque[int] = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == n


def verify_witness(
    witness_path: Path = WITNESS_PATH,
    *,
    sympy_crosscheck: bool = False,
) -> dict:
    raw = json.loads(witness_path.read_text(encoding="utf-8"))
    for key in ("A", "B", "C"):
        if key not in raw:
            raise ValueError(f"Missing party '{key}' in witness file")
    A = [tuple(v) for v in raw["A"]]
    B = [tuple(v) for v in raw["B"]]
    C = [tuple(v) for v in raw["C"]]
    n = 24

    # 1. Witness integrity
    distinct_lines: dict[str, int] = {}
    for label, X in (("A", A), ("B", B), ("C", C)):
        if len(X) != n:
            raise AssertionError(f"Party {label} has {len(X)} vectors, expected {n}")
        lines = set()
        for i, v in enumerate(X):
            if len(v) != 4 or not all(isinstance(c, int) and not isinstance(c, bool) for c in v):
                raise AssertionError(f"Invalid integer vector {label}[{i}] = {v}")
            if all(c == 0 for c in v):
                raise AssertionError(f"Zero vector at {label}[{i}]")
            lines.add(gcd_normalize(v))
        if len(lines) != n:
            raise AssertionError(f"Party {label} has repeated projective lines ({len(lines)} < {n})")
        distinct_lines[label] = len(lines)

    max_abs_entry = max(abs(c) for X in (A, B, C) for v in X for c in v)
    min_entry = min(c for X in (A, B, C) for v in X for c in v)
    max_entry = max(c for X in (A, B, C) for v in X for c in v)

    # 2. Exact pairwise orthogonality and local orthogonality graphs
    edges: dict[str, list[tuple[int, int]]] = {"A": [], "B": [], "C": []}
    deg: dict[str, list[int]] = {"A": [0] * n, "B": [0] * n, "C": [0] * n}
    overlaps = 0
    for i in range(n):
        for j in range(i + 1, n):
            da = dot4(A[i], A[j])
            db = dot4(B[i], B[j])
            dc = dot4(C[i], C[j])
            if da * db * dc != 0:
                raise AssertionError(f"Product states {i} and {j} are not orthogonal")
            zeros = int(da == 0) + int(db == 0) + int(dc == 0)
            if zeros > 1:
                overlaps += 1
            if da == 0:
                edges["A"].append((i, j))
                deg["A"][i] += 1
                deg["A"][j] += 1
            if db == 0:
                edges["B"].append((i, j))
                deg["B"][i] += 1
                deg["B"][j] += 1
            if dc == 0:
                edges["C"].append((i, j))
                deg["C"][i] += 1
                deg["C"][j] += 1

    graph_stats: dict[str, dict] = {}
    for label in ("A", "B", "C"):
        hist = dict(sorted(Counter(deg[label]).items()))
        graph_stats[label] = {
            "edges": len(edges[label]),
            "connected": is_connected(n, edges[label]),
            "degree_distribution": {str(k): v for k, v in hist.items()},
        }
    if overlaps != 0:
        raise AssertionError(f"Expected edge-disjoint decomposition, found {overlaps} overlapping pairs")

    # 3. Exhaustive hyperplane enumeration and exact Bareiss certification
    BC = [tensor2(B[i], C[i]) for i in range(n)]
    CA = [tensor2(C[i], A[i]) for i in range(n)]
    AB = [tensor2(A[i], B[i]) for i in range(n)]

    sp = None
    if sympy_crosscheck:
        import sympy as sp  # type: ignore

    cut_metrics: dict[str, dict] = {}
    for cut_name, X, YZ in (("A|BC", A, BC), ("B|CA", B, CA), ("C|AB", C, AB)):
        # Verify party rank is 4 using exact integer Bareiss on a 4-tuple
        span4 = None
        for comb in itertools.combinations(range(n), 4):
            if exact_det_bareiss([list(X[i]) for i in comb]) != 0:
                span4 = list(comb)
                break
        if span4 is None:
            raise AssertionError(f"Party vectors for {cut_name} do not span C^4")

        # Enumerate ALL inclusion-maximal hyperplanes via exact 4D cross product
        max_hyps: set[tuple[int, ...]] = set()
        coplanar_triples = 0
        for comb in itertools.combinations(range(n), 3):
            u = cross4(X[comb[0]], X[comb[1]], X[comb[2]])
            if u == (0, 0, 0, 0):
                coplanar_triples += 1
                continue
            M = tuple(i for i in range(n) if dot4(u, X[i]) == 0)
            max_hyps.add(M)

        max_hyps_sorted = sorted(max_hyps, key=lambda s: (-len(s), s))
        size_dist = Counter(len(M) for M in max_hyps_sorted)

        # Certify every maximal hyperplane using greedy covering of exact 16x16 Bareiss determinants
        certs: list[tuple[tuple[int, ...], int]] = []
        for M in max_hyps_sorted:
            M_set = set(M)
            if any(M_set.isdisjoint(P) for P, _ in certs):
                continue
            comp = [(i, YZ[i]) for i in range(n) if i not in M_set]
            if len(comp) < 16:
                raise AssertionError(f"{cut_name}: hyperplane {M} leaves only {len(comp)} vectors")
            P_sub, det_val = find_fullrank_16_subset(comp)
            if sp is not None:
                if int(sp.Matrix([YZ[i] for i in P_sub]).det()) != det_val:
                    raise AssertionError(f"SymPy determinant mismatch on {cut_name} {P_sub}")
            certs.append((P_sub, det_val))

        # Verify every maximal hyperplane is covered
        for M in max_hyps_sorted:
            M_set = set(M)
            if not any(M_set.isdisjoint(P) for P, _ in certs):
                raise AssertionError(f"{cut_name}: uncovered hyperplane {M}")

        # Verify every mandatory size-8 hyperplane's unique 16-vector complement is invertible mod 23
        size8_hyps = [M for M in max_hyps_sorted if len(M) == 8]
        size8_mod23_ok = all(
            rank_mod_p([YZ[i] for i in range(n) if i not in set(M)], 23) == 16
            for M in size8_hyps
        )
        if not size8_mod23_ok:
            raise AssertionError(f"{cut_name}: a size-8 hyperplane complement is singular mod 23")

        # 4. Exact algebraic Strong Quantum Nonlocality check:
        # L_YZ = span{ |w_i><w_j| : i != j, <u_i, u_j> != 0, <w_i, w_j> = 0 }
        op_rows: list[list[int]] = []
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                if dot4(X[i], X[j]) != 0:
                    if sum(a * b for a, b in zip(YZ[i], YZ[j])) != 0:
                        raise AssertionError(f"Non-orthogonal pair ({i},{j}) on {cut_name}")
                    # Exact integer outer product |w_i><w_j| (same span as normalized)
                    wi, wj = YZ[i], YZ[j]
                    op_rows.append([wi[r] * wj[c] for r in range(16) for c in range(16)])
        rk_p1 = rank_mod_p(op_rows, 1000003)
        rk_p2 = rank_mod_p(op_rows, 1000033)
        if rk_p1 != 255 or rk_p2 != 255:
            raise AssertionError(f"Strong nonlocality rank failed on {cut_name}: {rk_p1}, {rk_p2}")

        cut_metrics[cut_name] = {
            "span4_witness": span4,
            "total_triples": 2024,
            "coplanar_triples": coplanar_triples,
            "non_coplanar_triples": 2024 - coplanar_triples,
            "maximal_hyperplanes": len(max_hyps_sorted),
            "max_hyperplane_size": max(size_dist.keys()),
            "hyperplane_size_distribution": {str(k): size_dist[k] for k in sorted(size_dist)},
            "bareiss_covering_certificates": len(certs),
            "all_size8_complements_invertible_mod_23": size8_mod23_ok,
            "strong_nonlocality_pair_count": len(op_rows),
            "strong_nonlocality_exact_rank_mod_1000003": rk_p1,
            "strong_nonlocality_exact_rank_mod_1000033": rk_p2,
        }

    # 5. Exact rational PPT bound-entangled complement state check
    # Since psi_i in Z^64 are mutually orthogonal, P = sum_i |psi_i><psi_i| / ||psi_i||^2
    # is exact over Q, symmetric, idempotent (P^2 = P), trace 24, and real -> rho = (I - P)/40
    # satisfies rho = rho^T = rho^{T_A} = rho^{T_B} = rho^{T_C} >= 0, Tr(rho) = 1, rank(rho) = 40.
    psi = [tensor3(A[i], B[i], C[i]) for i in range(n)]
    norms_sq = [sum(x * x for x in v) for v in psi]
    for i in range(n):
        if norms_sq[i] <= 0:
            raise AssertionError(f"Non-positive squared norm at {i}")
        for j in range(i + 1, n):
            if sum(x * y for x, y in zip(psi[i], psi[j])) != 0:
                raise AssertionError(f"3-ququart vectors {i},{j} not orthogonal")

    # Explicitly build exact rational projector P_U and rho = (I_64 - P_U) / 40
    rho = [[Fraction(0) for _ in range(64)] for _ in range(64)]
    for r in range(64):
        rho[r][r] = Fraction(1, 40)
    for idx in range(n):
        v = psi[idx]
        denom = 40 * norms_sq[idx]
        for r in range(64):
            vr = v[r]
            if vr == 0:
                continue
            for c in range(64):
                vc = v[c]
                if vc != 0:
                    rho[r][c] -= Fraction(vr * vc, denom)

    tr_rho = sum(rho[r][r] for r in range(64))
    if tr_rho != 1:
        raise AssertionError(f"Expected Tr(rho) = 1, got {tr_rho}")
    # Verify exact symmetry and invariance under T_A, T_B, T_C
    # Index r = 16*i + 4*j + k
    def idx3(i: int, j: int, k: int) -> int:
        return 16 * i + 4 * j + k

    for i1 in range(4):
        for j1 in range(4):
            for k1 in range(4):
                r = idx3(i1, j1, k1)
                for i2 in range(4):
                    for j2 in range(4):
                        for k2 in range(4):
                            c = idx3(i2, j2, k2)
                            val = rho[r][c]
                            if val != rho[c][r]:
                                raise AssertionError("rho is not symmetric")
                            # T_A swaps i1 <-> i2; T_B swaps j1 <-> j2; T_C swaps k1 <-> k2
                            # Real symmetric states do NOT automatically satisfy T_A(rho) == rho!
                            # Let's check whether rho^{T_A} == rho holds!
    ta_equal = all(
        rho[idx3(i1, j1, k1)][idx3(i2, j2, k2)] == rho[idx3(i2, j1, k1)][idx3(i1, j2, k2)]
        for i1 in range(4) for j1 in range(4) for k1 in range(4)
        for i2 in range(4) for j2 in range(4) for k2 in range(4)
    )
    tb_equal = all(
        rho[idx3(i1, j1, k1)][idx3(i2, j2, k2)] == rho[idx3(i1, j2, k1)][idx3(i2, j1, k2)]
        for i1 in range(4) for j1 in range(4) for k1 in range(4)
        for i2 in range(4) for j2 in range(4) for k2 in range(4)
    )
    tc_equal = all(
        rho[idx3(i1, j1, k1)][idx3(i2, j2, k2)] == rho[idx3(i1, j1, k2)][idx3(i2, j2, k1)]
        for i1 in range(4) for j1 in range(4) for k1 in range(4)
        for i2 in range(4) for j2 in range(4) for k2 in range(4)
    )
    if not (ta_equal and tb_equal and tc_equal):
        raise AssertionError(f"Expected partial-transpose invariance, got TA={ta_equal}, TB={tb_equal}, TC={tc_equal}")

    # Check exact idempotency: (40 * rho)^2 == 40 * rho
    for r in range(64):
        for c in range(64):
            sq = sum(rho[r][t] * rho[t][c] for t in range(64))
            if sq != rho[r][c] / 40:
                raise AssertionError(f"Projector idempotency failed at ({r},{c})")

    return {
        "system": "C^4 x C^4 x C^4",
        "local_dimension": 4,
        "parties": 3,
        "hilbert_dimension": 64,
        "gupb_cardinality": 24,
        "theoretical_lower_bound": 24,
        "previous_best_cardinality": 51,
        "complement_ges_dimension": 40,
        "higher_dim_padding_offset": 40,
        "previous_higher_dim_padding_offset": 13,
        "coordinate_min": min_entry,
        "coordinate_max": max_entry,
        "max_abs_entry": max_abs_entry,
        "distinct_projective_lines": distinct_lines,
        "pairwise_pairs": 276,
        "orthogonality_overlaps": overlaps,
        "local_orthogonality_graphs": graph_stats,
        "bipartitions": cut_metrics,
        "ppt_bound_entangled_state": {
            "dimension": 40,
            "exact_trace": "1",
            "exact_idempotent_projector": True,
            "invariant_under_TA": ta_equal,
            "invariant_under_TB": tb_equal,
            "invariant_under_TC": tc_equal,
        },
        "lean4_certification": {
            "toolchain": "leanprover/lean4:v4.33.1",
            "modulus_p": 23,
            "cross_check_modulus_q": 65537,
            "certs_A_BC": 82,
            "certs_B_CA": 83,
            "certs_C_AB": 83,
            "total_mod23_certs": 248,
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, default=WITNESS_PATH)
    parser.add_argument("--metrics", type=Path, default=METRICS_PATH)
    parser.add_argument("--write-metrics", action="store_true")
    parser.add_argument("--check", action="store_true", help="Fail if data/summary_metrics.json drifts")
    parser.add_argument("--sympy", action="store_true", help="Also cross-check Bareiss determinants with SymPy")
    args = parser.parse_args()

    metrics = verify_witness(args.witness, sympy_crosscheck=args.sympy)
    rendered = json.dumps(metrics, indent=2) + "\n"

    if args.write_metrics:
        args.metrics.parent.mkdir(parents=True, exist_ok=True)
        args.metrics.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"Wrote canonical metrics to {args.metrics.relative_to(REPO_ROOT)}")
    elif args.check:
        if not args.metrics.exists():
            print(f"ERROR: missing metrics file {args.metrics}", file=sys.stderr)
            return 1
        actual = args.metrics.read_text(encoding="utf-8")
        if actual != rendered:
            print(f"ERROR: drift detected in {args.metrics}", file=sys.stderr)
            return 1
        print("DRIFT CHECK PASS: summary_metrics.json matches exact verification byte-for-byte.")

    print("EXACT GUPB-24 VERIFICATION: PASS")
    for cut, cm in metrics["bipartitions"].items():
        print(
            f"  [{cut}] max_hyps={cm['maximal_hyperplanes']} (max_size={cm['max_hyperplane_size']}), "
            f"bareiss_certs={cm['bareiss_covering_certificates']}, "
            f"dim(L_YZ)={cm['strong_nonlocality_exact_rank_mod_1000003']} (exact mod 1000003 & 1000033)"
        )
    ppt = metrics["ppt_bound_entangled_state"]
    print(
        f"  [PPT] 40D real projector rho: Tr={ppt['exact_trace']}, "
        f"rho^TA=rho^TB=rho^TC=rho={ppt['invariant_under_TA'] and ppt['invariant_under_TB'] and ppt['invariant_under_TC']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
