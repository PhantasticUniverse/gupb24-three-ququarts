"""Exact algebraic, structural, and policy test suite for the 24-state three-ququart GUPB."""
from __future__ import annotations

import json
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import audit_lean_policy  # noqa: E402
import build_single_file_lts  # noqa: E402
import generate_lean_certs  # noqa: E402
import verify_gupb24  # noqa: E402


def test_witness_schema_and_bounds() -> None:
    data = json.loads((REPO_ROOT / "data" / "gupb24_witness.json").read_text(encoding="utf-8"))
    for party in ("A", "B", "C"):
        vecs = data[party]
        assert len(vecs) == 24
        for v in vecs:
            assert len(v) == 4
            assert all(isinstance(c, int) and not isinstance(c, bool) for c in v)
            assert any(c != 0 for c in v)
            assert max(abs(c) for c in v) <= 6


def test_exact_gupb24_and_metrics_parity() -> None:
    metrics = verify_gupb24.verify_witness(sympy_crosscheck=False)
    expected = json.loads((REPO_ROOT / "data" / "summary_metrics.json").read_text(encoding="utf-8"))
    assert metrics == expected
    assert metrics["gupb_cardinality"] == 24
    assert metrics["theoretical_lower_bound"] == 24
    assert metrics["complement_ges_dimension"] == 40
    assert metrics["max_abs_local_entry"] == 6
    assert metrics["max_abs_tensor_entry"] == 144
    assert metrics["orthogonality_overlaps"] == 0
    assert metrics["comparison_orientation_candidate_ortho_counts"] == {"count": 16, "all_equal_to": 22}
    for party in ("A", "B", "C"):
        g = metrics["local_orthogonality_graphs"][party]
        assert g["edges"] == 92
        assert g["connected"] is True
        assert g["degree_distribution"] == {"7": 8, "8": 16}


def test_bipartition_hyperplanes_and_strong_nonlocality() -> None:
    metrics = json.loads((REPO_ROOT / "data" / "summary_metrics.json").read_text(encoding="utf-8"))
    expected = {
        "A|BC": (770, [0, 1, 3, 4], "21386556205177280", 1),
        "B|CA": (824, [1, 2, 3, 5], "-3107428734464559", 54),
        "C|AB": (806, [0, 2, 4, 5], "-131142454599673904", 23),
    }
    for cut, (n_hyps, residues, det_str, det_mod101) in expected.items():
        cm = metrics["bipartitions"][cut]
        assert cm["maximal_hyperplanes"] == n_hyps
        assert cm["max_hyperplane_size"] == 8
        assert cm["all_size8_complements_invertible_mod_23"] is True
        assert cm["degree8_residues_mod_6"] == residues
        assert cm["degree8_basis_det"] == det_str
        assert cm["degree8_basis_det_mod_101"] == det_mod101
        assert cm["degree8_overlap_graph_connected"] is True
        assert cm["strong_nonlocality_pair_count"] == 368
        assert cm["strong_nonlocality_exact_rank_mod_1000003"] == 255
        assert cm["strong_nonlocality_exact_rank_mod_1000033"] == 255


def test_real_ppt_bound_entangled_projector() -> None:
    metrics = json.loads((REPO_ROOT / "data" / "summary_metrics.json").read_text(encoding="utf-8"))
    ppt = metrics["ppt_bound_entangled_state"]
    assert ppt["rank"] == 40
    assert ppt["ambient_dimension"] == 64
    assert ppt["exact_trace"] == "1"
    assert ppt["exact_idempotent_projector"] is True
    assert ppt["invariant_under_TA"] is True
    assert ppt["invariant_under_TB"] is True
    assert ppt["invariant_under_TC"] is True


def test_higher_dimensional_tripartite_bounds() -> None:
    # Recursive tensor-product + shell construction F(d) = 24 F(floor(d/4)) + d^3 - (4 floor(d/4))^3
    expected_recursive = {4: 24, 8: 192, 16: 576, 33: 7777, 64: 13824}
    for d, val in expected_recursive.items():
        assert verify_gupb24.recursive_gupb_bound(d) == val
    # Block-tiled unequal dimensions: dA*dB*dC - 40 * prod(floor(dX/4))
    for dA, dB, dC in ((4, 4, 4), (4, 4, 5), (4, 8, 12), (8, 8, 8)):
        tiled = dA * dB * dC - 40 * (dA // 4) * (dB // 4) * (dC // 4)
        assert tiled <= dA * dB * dC - 40
    metrics = json.loads((REPO_ROOT / "data" / "summary_metrics.json").read_text(encoding="utf-8"))
    assert {row["d"]: row["recursive_F_d"] for row in metrics["higher_dimensional_bounds"]} == expected_recursive


def test_lean_generator_and_single_file_byte_parity() -> None:
    rendered = generate_lean_certs.generate_modules()
    for name, expected in rendered.items():
        path = REPO_ROOT / "lean" / "Gupb24" / name
        assert path.exists(), f"Missing generated Lean file {name}"
        assert path.read_text(encoding="utf-8") == expected, f"Drift in {name}"
    lts_path = REPO_ROOT / "lts" / "three-ququart-genuinely-unextendible-product-basis.lean"
    assert lts_path.exists()
    assert lts_path.read_text(encoding="utf-8") == build_single_file_lts.render_single_file()
    assert lts_path.stat().st_size <= 500_000


def test_lean_policy_zero_forbidden_tokens_and_statement_parity() -> None:
    lean_files = sorted((REPO_ROOT / "lean").glob("*.lean")) + sorted((REPO_ROOT / "lean" / "Gupb24").glob("*.lean"))
    lts_file = REPO_ROOT / "lts" / "three-ququart-genuinely-unextendible-product-basis.lean"
    lean_files.append(lts_file)
    assert audit_lean_policy.scan_files(lean_files) == []
    assert audit_lean_policy.check_statement_parity(REPO_ROOT / "lean" / "Gupb24.lean") == []
    assert audit_lean_policy.check_statement_parity(lts_file) == []
