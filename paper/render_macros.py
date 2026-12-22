#!/usr/bin/env python3
"""Render canonical LaTeX tables and macros from data/gupb24_witness.json and data/summary_metrics.json.

Ensures zero hand-typed literals in manuscript tables: every vector coordinate
and verification metric is derived deterministically from the single-source JSON
files, with a `--check` drift-detection mode.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
WITNESS_PATH = REPO_ROOT / "data" / "gupb24_witness.json"
METRICS_PATH = REPO_ROOT / "data" / "summary_metrics.json"
OUT_PATH = REPO_ROOT / "paper" / "generated_tables.tex"


def fmt_vec(v: list[int]) -> str:
    items = []
    for x in v:
        if x < 0:
            items.append(f"\\textminus {abs(x)}")
        else:
            items.append(str(x))
    return "(" + ", ".join(items) + ")"


def fmt_signed_int(val_str: str) -> str:
    n = int(val_str)
    if n < 0:
        return f"\\textminus {abs(n):,}"
    return f"{n:,}"


def render_tex() -> str:
    witness = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    metrics = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
    A, B, C = witness["A"], witness["B"], witness["C"]
    bp = metrics["bipartitions"]
    lg = metrics["local_orthogonality_graphs"]
    lc = metrics["lean4_source_metadata"]
    hd = metrics["higher_dimensional_bounds"]

    lines: list[str] = [
        "% Auto-generated from data/gupb24_witness.json and data/summary_metrics.json.",
        "% Do not edit by hand; run `python3 paper/render_macros.py`.",
        "",
        f"\\newcommand{{\\GupbCard}}{{{metrics['gupb_cardinality']}}}",
        f"\\newcommand{{\\GupbLower}}{{{metrics['theoretical_lower_bound']}}}",
        f"\\newcommand{{\\GupbPrev}}{{{metrics['previous_best_cardinality']}}}",
        f"\\newcommand{{\\GesDim}}{{{metrics['complement_ges_dimension']}}}",
        f"\\newcommand{{\\PrevGesDim}}{{{metrics['previous_higher_dim_padding_offset']}}}",
        f"\\newcommand{{\\MaxAbsLocalEntry}}{{{metrics['max_abs_local_entry']}}}",
        f"\\newcommand{{\\MaxAbsTensorEntry}}{{{metrics['max_abs_tensor_entry']}}}",
        f"\\newcommand{{\\EdgesPerParty}}{{{lg['A']['edges']}}}",
        f"\\newcommand{{\\TotalPairs}}{{{metrics['pairwise_pairs']}}}",
        f"\\newcommand{{\\TotalMaxHyps}}{{{bp['A|BC']['maximal_hyperplanes'] + bp['B|CA']['maximal_hyperplanes'] + bp['C|AB']['maximal_hyperplanes']:,}}}",
        f"\\newcommand{{\\TotalLeanCerts}}{{{lc['total_mod23_certs']}}}",
        f"\\newcommand{{\\LeanPrimeP}}{{{lc['modulus_p']}}}",
        f"\\newcommand{{\\LeanPrimeQ}}{{{lc['cross_check_modulus_q']}}}",
        f"\\newcommand{{\\StrongNonlocPairs}}{{{bp['A|BC']['strong_nonlocality_pair_count']}}}",
        "",
        "% Table 1 rows: two side-by-side blocks (0..11 | 12..23)",
        "\\newcommand{\\WitnessTableRows}{%",
    ]

    for i in range(12):
        j = i + 12
        row = (
            f"  {i} & {fmt_vec(A[i])} & {fmt_vec(B[i])} & {fmt_vec(C[i])} & "
            f"{j} & {fmt_vec(A[j])} & {fmt_vec(B[j])} & {fmt_vec(C[j])} \\\\"
        )
        lines.append(row)
        if i in (2, 5, 8):
            lines.append("  \\addlinespace[2.5pt]")
    lines.append("}")
    lines.append("")

    # Table 2 rows: bipartition verification summary
    lines.append("\\newcommand{\\BipartitionSummaryRows}{%")
    cut_defs = [
        ("A|BC", "$A\\mid BC$", "A", lc["certs_A_BC"]),
        ("B|CA", "$B\\mid CA$", "B", lc["certs_B_CA"]),
        ("C|AB", "$C\\mid AB$", "C", lc["certs_C_AB"]),
    ]
    for key, label, party, n_lean in cut_defs:
        cm = bp[key]
        dist = cm["hyperplane_size_distribution"]
        dist_str = ", ".join(f"{k}:{dist[k]}" for k in sorted(dist, key=int))
        row = (
            f"  {label} & {lg[party]['edges']} & "
            f"{cm['maximal_hyperplanes']} & {dist_str} & "
            f"{cm['max_hyperplane_size']} & {n_lean} & "
            f"{cm['strong_nonlocality_exact_rank_mod_1000003']} \\\\"
        )
        lines.append(row)
    lines.append("}")
    lines.append("")

    # Table 3 rows: degree-8 basis certificates for Corollary 4
    lines.append("\\newcommand{\\DegEightTableRows}{%")
    for key, label, _party, _n_lean in cut_defs:
        cm = bp[key]
        res_str = ", ".join(str(r) for r in cm["degree8_residues_mod_6"])
        det_fmt = fmt_signed_int(cm["degree8_basis_det"])
        row = (
            f"  {label} & $\\{{{res_str}\\}}$ & "
            f"{det_fmt} & {cm['degree8_basis_det_mod_101']} \\\\"
        )
        lines.append(row)
    lines.append("}")
    lines.append("")

    # Table 4 rows: higher-dimensional equal-dimension upper bounds
    lines.append("\\newcommand{\\HigherDimTableRows}{%")
    for item in hd:
        row = (
            f"  {item['d']} & {item['one_block_shell']:,} & "
            f"{item['block_tiled']:,} & {item['recursive_F_d']:,} \\\\"
        )
        lines.append(row)
    lines.append("}")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    rendered = render_tex()
    if args.check:
        if not OUT_PATH.exists() or OUT_PATH.read_text(encoding="utf-8") != rendered:
            print(f"ERROR: drift in {OUT_PATH}", file=sys.stderr)
            return 1
        print("TEX MACRO DRIFT CHECK PASS.")
        return 0

    OUT_PATH.write_text(rendered, encoding="utf-8", newline="\n")
    print(f"Wrote {OUT_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
