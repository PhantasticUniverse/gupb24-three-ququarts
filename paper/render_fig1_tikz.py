#!/usr/bin/env python3
"""Deterministic pure-stdlib TikZ Figure 1 renderer from canonical JSON data.

Reads `data/gupb24_witness.json` and `data/summary_metrics.json` and renders
`paper/fig1_orthogonality_anatomy.tex` using native LaTeX/Latin Modern fonts
(zero external plotting dependencies, zero Type 3 fonts, deterministic output).
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
WITNESS_PATH = REPO_ROOT / "data" / "gupb24_witness.json"
METRICS_PATH = REPO_ROOT / "data" / "summary_metrics.json"
OUT_PATH = REPO_ROOT / "paper" / "fig1_orthogonality_anatomy.tex"


def dot4(u: list[int], v: list[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def render_tikz() -> str:
    witness = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    metrics = json.loads(METRICS_PATH.read_text(encoding="utf-8"))
    A, B, C = witness["A"], witness["B"], witness["C"]
    bp = metrics["bipartitions"]

    lines: list[str] = [
        "% Auto-generated from data/gupb24_witness.json and data/summary_metrics.json.",
        "% Do not edit by hand; run `python3 paper/render_fig1_tikz.py`.",
        "\\begin{tikzpicture}[font=\\footnotesize]",
        "  \\definecolor{colA}{RGB}{0,114,178}",
        "  \\definecolor{colB}{RGB}{230,159,0}",
        "  \\definecolor{colC}{RGB}{0,158,115}",
        "  \\definecolor{colDiag}{RGB}{242,242,242}",
        "",
        "  % ================= Panel (a): 24x24 Edge-Disjoint K_24 Map =================",
        "  \\begin{scope}[xshift=0cm, yshift=0cm]",
        "    \\def\\cs{0.215}",
        "    \\node[anchor=south, font=\\small\\bfseries] at (12*\\cs, 24*\\cs + 0.16) {(a) Edge-disjoint $K_{24}$ decomposition};",
    ]

    # Fill 24x24 grid cells (row r from top 0..23 -> y = (23-r)*cs)
    for r in range(24):
        for c in range(24):
            if r == c:
                col = "colDiag"
            elif dot4(A[r], A[c]) == 0:
                col = "colA"
            elif dot4(B[r], B[c]) == 0:
                col = "colB"
            elif dot4(C[r], C[c]) == 0:
                col = "colC"
            else:
                raise AssertionError(f"Non-orthogonal pair ({r},{c})")
            y0 = (23 - r) * 0.215
            x0 = c * 0.215
            lines.append(
                f"    \\fill[{col}] ({x0:.3f},{y0:.3f}) rectangle ({x0 + 0.215:.3f},{y0 + 0.215:.3f});"
            )

    # Cell boundaries (every 3 white, every 6 dark) and outer border
    for k in range(3, 24, 3):
        pos = k * 0.215
        if k % 6 == 0:
            lines.append(f"    \\draw[black!85, line width=0.8pt] ({pos:.3f},0) -- ({pos:.3f},5.160);")
            lines.append(f"    \\draw[black!85, line width=0.8pt] (0,{pos:.3f}) -- (5.160,{pos:.3f});")
        else:
            lines.append(f"    \\draw[white, line width=0.45pt] ({pos:.3f},0) -- ({pos:.3f},5.160);")
            lines.append(f"    \\draw[white, line width=0.45pt] (0,{pos:.3f}) -- (5.160,{pos:.3f});")
    lines.append("    \\draw[black!85, line width=0.7pt] (0,0) rectangle (5.160,5.160);")

    # Y-axis pair labels
    y_labels = [
        (21, "Pair 0"),
        (15, "Pair 1"),
        (9, "Pair 2"),
        (3, "Pair 3"),
    ]
    for y_idx, lbl in y_labels:
        yc = y_idx * 0.215
        lines.append(f"    \\node[anchor=east, inner sep=2pt] at (-0.06,{yc:.3f}) {{{lbl}}};")

    # X-axis cell labels
    x_labels = ["0--2", "3--5", "6--8", "9--11", "12--14", "15--17", "18--20", "21--23"]
    for idx, lbl in enumerate(x_labels):
        xc = (idx * 3 + 1.5) * 0.215
        lines.append(f"    \\node[anchor=east, rotate=40, inner sep=1pt, font=\\scriptsize] at ({xc:.3f},-0.08) {{{lbl}}};")

    # Panel (a) legend below
    lines.extend([
        "    \\fill[colA, draw=black!70, line width=0.3pt] (0.20,-1.05) rectangle (0.48,-0.83);",
        "    \\node[anchor=west] at (0.52,-0.94) {$G_A$ (92)};",
        "    \\fill[colB, draw=black!70, line width=0.3pt] (1.92,-1.05) rectangle (2.20,-0.83);",
        "    \\node[anchor=west] at (2.24,-0.94) {$G_B$ (92)};",
        "    \\fill[colC, draw=black!70, line width=0.3pt] (3.64,-1.05) rectangle (3.92,-0.83);",
        "    \\node[anchor=west] at (3.96,-0.94) {$G_C$ (92)};",
        "  \\end{scope}",
        "",
        "  % ================= Panel (b): Maximal Hyperplane Histogram (log10) =================",
        "  \\begin{scope}[xshift=7.05cm, yshift=0cm]",
        "    \\def\\W{7.55}",
        "    \\def\\H{5.16}",
        "    % Map y in [1, 1800] -> h = H * log10(y) / log10(1800)",
        "    \\node[anchor=south, font=\\small\\bfseries] at (0.5*\\W, \\H + 0.16) {(b) Inclusion-maximal hyperplanes};",
    ])

    max_y = 1800.0
    H = 5.16
    W = 7.55
    log_max = math.log10(max_y)

    # Horizontal grid lines & Y ticks at 1, 10, 100, 1000
    for tick in (1, 10, 100, 1000):
        yt = H * math.log10(tick) / log_max
        if tick > 1:
            lines.append(f"    \\draw[black!20, densely dotted, line width=0.45pt] (0,{yt:.3f}) -- ({W:.3f},{yt:.3f});")
        lines.append(f"    \\draw[black!85, line width=0.6pt] (-0.08,{yt:.3f}) -- (0,{yt:.3f});")
        lines.append(f"    \\node[anchor=east, inner sep=2pt] at (-0.10,{yt:.3f}) {{${tick}$}};")

    lines.extend([
        f"    \\draw[black!85, line width=0.7pt] (0,0) -- (0,{H:.3f});",
        f"    \\draw[black!85, line width=0.7pt] (0,0) -- ({W:.3f},0);",
        f"    \\node[rotate=90, anchor=south] at (-0.82,{H/2:.3f}) {{Maximal hyperplanes (log scale)}};",
        f"    \\node[anchor=north] at ({W/2:.3f},-0.62) {{Hyperplane cardinality $|M|$ (all $\\le 8$)}};",
    ])

    # Bars for sizes [3, 4, 7, 8]
    sizes = [3, 4, 7, 8]
    centers = [1.12, 2.90, 4.68, 6.46]
    bar_w = 0.44
    cuts = [
        ("A|BC", "colA", "$A\\mid BC$ (770)"),
        ("B|CA", "colB", "$B\\mid CA$ (824)"),
        ("C|AB", "colC", "$C\\mid AB$ (806)"),
    ]

    for s, xc in zip(sizes, centers):
        lines.append(f"    \\draw[black!85, line width=0.6pt] ({xc:.3f},0) -- ({xc:.3f},-0.08);")
        lines.append(f"    \\node[anchor=north] at ({xc:.3f},-0.12) {{$|M|={s}$}};")
        for idx, (cut_key, col, _lbl) in enumerate(cuts):
            val = bp[cut_key]["hyperplane_size_distribution"].get(str(s), 0)
            bx = xc + (idx - 1) * (bar_w + 0.10) - bar_w / 2.0
            if val > 0:
                bh = H * math.log10(val) / log_max
                lines.append(
                    f"    \\fill[{col}, draw=black!80, line width=0.4pt] ({bx:.3f},0) rectangle ({bx + bar_w:.3f},{bh:.3f});"
                )
                y_lbl = bh + (0.20 if (s == 3 and idx == 1) else 0.02)
                lines.append(
                    f"    \\node[anchor=south, inner sep=1pt, font=\\scriptsize] at ({bx + bar_w/2:.3f},{y_lbl:.3f}) {{{val}}};"
                )
            else:
                lines.append(
                    f"    \\node[anchor=south, inner sep=1pt, font=\\scriptsize, text=black!55] at ({bx + bar_w/2:.3f},0.02) {{0}};"
                )

    # Legend box in upper-right open space of Panel (b)
    lines.extend([
        "    \\fill[white, draw=black!35, line width=0.45pt, rounded corners=1.5pt] (4.70,3.70) rectangle (7.40,5.02);",
        "    \\fill[colA, draw=black!75, line width=0.35pt] (4.87,4.68) rectangle (5.17,4.88);",
        "    \\node[anchor=west] at (5.23,4.78) {$A\\mid BC$ (770)};",
        "    \\fill[colB, draw=black!75, line width=0.35pt] (4.87,4.28) rectangle (5.17,4.48);",
        "    \\node[anchor=west] at (5.23,4.38) {$B\\mid CA$ (824)};",
        "    \\fill[colC, draw=black!75, line width=0.35pt] (4.87,3.88) rectangle (5.17,4.08);",
        "    \\node[anchor=west] at (5.23,3.98) {$C\\mid AB$ (806)};",
        "  \\end{scope}",
        "\\end{tikzpicture}",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    rendered = render_tikz()
    if args.check:
        if not OUT_PATH.exists() or OUT_PATH.read_text(encoding="utf-8") != rendered:
            print(f"ERROR: drift in {OUT_PATH}", file=sys.stderr)
            return 1
        print("FIG1 TIKZ DRIFT CHECK PASS.")
        return 0

    OUT_PATH.write_text(rendered, encoding="utf-8", newline="\n")
    print(f"Wrote {OUT_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
