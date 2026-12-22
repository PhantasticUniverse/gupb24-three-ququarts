# Minimum-Cardinality Three-Ququart Genuinely Unextendible Product Basis ($G_{\min}(4, 3) = 24$)

This repository accompanies the manuscript *"A Minimum-Cardinality Three-Ququart Genuinely Unextendible Product Basis"* (Xavier Butler, December 2026), resolving the open question of Demianowicz (*Quantum Inf. Process.* **25**, 67 (2026), §IV.B.2) by constructing an explicit **24-state genuinely unextendible product basis (GUPB)** in $(\mathbb{Z}^4)^{\otimes 3} \subset (\mathbb{C}^4)^{\otimes 3}$ with every coordinate in $\{-6,\dots,6\}$ and certifying it inside the pure Lean 4 kernel.

## Headline Results

1. **Exact Minimum Cardinality:** Proves $G_{\min}(4, 3) = 24$, attaining the Demianowicz (2022) / Shi et al. (2023) lower bound $\lceil(3 \cdot 4^2 - 1)/2\rceil = 24$ and improving the best previous construction ($4^3 - 13 = 51$, Shi et al. 2026) by 27 states.
2. **Pure-Kernel Lean 4 Proof (`lean/`):** Proves `OMA.Physics.three_ququart_genuinely_unextendible_product_basis.main` in Lean `v4.33.1` + Mathlib with **zero `sorry`**, **zero `native_decide`**, strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and full `leanchecker` pass via 248 mod-23 right-inverse certificates and 2,024-triple covers per bipartition.
3. **Three Quantum Information Corollaries:**
   - **40D Real PPT Bound-Entangled State:** $\rho = \frac{1}{40}(I_{64} - \sum_{i=0}^{23} |\hat{\psi}_i\rangle\langle\hat{\psi}_i|)$ satisfies $\rho^{T_A} = \rho^{T_B} = \rho^{T_C} = \rho \succeq 0$ over $\mathbb{Q}$ and is genuinely entangled across every bipartition.
   - **Strong Quantum Nonlocality Without Entanglement:** Exact finite-field Gaussian elimination ($\mathbb{F}_{1000003}$ and $\mathbb{F}_{1000033}$) proves $\dim L_{BC} = \dim L_{AC} = \dim L_{AB} = 255 = 16^2 - 1$.
   - **Higher Tripartite Dimensions:** Shell padding yields explicit real-entry GUPBs of cardinality $d_A d_B d_C - 40$ (40D complementary GES) for all $4 \le d_A \le d_B \le d_C$.

## Repository Layout

- `data/gupb24_witness.json` — Canonical single-source 24-vector exact integer witness (`max |entry| = 6`).
- `data/summary_metrics.json` — Canonical deterministic metrics generated from `scripts/verify_gupb24.py`.
- `lean/` — Modular 19-file Lean 4.33.1 formal proof (`Gupb24.lean` + `Gupb24/*.lean`).
- `lts/three-ququart-genuinely-unextendible-product-basis.lean` — Single-file (< 500 KB) Lean 4 proof export.
- `scripts/verify_gupb24.py` — Zero-floating-point algebraic verifier (Bareiss, optional SymPy, exact finite-field nonlocality rank 255, exact rational PPT check, `--check` drift mode).
- `scripts/generate_lean_certs.py` — Deterministic generator and `--check` parity verifier for the Lean 4 witness/certificate modules.
- `scripts/audit_lean_policy.py` — Forbidden-token, statement-parity, isolated axiom, and `leanchecker` auditor.
- `scripts/build_single_file_lts.py` — Deterministic single-file bundler and `--check` drift verifier.
- `scripts/mutation_audit.py` — Fault-injection regression script testing witness and policy invariants.
- `scripts/build_release_zip.py` — Closed-manifest deterministic archive and `CHECKSUMS.sha256` builder/verifier.
- `tests/test_gupb24.py` — Automated pytest suite.
- `paper/` — Manuscript LaTeX source (`gupb24_three_ququarts.tex`), compiled PDF (`gupb24_three_ququarts.pdf`), deterministic macro/table renderer (`render_macros.py`), and deterministic TikZ Figure 1 renderer (`render_fig1_tikz.py`).

## Quick Reproduction

### 1. Python Exact Verification & Test Suite (Fresh Virtual Environment)

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt

PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_gupb24.py --check --sympy
PYTHONDONTWRITEBYTECODE=1 python3 scripts/generate_lean_certs.py --check
PYTHONDONTWRITEBYTECODE=1 python3 scripts/build_single_file_lts.py --check
PYTHONDONTWRITEBYTECODE=1 python3 paper/render_macros.py --check
PYTHONDONTWRITEBYTECODE=1 python3 paper/render_fig1_tikz.py --check
PYTHONDONTWRITEBYTECODE=1 pytest -q tests/test_gupb24.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/mutation_audit.py
```

### 2. Lean 4 Build & Independent Kernel Check

Requires `elan` with toolchain `leanprover/lean4:v4.33.1`:

```bash
cd lean
lake exe cache get
lake build
cd ..
PYTHONDONTWRITEBYTECODE=1 python3 scripts/audit_lean_policy.py --kernel
```

To verify the single-file export directly inside the same Lean environment:

```bash
cd lean
lake env lean ../lts/three-ququart-genuinely-unextendible-product-basis.lean
```

### 3. Rebuilding Figure 1 and the Manuscript PDF

```bash
PYTHONDONTWRITEBYTECODE=1 python3 paper/render_macros.py
PYTHONDONTWRITEBYTECODE=1 python3 paper/render_fig1_tikz.py
cd paper && pdflatex -interaction=nonstopmode -halt-on-error gupb24_three_ququarts.tex \
         && pdflatex -interaction=nonstopmode -halt-on-error gupb24_three_ququarts.tex
```

## AI-Assistance Disclosure & License

Computational exploration, algebraic construction, and Lean 4 formalization were carried out with AI assistance under human direction; every mathematical claim is backed by exact integer arithmetic and machine-checked inside the Lean 4 kernel. Released under the MIT License (`LICENSE`); third-party attributions and font licenses are recorded in `NOTICE.md`.
