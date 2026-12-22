# Notices and Third-Party Attributions

This project is released under the MIT License (`LICENSE`). The following third-party software, mathematical references, and embedded document fonts are used or cited:

## 1. Formal Verification & Software Dependencies

- **Lean 4 (`v4.33.1`):** Lean FRO, Apache License 2.0.
- **Mathlib4 (`v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474`):** Leanprover Community, Apache License 2.0.
- **Formal Problem Statement Interface:** The declaration names and signature of `OMA.Physics.three_ququart_genuinely_unextendible_product_basis.main` match the public open physics benchmark statement `three-ququart-genuinely-unextendible-product-basis` (PR #333471 on `lefttosolve2/open-math-agents`, authored by `@Viking78Bot`, Dec 2026).
- **Python Libraries (`requirements.txt`):**
  - `numpy` (`2.5.2`) — BSD-3-Clause License.
  - `sympy` (`1.13.2`) — BSD-3-Clause License.
  - `pytest` (`9.0.2`) — MIT License.

## 2. Embedded PDF Fonts (`paper/gupb24_three_ququarts.pdf`)

Every font embedded in `paper/gupb24_three_ququarts.pdf` is a Type 1 outline font (zero Type 3 bitmap fonts), verified with `pdffonts`:

- **Latin Modern (`LMRoman5/6/7/8/9/10/12`, `LMMathItalic6/7/8/9/10`, `LMMathSymbols6/7/8/9/10`, `LMMathExtension10`, `LMMono9/10`):** GUST Font License v1.0 (LPPL 1.3c or later), Polish TeX Users Group (GUST).
- **AMSFonts Blackboard Bold (`MSBM10`):** SIL Open Font License, Version 1.1 (`OFL.txt`, Copyright 1997, 2009 American Mathematical Society); `amsfonts` LaTeX package macros under LPPL 1.3c or later.

## 3. Primary Scientific Literature Cited

All references in `paper/gupb24_three_ququarts.tex` were verified against primary sources:

1. C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin, and B. M. Terhal, *Unextendible Product Bases and Bound Entanglement*, Phys. Rev. Lett. **82**, 5385–5388 (1999), arXiv:quant-ph/9808030.
2. M. Demianowicz and R. Augusiak, *From unextendible product bases to genuinely entangled subspaces*, Phys. Rev. A **98**, 012313 (2018), doi:10.1103/PhysRevA.98.012313, arXiv:1712.08916.
3. M. Demianowicz, *Negative result about the construction of genuinely entangled subspaces from unextendible product bases*, Phys. Rev. A **106**, 012442 (2022), doi:10.1103/PhysRevA.106.012442.
4. M. Demianowicz, *Progress in the study of the (non)existence of genuinely unextendible product bases*, Quantum Inf. Process. **25**, 67 (2026), doi:10.1007/s11128-026-05072-w, arXiv:2509.26135.
5. D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin, and B. M. Terhal, *Unextendible product bases, uncompletable product bases and bound entanglement*, Commun. Math. Phys. **238**, 379–410 (2003), doi:10.1007/s00220-003-0877-6, arXiv:quant-ph/9908070.
6. S. Halder, M. Banik, S. Agrawal, and S. Bandyopadhyay, *Strong Quantum Nonlocality without Entanglement*, Phys. Rev. Lett. **122**, 040403 (2019), doi:10.1103/PhysRevLett.122.040403, arXiv:1808.00318.
7. M.-S. Li, *Genuinely Unextendible Product Bases from Maximum Distance Separable Codes*, arXiv:2608.09504 (2026).
8. M.-S. Li and Y.-L. Wang, *Bounds on the smallest sets of quantum states with special quantum nonlocality*, Quantum **7**, 1101 (2023).
9. F. Shi, G. Bai, X. Zhang, Q. Zhao, and G. Chiribella, *Unextendible product bases from orthogonality graphs*, Phys. Rev. Research **5**, 033144 (2023).
10. F. Shi, G. Bai, X. Zhang, Q. Zhao, and L. Li, *A Minimum-Cardinality Genuinely Unextendible Product Basis in Three Qutrits*, arXiv:2608.12785 (2026).
11. F. Shi, M.-S. Li, M. Hu, L. Chen, M.-H. Yung, Y.-L. Wang, and X. Zhang, *Strongly nonlocal unextendible product bases do exist*, Quantum **6**, 619 (2022).
12. M. Millañanco (`@tangodelta217`), *Prove the existence and minimality of a 24-state GUPB for three ququarts*, `https://github.com/tangodelta217/three-ququart-gupb` and Lean 4 proof linked in `lefttosolve2/open-math-agents#277206`, fork commit `ff0ca06352cfbeebdd75ae702557c975200e6cea` (December 13, 2026) — first public 24-state three-ququart GUPB construction and Lean 4 minimality proof.
