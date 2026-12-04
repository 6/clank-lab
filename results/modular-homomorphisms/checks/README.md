# Replaying the checks

Run `sh checks/replay.sh` from the result directory on Linux. The script checks out Mathlib for Lean 4.19.0, downloads compiled dependencies, compiles the local sources in import order with warnings treated as errors, and compares Lean's reported axioms with the expected declarations. With an existing checkout of the pinned Mathlib and its compiled dependencies, set `MATHLIB_DIR` to that checkout. Python uses its standard library.

`python3 -B checks/final_classifier_controls.py` checks fifteen fixed graph and modulus pairs by enumerating induced targets, testing isomorphisms and counting automorphisms. It checks the coefficients and the result of pruning each positive row. The six-vertex double star at eight has three rows, all of which pass. In Lean, the triangle also exercises the decision at six and eighteen. The unrestricted theorems are in the [Lean project](../lean/README.md).

To rebuild the PDF with pdfLaTeX and latexmk, run the following from the paper directory.

```sh
SOURCE_DATE_EPOCH=1796342400 FORCE_SOURCE_DATE=1 latexmk -norc -pdf paper.tex
```

## Further credits

Göbel, Goldberg and Richerby treated cactus and square-free targets at parity, and Focke, Goldberg, Roth and Živný treated graphs excluding a four-vertex complete minor. Kazeminia and Bulatov's cycle construction uses the fact that two distinct vertices of a square-free graph share at most one neighbor. [Cactus graphs](https://arxiv.org/abs/1307.0556) · [Square-free graphs at parity](https://arxiv.org/abs/1501.07539) · [Minor-free graphs](https://arxiv.org/abs/2006.16632) · [Square-free graphs at a prime](https://arxiv.org/abs/1905.10682)

Lagodzinski, Göbel, Casel and Friedrich studied vertex-surjective counts and linear independence of homomorphism functions in prime fields. The digit identity used in the forward direction is Lucas's congruence. The reverse direction uses the automorphism order on the diagonal of an injective-anchor count. [Prime-field counts](https://arxiv.org/abs/2011.04827)

Faben studied generalized satisfiability modulo a fixed integer. Guo, Huang, Lu and Xia proved a weighted composite-modulus classification on the Boolean domain. Kazeminia and Bulatov's STACS papers study modular constraint counting over a prime, including three-element and conservative domains. Göbel's thesis gives the four-vertex path control and the Chinese remainder observation in Section 3.6. [Faben](https://arxiv.org/abs/0809.1836) · [Boolean weights](https://doi.org/10.4230/LIPIcs.STACS.2011.249) · [STACS 2025](https://arxiv.org/abs/2501.04224) · [STACS 2026](https://arxiv.org/abs/2510.09950)
