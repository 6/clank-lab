# Conductors of degree-two functions in the extended Selberg class

[![Checks](https://github.com/6/clank-lab/actions/workflows/degree-two-conductors.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/degree-two-conductors.yml)

The functions in the extended Selberg class are nonzero Dirichlet series absolutely convergent for $\Re s > 1$ satisfying a functional equation with a gamma factor and admitting finite-order meromorphic continuation with at most a pole at $s = 1$. Each function has a degree $d$ and a positive real conductor $q$. In a paper published online in 2022 and in print in 2023, Jerzy Kaczorowski, Alberto Perelli, and Maciej Radziejewski proved that every real $q \ge 4$ and every $q = 4\cos^2(\pi/m)$ with integer $m \ge 3$ occurs as the conductor of a degree-two function in the extended Selberg class, and asked whether the conjugate of $4\cos^2(\pi/5)$, $q_- = (3-\sqrt{5})/2$, occurs and whether any $q$ with unique continued-fraction weight fails to occur. We prove that no other real number occurs: the set of degree-two conductors is exactly $`\{4\cos^2(\pi/m) : m \in \mathbb{Z},\, m \ge 3\} \cup [4,\infty)`$. In particular, every degree-two function in the extended Selberg class has conductor at least $1$, and none has conductor $q_-$. [Selberg class](https://en.wikipedia.org/wiki/Selberg_class) · [Dirichlet series](https://en.wikipedia.org/wiki/Dirichlet_series) · [KPR, Acta Arithmetica](https://doi.org/10.4064/aa220721-30-9) · [Radziejewski (2024)](https://doi.org/10.7169/facm/2121)

Written proof, with the deduction checked in Lean from paper-proved inputs and a cited-lemma axiom; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25327282](https://doi.org/10.5281/zenodo.25327282)

## Abstract

We determine the exact set of conductors of degree-two $L$-functions in the extended Selberg class $`\mathcal{S}_2^\sharp`$: a real number $q$ is the conductor of some $`F \in \mathcal{S}_2^\sharp`$ if and only if $q \ge 4$ or $q = 4\cos^2(\pi/m)$ for an integer $m \ge 3$. In particular, every $`F \in \mathcal{S}_2^\sharp`$ has conductor $q \ge 1$, and none has conductor $(3-\sqrt{5})/2$, answering an open problem of Jerzy Kaczorowski, Alberto Perelli, and Maciej Radziejewski. Kaczorowski, Perelli, and Radziejewski proved sufficiency via Hecke groups; where Hecke (1936) proved the analogous width restriction under his single-gamma hypotheses, we prove necessity without assuming an Euler product, the Ramanujan conjecture, real coefficients, or a special gamma factor. For $h = \sqrt{q} \in (0,2)$ outside the Hecke values, a parabolic iteration in $`\mathrm{SL}_2(\mathbb{R})`$ yields words that approximate small horizontal translations near cusp points over zero and cancel unit phases in pairs, forcing a nonconstant Fourier series to be constant by approximate Mellin inversion. Lean checks the deduction of the theorem from two hypotheses proved on paper (`GrowingEstimate` and `WordBounds`) and from Lemma 6 of Kaczorowski, Perelli, and Radziejewski, which enters Lean as an axiom and is not checked in Lean. The paper-only proofs establish `GrowingEstimate` (contour shift, Phragmén–Lindelöf strip bound, Stirling gamma expansion, and residue bounds) and `WordBounds` (parabolic-iteration asymptotics and rates, safe rectangles, and paired-path estimates).

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With Elan installed, run the following in the result folder. After the Mathlib cache is available, the build checks the Lean deduction of the classification theorem (`KPR.main_of_obligations : Obligations → Claim`) from two hypotheses proved on paper (`GrowingEstimate` and `WordBounds`, as quantified in `Obligations`) and from Lemma 6 of Kaczorowski, Perelli, and Radziejewski (`KPR_Lemma6`), which enters Lean as an axiom and is not checked in Lean. Both hypotheses are proved on paper: `GrowingEstimate` covers the contour shift, the Phragmén–Lindelöf strip bound, the Stirling gamma expansion and remainder, and the residue bounds; `WordBounds` covers the parabolic-iteration asymptotics and rates, safe rectangles, and paired-path estimates.

```sh
cd lean
lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
lake build
```

## Credits

Jerzy Kaczorowski, Alberto Perelli, and Maciej Radziejewski defined the continued-fraction weight obstruction for degree-two functions in the extended Selberg class (Theorem 1), proved sufficiency for $q = 4\cos^2(\pi/m)$ (integer $m \ge 3$ in the proof) and $q \ge 4$ (Lemma 6), established uniqueness of the weight for positive transcendental values, $q \ge 4$, and totally positive algebraic integers (Theorems 2 and 3), excluded explicit values by non-unique weights (Theorem 4), and posed Open Problem 1 on $(3-\sqrt{5})/2$ and unique-weight non-conductors. Kaczorowski and Perelli (2002, pp. 97–98) recall that degree and conductor are independent of the choice of gamma factor. For Erich Hecke's single-gamma signature $`\{h,k,\varepsilon\}`$ with $0 < h < 2$, Hecke (1936, Sätze 3 and 5) proved that a nonzero solution requires $h = 2\cos(\pi/m)$ for an integer $m \ge 3$. Maciej Radziejewski proved that parameters failing the loop condition are dense in $(0,4)$ (Theorem 1) and accumulate at $(3\pm\sqrt{5})/2$ through rationals (Theorem 2, numbering from [arXiv:2408.10385v2](https://arxiv.org/abs/2408.10385v2)). [KPR (2023)](https://doi.org/10.4064/aa220721-30-9) · [KP (2002)](https://doi.org/10.4064/aa104-2-1) · [Radziejewski (2024)](https://doi.org/10.7169/facm/2121)

Building on Lemma 6 of Kaczorowski, Perelli, and Radziejewski for sufficiency, this work proves necessity for general gamma factors by combining a uniform approximate Mellin inversion formula with the conjugation iteration from the standard proof of Shimizu's lemma ([Shimizu 1963](https://doi.org/10.2307/1970201); see [Parker](https://surgery.matrix.jp/math/kamiya/talks/parker.pdf) for the recurrence formula) and safe paired traversals near cusp points over zero. Lean 4 with Mathlib checks the final deduction: the theorem follows from the analytic and geometric hypotheses (`GrowingEstimate` and `WordBounds`, covering the Stirling expansion, Phragmén–Lindelöf bound, and iteration rates), which are proved on paper, and from Lemma 6 of Kaczorowski, Perelli, and Radziejewski, which enters Lean as an axiom and is not checked in Lean.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamDegreeTwoConductors2026,
  author       = {Graham, Peter},
  title        = {{Conductors of degree-two functions in the extended Selberg class}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/degree-two-conductors-v1/results/degree-two-conductors}},
  doi          = {10.5281/zenodo.25327282}
}
```
