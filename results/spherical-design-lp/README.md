# Fisher's bound is optimal for two-point linear programming on spherical designs of even strength at and above the quadratic threshold (Nikova-Nikov conjecture)

[![Checks](https://github.com/6/clank-lab/actions/workflows/spherical-design-lp.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/spherical-design-lp.yml)

A spherical design is a finite set of equally weighted points on a sphere whose average reproduces the integral of every polynomial up to a chosen degree. A classical formula gives a lower bound on the number of points. For designs of even strength, Nikova and Nikov conjectured that comparing pairs of points cannot improve that formula once the ambient dimension is at least two plus the square of half the strength. We prove their conjecture for auxiliary polynomials of every finite degree. Whether a set of points has exactly that size is a separate question. [Spherical designs](https://en.wikipedia.org/wiki/Spherical_design) · [The question as stated by Glazyrin and Nozaki](https://arxiv.org/html/2611.41200v1#S6.SS5)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24788859](https://doi.org/10.5281/zenodo.24788859)

## Abstract

For spherical designs of even strength $2e$, we prove that the best lower bound on their size from two-point linear programming equals the Fisher bound of Delsarte, Goethals and Seidel whenever $e\ge1$ and $d\ge e^2+2$. This proves the conjecture attributed to Nikova and Nikov. A design averages every polynomial of degree at most $2e$ exactly on the unit sphere in dimension $d$. The bound uses auxiliary polynomials of pairwise inner products. We allow every finite degree, and a polynomial of degree $2e$ attains the optimum. Existence of a design of that size is a separate question.

Nikova adapted the Boyvalenkov, Danev and Boumova sign criterion to designs using Levenshtein's quadrature. For $e\ge2$, Boumova's results give the sign in degree $2e+3$, including its zero at $d=e^2+2$. We prove the signs in every degree. For $d\ge4096$ a hand argument constructs the quadrature, bounds its node spectra and handles the short degrees. Lean derives optimality from quadrature signs, positivity in the long middle range from spectral bounds, and positivity at large degrees from integral and moment bounds. An exact certificate covers $2\le e\le63$, $e^2+2\le d\le4095$.

This work has not yet been reviewed by experts. The proofs, computations, code, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this folder, use Python, Git and the Lean toolchain manager elan. Allow a few minutes for the exact certificate and several more for the first Lean dependency download. The paper gives the hand proof in dimensions at least 4096. The Lean project checks the conditional steps and states the full theorem for comparison. [Certificate and independent checker](checks/README.md) · [Lean statements and hypotheses](lean/README.md)

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check.py
cd lean
lake exe cache get RadauLP.lean MiddleDegree.lean TailCore.lean TailIntegral.lean
lake build
```

<img src="data/radau.svg" width="510" alt="A quadrature rule places weights 10/27, 16/27 and 1/27 at minus one half, one quarter and one, respectively.">

For degree four in ambient dimension six, these three weighted samples give the exact spherical average of every polynomial of degree at most four in one coordinate. The endpoint weight is one twenty-seventh, and the optimal two-point lower bound is 27.

## Credits

Delsarte, Goethals and Seidel proved the Fisher bound. Levenshtein’s quadrature gives the endpoint weight used in the proof. Boyvalenkov, Danev and Boumova introduced the sign test for spherical codes. Nikova adapted it to designs, proved its fixed-parameter limit, and derived a below-threshold improvement from their work. Nikova and Nikov gave the necessary and sufficient criterion. The maximizing polynomial through degree $2e$ is classical. [Fisher bound, Theorem 5.11](https://doi.org/10.1007/BF03187604) · [Levenshtein](https://doi.org/10.1007/BF00053379) · [Code criterion, Theorem 3.1](https://doi.org/10.1109/18.532903) · [Nikova, Theorems 4.11–4.15 and 4.19](https://doi.org/10.6100/IR515726) · [Nikova and Nikov, Theorem 2.2](https://www.researchgate.net/publication/2327500_Necessary_and_sufficient_conditions_for_improving_the_Delsarte_bound_for_tau-designs) · [2003 article](https://doi.org/10.1023/A:1022544725332)

Boyvalenkov and Nikova, and independently Yudin, improved the lower bound in some dimensions. Boumova’s endpoint formulas give the sign at degree $2e+3$ and its zero at the threshold. Glazyrin and Nozaki attribute the conjecture to Nikova and Nikov, test degrees through 40 and leave the unrestricted case open. Salmon proves an exponential improvement when strength divided by dimension tends to a positive constant. We control every degree throughout the conjectured range. [Boyvalenkov and Nikova, p. 155](https://www.math.bas.bg/infres/MathBalk/MB-12/MB-12-151-160.pdf) · [Yudin, equations (3) and (5)](https://doi.org/10.1070/IM1997v061n03ABEH000132) · [Boumova, Chapter 3](https://doi.org/10.6100/IR552987) · [Glazyrin and Nozaki, §6.5](https://arxiv.org/html/2611.41200v1#S6.SS5) · [Salmon, Theorem A](https://arxiv.org/abs/2612.00830v1) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSphericalDesignLp2026,
  author       = {Graham, Peter},
  title        = {{Fisher's bound is optimal for two-point linear programming on spherical designs of even strength at and above the quadratic threshold (Nikova-Nikov conjecture)}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/spherical-design-lp-v1/results/spherical-design-lp}},
  doi          = {10.5281/zenodo.24788859}
}
```
