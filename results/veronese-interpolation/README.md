# Veronese varieties through general points in every dimension and degree

[![Checks](https://github.com/6/clank-lab/actions/workflows/veronese-interpolation.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/veronese-interpolation.yml)

Through any $d+3$ points in general position in $d$-dimensional projective space there passes exactly one [rational normal curve](https://en.wikipedia.org/wiki/Rational_normal_curve), the image of a line under the [Veronese map](https://en.wikipedia.org/wiki/Veronese_surface) of degree $d$. In 2016 Aaron Landesman and Anand Patel asked whether the same holds for higher-dimensional Veronese varieties: do $M+n+1$ general points of projective space of dimension $M-1$, with $M=\binom{n+d}{d}$, lie on some image of $n$-dimensional projective space under the Veronese map of degree $d$? The answer was already known to be yes for rational normal curves, for the quadratic Veronese surface, by Arthur Coble's work of 1922, for the cubic Veronese surface, by Landesman and Patel, and for quadratic Veronese varieties of odd dimension, by Ray Shang. We prove that the answer is yes for every $n$ and $d$ over an algebraically closed field of characteristic zero, and that only finitely many such varieties pass through the points. Their number remains open in general.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24786605](https://doi.org/10.5281/zenodo.24786605)

## Abstract

Fix integers $n,d\ge1$ and put $M=\binom{n+d}{d}$. The $d$-uple Veronese embedding maps $\mathbb{P}^n$ to $\mathbb{P}^{M-1}$ by all monomials of degree $d$. Over an algebraically closed field of characteristic zero, we prove that $M+n+1$ general points of $\mathbb{P}^{M-1}$ lie on the image of this embedding under some projective linear transformation, and on only finitely many such images. This answers Question 7.6 of Aaron Landesman and Anand Patel, who asked whether Veronese varieties satisfy interpolation. For rational normal curves the answer is classical. Arthur Coble proved in 1922 that nine general points of $\mathbb{P}^5$ lie on four quadratic Veronese surfaces. Landesman and Patel proved that thirteen general points of $\mathbb{P}^9$ lie on a cubic Veronese surface, and Anand Deopurkar and Patel proved that they lie on exactly 4246. Ray Shang proved, over the complex numbers, that quadratic Veronese varieties of odd dimension satisfy interpolation, with a lower bound for their number. We do not determine the number in general. Our configuration of points is a natural lattice of Chung and Yao together with $n+1$ further points; the two parts are contact star configurations in the sense of Carlini, Catalisano, Favacchio and Guardo. We give explicit nonzero weights for a linear relation among the values of forms of degree $d+1$ at these points, and use it to show that at this configuration, moving the points along the Veronese variety and moving the variety by linear transformations together realize every first-order motion of the points. Lean checks this surjectivity for the affine map sending an invertible matrix and $M+n+1$ vectors to the transformed Veronese images of the vectors, from three properties of the configuration that the paper proves in writing, and exact computations check the configuration in small cases.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Elan installed, the following checks the tangent theorem and its axioms. Allow several minutes for the initial Mathlib download and under a minute for the build. [Formal statement](lean/README.md)

```sh
cd lean
lake exe cache get
lake build
```

With Python 3 and no other packages, the following recomputes the configuration and the Jacobian minors for seven pairs $(n,d)$ in under a second. [Commands and table](checks/README.md)

```sh
sh checks/verify.sh
```

## Credits

Aaron Landesman and Anand Patel posed the question as Question 7.6 of their paper on interpolation for del Pezzo surfaces, and it appears as Question 9.1.1 in Landesman's thesis, advised by Joe Harris and Patel. Their Theorem A.7 lets interpolation be checked as dominance of an incidence map, which is how we deduce interpolation in their sense for $d\ge2$. Arthur Coble proved that nine general points of five-dimensional space lie on four quadratic Veronese surfaces, and Landesman and Patel proved the cubic surface case. Ray Shang treated quadratic Veronese varieties of odd dimension, with a lower bound for their number, and Anand Deopurkar and Patel counted the cubic Veronese surfaces through thirteen general points. [Landesman and Patel](https://doi.org/10.2422/2036-2145.201702_019) · [Thesis](https://arxiv.org/abs/1605.01117v1) · [Coble](https://doi.org/10.1090/S0002-9947-1922-1501210-8) · [Shang](https://arxiv.org/abs/2411.16672v1) · [Deopurkar and Patel](https://arxiv.org/abs/2411.14232v1)

The configuration is a natural lattice of Chung and Yao, whose Lagrange fundamental polynomials are products of linear forms, together with $n+1$ further points; the two parts are contact star configurations in the sense of Carlini, Catalisano, Favacchio and Guardo, whose Theorem 4.3 gives the Hilbert function of such unions in the plane. Igor Dolgachev gave a modern account of Coble's theorem. The formal part uses Lean 4 and Mathlib. Iwasaki's Goppa duality for surfaces and other related work are credited in the checks. [Chung and Yao](https://doi.org/10.1137/0714050) · [Contact stars](https://arxiv.org/abs/2102.05128v1) · [Dolgachev](https://arxiv.org/abs/math/0205197v2) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamVeroneseInterpolation2026,
  author       = {Graham, Peter},
  title        = {{Veronese varieties through general points in every dimension and degree}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/veronese-interpolation-v1/results/veronese-interpolation}},
  doi          = {10.5281/zenodo.24786605}
}
```
