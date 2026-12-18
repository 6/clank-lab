# Smooth chord-arc surfaces with small constant need not admit uniform bi-Lipschitz parametrizations

[![Checks](https://github.com/6/clank-lab/actions/workflows/chord-arc-bilipschitz.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/chord-arc-bilipschitz.yml)

A smooth [hypersurface](https://en.wikipedia.org/wiki/Hypersurface) in Euclidean space is a chord-arc surface with small constant if on every ball centered on the surface its unit normal has small mean oscillation (small [BMO](https://en.wikipedia.org/wiki/Bounded_mean_oscillation) norm) and the scalar product of the displacement from the center with the average normal is uniformly small in absolute value compared to the radius. In 1997 Juha Heinonen and Stephen Semmes asked in [Thirty-three yes or no questions](https://doi.org/10.1090/S1088-4173-97-00012-X) (Question 7) whether such surfaces admit bi-Lipschitz parametrizations with a uniform bound. The [thirty-year survey](https://arxiv.org/abs/2510.19179) of Guy C. David, Pekka Pankka and Jeremy T. Tyson listed the question as open in 2025. We answer it negatively in every dimension $k\ge 2$ for ambient Euclidean chord distance. Each of our smooth examples has a bi-Lipschitz parametrization. No bound depending only on the dimension and the chord-arc constant works for all of them.

In independent concurrent work, [YaoKai Bian](https://arxiv.org/abs/2612.27232v1) obtained the same negative answer to the uniform form of Heinonen and Semmes's Question 7 in every dimension at least two. Bian submitted his paper to arXiv on December 17, 2026 at 01:59:25 UTC. Our version 1 appeared on GitHub later that day at 12:05:14 UTC. Zenodo created the record at 12:11:56 UTC. arXiv announced Bian’s paper on December 18 at 01:00 UTC. The two works are independent. We make no priority claim.

Both proofs combine Bishop's detour argument with localized Nash–Kuiper corrugations. Bian's Theorem 1.1(ii) gives matching upper and lower bounds, of order $(1+m\varepsilon^2)^{1/4}$, on the optimal bi-Lipschitz constant at stage $m$ of a sequence for which both the BMO seminorm of the normal and the least chord-arc constant stay fixed and can be arbitrarily small. Here $\varepsilon>0$ is fixed along the sequence. For any fixed bi-Lipschitz bound greater than one, Bian's Corollary 5.4 shows that the number of points needed to rule it out grows at least exponentially in the inverse square of the chord-arc constant. Bian's Theorem 1.1 contains our main theorem, and he also answers Semmes's Question 1.9 (1993) in the negative and shows that his examples have quasisymmetric parametrizations with a common control function.

Written proof; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25326959](https://doi.org/10.5281/zenodo.25326959)

## Abstract

For every integer $k\ge 2$, every $\gamma>0$ and every $L\ge 1$, we construct a smooth embedded copy $S$ of $\mathbb{R}^k$ in $\mathbb{R}^{k+1}$ equal to the flat hyperplane $`\mathbb{R}^k\times\{0\}`$ outside a compact set. For every $z\in S$ and every $r>0$, the unit normal has mean oscillation at most $\gamma$ on $S\cap B(z,r)$, and its average $m$ there satisfies $|(y-z)\cdot m|\le\gamma r$ for every $y$ in that patch. Each example admits a bi-Lipschitz parametrization for ambient Euclidean chord distance, but there is no $L$-bi-Lipschitz bijection from $S$ onto $\mathbb{R}^k$, so no bound depending only on $k$ and $\gamma$ is possible. This answers the uniform formulation of Heinonen and Semmes's Question 7 in the negative in every dimension $k\ge 2$, in line with Semmes's negative conjecture. We use finitely many sparse Kuiper-type corrugations whose added area is negligible compared with the surface area in balls at earlier local graph scales. Adapting Bishop's planar detour argument, we show that a common bi-Lipschitz bound would force, at late stages, paths in the parameter domain shorter than a fixed lower bound on the distance between their endpoints.

Independently and concurrently, YaoKai Bian (arXiv:2612.27232) obtained the same negative answer in a form that contains our theorem, with matching quantitative estimates, and developed finite metric criteria for bi-Lipschitz distortion. We make no priority claim.

This work has not yet been reviewed by experts. The proof and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The proof is entirely written and analytic, with no computer search or formal-verification dependency. The Checks badge tracks the paper build. It does not verify the proof. To rebuild the paper PDF from the LaTeX source with TeX Live installed, run the following commands. The build takes a few seconds.

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

## Credits

Stephen Semmes listed bi-Lipschitz parametrization of these surfaces as an open problem in 1991 ([PAMS](https://doi.org/10.2307/2048733), p. 404), and Juha Heinonen and Stephen Semmes posed the uniform question in 1997. Semmes introduced these surfaces in [Part I](https://doi.org/10.1016/0001-8708(91)90056-D). In [Part II](https://doi.org/10.1016/0001-8708(91)90007-T) he proved homeomorphism to $\mathbb{R}^k$, obtained gradient estimates for parametrizations, established quasisymmetric parametrizability in dimension two and conjectured that bi-Lipschitz parametrizations do not exist in general. He assumed smoothness even at infinity without quantitative dependence ([PAMS 1991](https://doi.org/10.2307/2048733)). His later counterexamples concern a regular quasiplane and a strong $A_\infty$ metric ([Rev. Mat. Iberoam. 1996](https://doi.org/10.4171/RMI/201), Theorems 1.3 and 1.10).

We adapt Christopher J. Bishop's planar Sierpiński-carpet construction and detour lemma ([Contemp. Math. 2007](https://doi.org/10.1090/conm/432/08295)). We use Nicolaas H. Kuiper's corrugation method ([1955](https://doi.org/10.1016/S1385-7258(55)50075-8)) in the Bessel-function form of Conti, De Lellis and Székelyhidi Jr. ([2012](https://doi.org/10.1007/978-3-642-25361-4_5), Lemma 2, equations (1.29)–(1.30) in the [authors' version](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/iso60.pdf#page=10)) and Borrelli, Jabrane, Lazarus and Thibert ([2012](https://doi.org/10.1073/pnas.1118478109)). Tatiana Toro studied surfaces with second fundamental form in $L^2$ ([J. Differential Geom. 1994](https://doi.org/10.4310/jdg/1214454677)) and Reifenberg flatness conditions ([Duke Math. J. 1995](https://doi.org/10.1215/S0012-7094-95-07708-4)). Guy David and Tatiana Toro gave square-function criteria for bi-Lipschitz control ([Mem. Amer. Math. Soc. 2012](https://doi.org/10.1090/S0065-9266-2011-00629-5)). Jessica Merhej obtained containment in bi-Lipschitz images under additional Poincaré and oscillation hypotheses ([Indiana Univ. Math. J. 2017](https://doi.org/10.1512/iumj.2017.66.6161), [Math. Z. 2020](https://doi.org/10.1007/s00209-019-02256-2)).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamChordArcBilipschitz2026,
  author       = {Graham, Peter},
  title        = {{Smooth chord-arc surfaces with small constant need not admit uniform bi-Lipschitz parametrizations}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/chord-arc-bilipschitz-v1/results/chord-arc-bilipschitz}},
  doi          = {10.5281/zenodo.25326959}
}
```
