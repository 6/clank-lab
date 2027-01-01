# Singularities are improbable for five Newtonian bodies in dimensions four to seven

[![Checks](https://github.com/6/clank-lab/actions/workflows/global-n-body-orbits.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/global-n-body-orbits.yml)

In the [N-body problem](https://en.wikipedia.org/wiki/N-body_problem), a collision can end the motion in finite time. Even without a collision, bodies can fly infinitely far in finite time. In [Problem 1A (1984)](https://math.caltech.edu/SimonPapers/R27.pdf#page=2), Barry Simon asked for a proof that the starting positions and velocities leading to either outcome, called a singularity, occupy zero volume for Newtonian motion in three dimensions. Singularities are then called improbable.
In a [2022 talk abstract](https://www.rism.it/images/2022/06/BookletDAIVII.pdf#page=6), Manuel Quaschner described the question about escape without collision as settled for four bodies in dimensions two and above and open for more than four.

The [preprint submitted by Toru Tanaka](https://hexagonmath.org/abs/2612.03496v1) gives an AI-generated proof of the five-body case in three dimensions, checked in Lean. We answer the same question for five bodies in dimensions four through seven, keeping the inverse-distance potential. For any positive masses, almost every starting state gives a collision-free orbit for all time, past and future.

Theorem 1 gives a test for four or more bodies in dimension at least two. It applies to powers of inverse distance between zero and two when all three exponents in the theorem are negative. In three dimensions Corollary 1 gives powers below 10/11 for five bodies and below 10/17 for six. These are sufficient conditions. The test alone gives no conclusion outside those ranges.

![Each line shows powers covered by the proof. Open circles exclude the endpoints. The axis ends at the solid dot at one. The five-body range in dimensions four through seven includes one and continues beyond it.](ranges.svg)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25876099](https://doi.org/10.5281/zenodo.25876099)

## Abstract

In 1984, Barry Simon asked for a proof that almost every orbit of bodies with the Newtonian $1/r$ potential in $\mathbb{R}^d$ lasts for all time when $d=3$.
A preprint submitted by Toru Tanaka proves this for five bodies. We prove the analogue in dimensions four through seven for five bodies of any positive masses.
More generally, for four or more bodies in dimension at least two with potential $1/r^\alpha$ and $0<\alpha<2$, we give an explicit sufficient condition for almost every orbit to be collision-free for all time.
We adapt the preprint's analysis of close encounters and extend its volume bound at nearly fixed angular momentum from two relative position vectors in three dimensions to any number of vectors in dimension two or higher.
The proof assistant Lean checks all three numbered statements, including the title result.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

What was checked?

Lean checks all three numbered statements in the paper. Theorem 1 (`NBody.almost_every_motion_global`) gives the general test and Lemma 2 (`NBody.volume_bound`) gives the volume estimate. [Corollary 1](lean/NBody/Corollary.lean) (`NBody.corollary_one`) proves all four applications of the test, including the title result for five Newtonian bodies in dimensions four through seven.

Every theorem, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; the supporting lemmas' wording was not separately compared.

Sections 2 through 4 prove Theorem 1. Section 3 proves Lemma 2. The Python script substitutes the three distance scales into the bound in Section 4 using exact fractions. It checks the numbers in the figure and the three-dimensional Newtonian comparison. It takes the bound as given.

With [elan](https://github.com/leanprover/elan) installed, build the Lean proof from this folder. After Mathlib is downloaded this takes a few minutes. The [Lean notes](lean/README.md) match the formal statements to the paper.

```sh
cd lean
lake exe cache get
lake build
```

Run the arithmetic check with Python 3.8 or later. It takes under a second.

```sh
python3 -I checks/ranges.py
```

To rebuild the PDF and check the references with TeX Live and latexmk, allow a few seconds.

```sh
cd paper
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

## Credits

[Barry Simon](https://math.caltech.edu/SimonPapers/R27.pdf) posed Problem 1A. We follow the [preprint submitted by Toru Tanaka](https://hexagonmath.org/abs/2612.03496v1) in tracking close encounters and counting the time spent in them. Equation (4) adapts the method of Propositions 5.1 and 5.2 for grouping tight pairs and counting over dyadic shells. Lemma 2 extends the angular momentum volume bound of Lemma 4.1(i) from two relative position vectors in three dimensions to any number in dimension two or higher. Equation (2) adapts Lemma 4.2(i) to other powers and dimensions. We assume a stronger pointwise bound on the pair momentum, even in the three-dimensional Newtonian case. More than half of our Lean files adapt the Lean proof maintained by Toru Tanaka in [truth-mines](https://github.com/tomato414941/truth-mines/tree/9f9652c82d9f9f5f19ca53dad8251969f47bb5d0/TruthMines/FiveBody), used under the MIT license. [OpenAI](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf) gives a density estimate in Lemma 2.2 that implies the volume bound for two or more vectors in dimensions two and three with radii in decreasing order. The preprint reports a sharp Newtonian threshold of six bodies for positive-volume escape there.

Donald Saari proved that Newtonian collisions have measure zero ([1971](https://doi.org/10.1090/S0002-9947-1971-0295648-8), [erratum](https://doi.org/10.2307/1996191), [1973](https://doi.org/10.1090/S0002-9947-1973-0321386-0)) and treated [four bodies](https://doi.org/10.1016/0022-0396(77)90100-0). [Fleischer and Knauf](https://doi.org/10.1007/s00205-019-01406-4) extended the collision result. For four-body noncollision singularities, Stefan Fleischer treated other powers in a 2018 dissertation. [Andreas Knauf](https://doi.org/10.1098/rsta.2017.0426) treated dimensions three and above in work on asymptotic velocity. [Manuel Quaschner](https://arxiv.org/abs/2609.00876) studied subsystems and proved a null-set result for [escapes of Xia type](https://doi.org/10.4064/dm231110-23-1) under a mass restriction. [Albouy and Dullin](https://doi.org/10.3934/jgm.2020012) give five bodies in dimension eight as an example of collision avoidance.

Corollary 1 recovers the known four-body Newtonian result and covers five Newtonian bodies in every dimension from four up. In December 2026, [V. R. Alagappan, item 13](https://doi.org/10.5281/zenodo.25656476) announced almost sure global existence for N Newtonian bodies in dimensions at least 2N − 2. This includes five bodies in dimensions eight and above and four in dimensions six and above. The announcement gives no proof.

For six Newtonian bodies in three dimensions, Bo Cowgill proved two null-set results. Both fix a time horizon and uniform regularity bounds on compact sets of collision-free initial states. The first requires [isolated triple encounters](https://github.com/bocowgill/newtonian-six-body-encounters/tree/1da199e966e170256bd6ae3da49761a2ddc4b14f) at arbitrarily large speed scales, with uniform isolation, endpoint contact and nondegenerate elliptic binaries on both sides. The second requires [two successive arrivals](https://github.com/bocowgill/newtonian-six-body-same-side-arrivals/tree/6291bea11e28c91d33e4f544adc678b08027d329) in forward time under uniform binary regularity conditions. The itinerary may vary with the scales. For every threshold the same orbit must realize both flights with the speed scale and the scaled flight-time parameter simultaneously above that threshold.

Two concurrent AI-generated preprints sponsored by Ashish Bora report almost-everywhere global motion in centered phase space. For five bodies in three dimensions, [Hexagon 2701.00617v1, Theorem 1.1](https://hexagonmath.org/pdf/2701.00617v1#page=3) covers positive powers below a threshold of about 1.01693. This range strictly contains the one below 10/11 in Corollary 1. For four bodies, [Hexagon 2701.00560v1, Theorem 1.1](https://hexagonmath.org/pdf/2701.00560v1#page=3) covers positive powers below 6/5 in dimension two and below 4/3 in dimension three.

In concurrent work, [Jingzhi Chen](https://doi.org/10.5281/zenodo.25856883) proved that the set of initial states leading to finite-time Newtonian escape in a fixed time direction has empty interior.

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamGlobalNBodyOrbits2027,
  author       = {Graham, Peter},
  title        = {{Singularities are improbable for five Newtonian bodies in dimensions four to seven}},
  year         = {2027},
  howpublished = {\url{https://github.com/6/clank-lab/tree/global-n-body-orbits-v2/results/global-n-body-orbits}},
  doi          = {10.5281/zenodo.25876099}
}
```
