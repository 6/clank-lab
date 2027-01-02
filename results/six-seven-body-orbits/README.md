# Singularities are improbable for the Newtonian six-body problem in dimensions d ≥ 4 and seven-body problem in d ≥ 7

[![Checks](https://github.com/6/clank-lab/actions/workflows/six-seven-body-orbits.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/six-seven-body-orbits.yml)

In the [N-body problem](https://en.wikipedia.org/wiki/N-body_problem), gravity can send bodies infinitely far in finite time. In 1984 [Barry Simon](https://math.caltech.edu/SimonPapers/R27.pdf) asked whether almost every choice of starting positions and velocities gives motion for all time in three dimensions.

Keep the Newtonian $1/r$ potential and give the bodies more directions to move in. Extending [the five-body argument submitted by Toru Tanaka](https://hexagonmath.org/abs/2612.03496v1), we prove that almost every starting state gives collision-free motion for all time for six bodies in four or more dimensions and for seven bodies in seven or more dimensions. The masses can be any positive numbers.

![Schematic projection of one possible six-body encounter. One body swings away from a bound pair. Arrows show the direction of motion.](dimensions.svg)

In this example, open circles mark only the three bodies at the close encounter. Filled dots show all six bodies a little later.

For almost every starting state, motion continues for all time. Bodies can still move arbitrarily far apart as time goes on.

Written proof, with supporting lemmas checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25893071](https://doi.org/10.5281/zenodo.25893071)

## Abstract

For six bodies in $d\ge4$ and seven in $d\ge7$ with the Newtonian $1/r$ potential in $\mathbb{R}^d$ and arbitrary fixed positive masses, we prove that Lebesgue almost every choice of initial positions and velocities gives collision-free motion for all time.
Barry Simon asked the corresponding question in three dimensions, which we do not treat.
If OpenAI's report of finite-time escape on sets of positive volume in dimensions two and three is correct, four is the least dimension among $d\ge2$ with global motion almost everywhere for six bodies.
Extending the argument in the five-body preprint submitted by Toru Tanaka, we bound the gain in binding energy of a pair during a close triple encounter.
We give a written proof throughout, and Lean independently proves both conclusions for $d\ge10$.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

What was checked?

Steps thm:main, lem:binding, lem:flight, lem:visits, prop:seven-high are proved by hand in the paper and are not machine-checked. Apart from those steps, every lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. Some supporting lemmas' wording was not separately compared.

Section 3 proves Theorem 1. For six bodies in four and five dimensions and seven in dimension seven, start with the volume estimates in Appendix A. The departure estimate in Lemma 3 (C) controls fast ejections in Lemma 4 (D). Those visit bounds enter Lemma 2 (B) on binding between visits. Section 3 combines the three. For six bodies, Appendix E counts arrivals in dimensions six through nine and Section 3 uses angular momentum from dimension ten.

Proposition 15 in Appendix G gives the separate written proof for seven bodies in dimensions eight and above. It extends the departure, visit and binding estimates in dimensions eight through eleven. From dimension twelve it uses the rank of angular momentum. For seven bodies in dimensions eight and nine this written proof is the only one in the bundle.

Appendix F states ten [Lean results](lean/Challenge.lean). Lean proves global existence for six bodies in dimensions ten and above. The conditional reduction covers six bodies in dimensions four and above and seven bodies only in dimension seven. It assumes that visits can be scheduled, that the binding count admits continuous replacements with small variation, that the crossing charges have a small sum, and that the exceptional set for six bodies in dimensions six through nine has measure zero.

The other eight results cover a Jacobi kinetic energy identity, the gain bound for one visit, two tidal bounds and four inequalities for exponents. Lean checks the two power inequalities from Appendix E under their stated hypotheses. The proof of nullity for six bodies in dimensions six through nine and the averaging argument in Appendix B.1 remain hand proofs.

Appendix I proves the first and third premises separately for six bodies in dimensions four and five and seven in dimension seven. Lean proves that [a schedule exists](lean/Flight/EndLaws.lean) and bounds [crossing charges](lean/Main/Crossings.lean) for every qualifying schedule. The second and fourth premises remain open in Lean.

The [departure bound](lean/Flight/EndLaws.lean) in Appendix I allows every closest-pair tie and a regular orbit up to an open endpoint. The sum of exceptional volumes over dyadic scales tends to zero for the full speed window. This statement leaves the hand proof of Lemma 3 in place.

For seven bodies from dimension ten, [Lemma 16 in Appendix H](lean/Main/SevenGlobal.lean) proves global existence in Lean independently of the four premises. In dimensions ten and eleven it uses angular momentum to rule out two stopping events. From dimension twelve, Lean also proves a positive lower bound on all pair distances for all time for almost every initial state. The bound can depend on that state. The [audit](lean/Main/SevenAudit.lean) spells out the equations, the measure and both directions of time.

To build the [Lean project](lean/) from this folder with elan, run the following commands. Allow several minutes for the first download and build. The package pins Lean and Mathlib and includes the modules it uses from the five-body project. The build checks fourteen axiom reports in Challenge and seventeen in SevenAudit against propositional extensionality, classical choice and quotient soundness.

```sh
cd lean
lake exe cache get
lake build
```

To rebuild the paper and check the cross-references, run the following from this folder with TeX Live and latexmk. It takes a few seconds. This checks typesetting only.

```sh
cd paper
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

## Credits

[Zhihong Xia](https://doi.org/10.2307/2946572) constructed five-body orbits with a noncollision singularity in three dimensions (Theorem 1.2). [Barry Simon](https://math.caltech.edu/SimonPapers/R27.pdf) posed Problem 1A in three dimensions. [Donald Saari](https://doi.org/10.1016/0022-0396(77)90100-0) proved global motion almost everywhere for four bodies. A [preprint submitted by Toru Tanaka](https://hexagonmath.org/abs/2612.03496v1) proves it for five. We adapt its stopping rule and the volume estimates of [Graham’s five-body paper](https://hexagonmath.org/abs/2701.00924v1) (Lemma 2 and the proof of Theorem 1). Its Theorem 1 already gives the six-body conclusion from dimension ten and the seven-body conclusion from dimension twenty. [V. R. Alagappan, item 13](https://doi.org/10.5281/zenodo.25656476) announced a rank bound covering six bodies from dimension ten and seven from dimension twelve, without giving a proof. In high dimensions we use the rank argument of [Albouy and Dullin](https://doi.org/10.3934/jgm.2020012).

For six bodies in three dimensions, [Bo Cowgill](https://github.com/bocowgill/newtonian-six-body-encounters/tree/1da199e966e170256bd6ae3da49761a2ddc4b14f) proves nullity under scaled speed, separation and flight conditions for two-sided encounters at arbitrarily large speed scales and for [two successive arrivals](https://github.com/bocowgill/newtonian-six-body-same-side-arrivals/tree/6291bea11e28c91d33e4f544adc678b08027d329) at distinct targets with speed scale and scaled length jointly unbounded. An [OpenAI preprint](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026) reports global motion almost everywhere for up to five bodies and positive-volume finite-time escapes for six or more bodies in two and three dimensions. [Jingzhi Chen](https://doi.org/10.5281/zenodo.25856883) proves that, for each direction of time separately, finite-time escapes and superhyperbolic motions together have empty interior. An [AI-generated preprint sponsored by Ashish Bora](https://hexagonmath.org/pdf/2701.00513v1) models traveling-binary flux under a scaling assumption that includes six bodies in four dimensions.

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamSixSevenBodyOrbits2026,
  author       = {Graham, Peter},
  title        = {{Singularities are improbable for the Newtonian six-body problem in dimensions d ≥ 4 and seven-body problem in d ≥ 7}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/six-seven-body-orbits-v4/results/six-seven-body-orbits}},
  doi          = {10.5281/zenodo.25893071}
}
```
