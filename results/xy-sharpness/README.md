# Sharpness for the XY model in dimensions five and higher

[![Checks](https://github.com/6/clank-lab/actions/workflows/xy-sharpness.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/xy-sharpness.yml)

In the [XY model](https://en.wikipedia.org/wiki/Classical_XY_model), each lattice site carries a compass needle. Neighboring needles tend to align. As the system warms, could it lose its magnetization while distant needles still influence one another over long distances? Hugo Duminil-Copin recorded this question in lectures in 2017. In five or more dimensions we show that above the temperature where magnetization disappears, correlations decay exponentially with distance. We use the walk expansion of Brydges, Fröhlich and Spencer and the infrared bound of Fröhlich, Simon and Spencer.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25300748](https://doi.org/10.5281/zenodo.25300748)

## Abstract

For the nearest-neighbor XY model on $\mathbb{Z}^d$ with $d\ge5$, we prove exponential decay of two-point correlations at every inverse temperature below the onset of spontaneous magnetization, answering Duminil-Copin's sharpness question in these dimensions: the exponential-decay and magnetization thresholds coincide, there is no intermediate phase, and the decay rate is explicit. Using the Brydges–Fröhlich–Spencer random-walk representation in the direct XY form of Lammers, we compare each walk's weight across two temperatures. By the Fröhlich–Simon–Spencer infrared bound and a lattice Green's function estimate, each visit to a site costs at most $3/5$ in the logarithmic derivative of the weight, while each step contributes one. The needed lattice Green's function partial sums are computed exactly by two independent methods, and their tails and the conditional comparison argument are verified in Lean.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install Python 3 and [Lean through elan](https://lean-lang.org/install/). From this folder run

```sh
python3 -B checks/replay.py
cd lean
lake exe cache get
lake build
```

Allow a few seconds for Python and several minutes for the first Lean build, including downloads. The [numerical checks](checks/README.md) use the standard library. The [Lean statements](lean/Challenge.lean) cover the analytic tails and a conditional inequality. The spin estimates and the passage to infinite volume are proved in the paper.

## Credits

Hugo Duminil-Copin formulated the sharpness question for plane rotators. Vincent Rivasseau extended the Simon–Lieb inequality to plane rotators, giving exponential decay below the susceptibility threshold. Lucas D’Alimonte and Piet Lammers recorded the open problem in 2026. David Brydges, Jürg Fröhlich and Thomas Spencer developed the random walk representation. We use a form of the walk expansion described by Lammers. Fröhlich explained how the absence of long-range order lets one use the infrared bound of Fröhlich, Barry Simon and Spencer at small frequencies.

Jean Ginibre’s inequalities control how correlations respond when a site is weakened. The argument here averages that change over visits to a completed walk. Hugo Duminil-Copin, Aman Markar, Romain Panis and Gordon Slade obtained near-critical bounds for spread-out XY interactions using the susceptibility threshold. Here the interactions are between nearest neighbors. See [further credits](checks/README.md) for the scalar precedents and the checking tools.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamXySharpness2026,
  author = {Graham, Peter},
  title = {{Sharpness for the XY model in dimensions five and higher}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/xy-sharpness-v1/results/xy-sharpness}},
  doi          = {10.5281/zenodo.25300748}
}
```
