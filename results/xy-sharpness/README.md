# Sharpness for the XY model in dimensions five and higher

[![Checks](https://github.com/6/clank-lab/actions/workflows/xy-sharpness.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/xy-sharpness.yml)

In the [XY model](https://en.wikipedia.org/wiki/Classical_XY_model), each lattice site carries a compass needle. Neighboring needles tend to align. As the system warms, could it lose its magnetization while distant needles still influence one another over long distances? Hugo Duminil-Copin recorded this question in lectures in 2017. In five or more dimensions we show that above the temperature where magnetization disappears, correlations decay exponentially with distance. We use the walk expansion of Brydges, Fröhlich and Spencer and the infrared bound of Fröhlich, Simon and Spencer.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25305585](https://doi.org/10.5281/zenodo.25305585)

## Abstract

For the nearest-neighbor XY model on $\mathbb{Z}^d$ with $d\ge5$, we prove exponential decay of two-point correlations at every inverse temperature below the onset of spontaneous magnetization, with an explicit decay rate. Thus the exponential-decay and magnetization thresholds coincide (sharpness of the phase transition), answering for the XY model in these dimensions the sharpness part of the question that Duminil-Copin records as open for continuous-spin $O(n)$ models. Using the Brydges–Fröhlich–Spencer random-walk representation in Lammers's direct XY form, we compare each walk's weight across two inverse temperatures. By the Fröhlich–Simon–Spencer infrared bound and a lattice Green's function estimate, each step of an $n$-step walk contributes one to the derivative of its log weight with respect to $\log\beta$, while each of its $n+1$ visits costs on average at most $3/5$; integrating in $\log\beta$ therefore gives a factor exponentially small in the walk length. Exact rational computations by two independent methods bound the finite partial sums of the dimension-five return-probability series, and Lean verifies their infinite tails together with the deduction of the decay bound from the stated walk and energy estimates.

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

Duminil-Copin's 2017 lectures record the sharpness question as open for continuous spins in $d \ge 3$. Vincent Rivasseau extended the Simon–Lieb inequality to plane rotators, giving exponential decay below the susceptibility threshold. Lucas D’Alimonte and Piet Lammers recorded the open problem in 2026. David Brydges, Jürg Fröhlich and Thomas Spencer developed the random walk representation. We use a form of the walk expansion described by Lammers. Fröhlich explained how the absence of long-range order lets one use the infrared bound of Fröhlich, Barry Simon and Spencer at small frequencies.

Jean Ginibre’s inequalities control how correlations respond when a site is weakened. The argument here averages that change over visits to a completed walk. Hugo Duminil-Copin, Aman Markar, Romain Panis and Gordon Slade obtained near-critical bounds for spread-out XY interactions using the susceptibility threshold. Here the interactions are between nearest neighbors. See [further credits](checks/README.md) for the scalar precedents and the checking tools.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamXySharpness2026,
  author = {Graham, Peter},
  title = {{Sharpness for the XY model in dimensions five and higher}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/xy-sharpness-v2/results/xy-sharpness}},
  doi          = {10.5281/zenodo.25305585}
}
```
