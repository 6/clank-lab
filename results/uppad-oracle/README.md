# An oracle bound for multitape reductions to Unique-End-of-Line

[![Checks](https://github.com/6/clank-lab/actions/workflows/uppad-oracle.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/uppad-oracle.yml)

In End-of-Line you know where one path starts. Find a path end or another start. If you could solve every puzzle with just one answer, could you solve puzzles with many answers? In 2026 Ghosh, Goldberg and Hollender [asked](https://arxiv.org/abs/2612.13114) whether access through a black box can separate the corresponding classes UPPAD and [PPAD](https://en.wikipedia.org/wiki/PPAD_(complexity)).

We give one black box that defeats every fast randomized reduction in our multitape model, even on puzzles with just three answers. A reduction may consult the unique-answer solver many times, choosing each puzzle after seeing earlier replies. A run counts only if every call has a valid start and exactly one answer and the final answer solves the original puzzle. Other runs can break that promise. Even a hint of polynomial length, chosen after seeing the whole black box and shared across inputs of the same length, cannot give inverse-polynomial success on every input.

[Beame and coauthors](https://doi.org/10.1006/jcss.1998.1575) supplied the deterministic background. [Version 1](https://doi.org/10.5281/zenodo.25888530) bounded the sum of success probabilities on a collection of graph tables. Here a bound on the chance of many successes lets us choose a single oracle before any algorithm or hint. Whether the classes coincide without an oracle remains open.

![The path from s ends at A₀ on both sides. Cutting one arrow of the cycle creates a second path from B₀ to A₁. Double circles mark the solutions.](one-cut.svg)

Checked in Lean from the definitions, for multitape machines with explicit oracle circuits; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25893119](https://doi.org/10.5281/zenodo.25893119)

## Abstract

Ghosh, Goldberg and Hollender ask whether black-box access can separate PPAD and UPPAD, the classes defined by reductions to End-of-Line and Unique-End-of-Line. We study randomized reductions between these problems in a multitape model with explicit oracle circuits and finite probability distributions. We prove in Lean that for one Boolean oracle no polynomial-time reduction in this model achieves inverse-polynomial joint success on every input. The reduction can share a polynomial-length hint across inputs of the same length and choose each call using earlier replies. A run succeeds exactly when it solves the input and each call has a valid start and receives the unique solution of its target. The start must list itself as predecessor and another vertex as successor. Other runs may violate these conditions.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder

```sh
cd lean
lake exe cache get
lake build
```

Allow a few minutes with two cores plus download time. Start with [the ordinary machine statement](lean/SourceText.lean) and the [quantitative bound](lean/Fixed.lean). The [Lean notes](lean/README.md) list the modules. The paper explains in words how the class definitions and other standard machine conventions apply. The proof uses one explicit encoding and finite probability distributions.

## Credits

Abheek Ghosh, Paul W. Goldberg and Alexandros Hollender introduced UPPAD and posed the question. End-of-Line goes back to [Christos H. Papadimitriou](https://doi.org/10.1016/S0022-0000(05)80063-7). Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo and Toniann Pitassi related single-valued search to deciding bits of the answer. Several possible answers on a failed run can disagree on a bit.

Yakov Babichenko and Aviad Rubinstein used a random cut. Mika Göös and Aviad Rubinstein compared two ways to sample broken paths. Fangqi Dong, Qipeng Liu and Kewen Wu obtained advice bounds in a related model. We extend our first version's argument to successive calls and use Lean and Mathlib to check the proof. See [further credits](checks/README.md).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUppadOracle2027,
  author = {Graham, Peter},
  title = {{An oracle bound for multitape reductions to Unique-End-of-Line}},
  year = {2027},
  howpublished = {\url{https://github.com/6/clank-lab/tree/uppad-oracle-v2/results/uppad-oracle}},
  doi = {10.5281/zenodo.25893119}
}
```
