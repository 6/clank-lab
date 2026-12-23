# The best randomized ratio for scheduling equal-length intervals online is below 2

[![Checks](https://github.com/6/clank-lab/actions/workflows/equal-length-intervals.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/equal-length-intervals.yml)

Jobs of equal length and different values arrive one by one at a single machine. This is a form of [interval scheduling](https://en.wikipedia.org/wiki/Interval_scheduling). Each job must start on arrival or is lost. The machine may drop a running job for a new one, but a dropped job earns nothing. How much of the best possible total can an [online algorithm](https://en.wikipedia.org/wiki/Online_algorithm) that flips coins be sure to earn on average, without knowing which jobs will come? Stanley Fung, Chung Keung Poon and Feifeng Zheng showed in [2008](https://doi.org/10.1007/978-3-540-93980-1_5) that one coin flip is enough for half of it, and conjectured in [2012](https://arxiv.org/abs/1204.2933) that nothing better is possible. We show that this is false for jobs of equal length: more random choices guarantee at least 52.2%. Leah Epstein and Asaf Levin had shown that no algorithm can guarantee more than about 59.1%, and we lower this limit by a tiny amount. The best possible share remains unknown.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25579781](https://doi.org/10.5281/zenodo.25579781)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements; the supporting lemmas' wording, and claims in the text that rest only on them, were not separately compared.

## Abstract

Intervals of equal length and arbitrary weights are released online on one machine. The machine must start each at its release or lose it, and may abort a running interval, which then earns nothing. Stanley Fung, Chung Keung Poon and Feifeng Zheng gave a randomized algorithm that earns in expectation at least half of the optimal weight, and conjectured that the ratio 2 is best possible. We refute the conjecture for equal lengths with a randomized algorithm of competitive ratio at most $29258/15279<1.915$; the best ratio remains unknown. We also raise the lower bound $1+\ln2$ of Leah Epstein and Asaf Levin by $10^{-6}$, which only shows that it is not tight, and approximate the best ratio, with a known error, by explicit finite linear programs, which we have not solved. All these results are checked in Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 8 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proofs, the statements and the axioms they use. [lean/README.md](lean/README.md) explains how the statements match the paper.

## Credits

Stanley Fung, Chung Keung Poon and Feifeng Zheng posed the conjecture. Our algorithm uses their division of time into unit slots and mixes their algorithm with a new one. They also proved that no random choice between two deterministic algorithms, even with unequal probabilities, has a ratio below 2. Their conjecture covers other classes of intervals too, and we say nothing about those. Our lower bound starts from the kind of input that Leah Epstein and Asaf Levin used for the bound $1+\ln2$.

The linear programs follow the competitive-ratio approximation schemes of Elisabeth Lübbecke, Olaf Maurer, Nicole Megow and Andreas Wiese, who built them for other scheduling problems, with and without randomization. Tobias Mömke gave one for the $k$-server problem in fixed finite metrics. Carsten Lund and Nick Reingold had used linear programs to bound the best randomized ratios of a variety of online problems. The proofs are written in Lean with Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamEqualLengthIntervals2026,
  author = {Graham, Peter},
  title = {{The best randomized ratio for scheduling equal-length intervals online is below 2}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/equal-length-intervals-v1/results/equal-length-intervals}},
  doi          = {10.5281/zenodo.25579781}
}
```
