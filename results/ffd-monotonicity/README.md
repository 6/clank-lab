# A counterexample to Huang and Segal-Halevi's monotonicity conjecture for First Fit Decreasing

[![Checks](https://github.com/6/clank-lab/actions/workflows/ffd-monotonicity.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/ffd-monotonicity.yml)

[First Fit Decreasing](https://en.wikipedia.org/wiki/First-fit-decreasing_bin_packing) is a simple rule for [packing items into a fixed number of bins](https://mathworld.wolfram.com/Bin-PackingProblem.html): fill one bin at a time, always adding the largest remaining item that still fits. Making every bin a little larger can, oddly, make it leave an item out. Coffman, Garey and Johnson showed this in [1978](https://doi.org/10.1137/0207001). Xin Huang and Erel Segal-Halevi, who study the rule because it helps [divide chores fairly](https://en.wikipedia.org/wiki/Maximin_share), conjectured in [their 2023 paper](https://arxiv.org/abs/2302.04581v4) a property that rules this out once the bins are at least $8/7$ of the smallest bin size that admits a packing. We show that it still happens. With 40 items and 14 bins, the smallest size into which the items can be packed is 8792. The rule packs everything in bins of size 10048, which is exactly $8/7$ of that, and leaves an item out in bins of size 10073.

So both forms of monotonicity that they defined fail for 14 bins at $8/7$. The example does not show that the chore-division algorithm that motivated the conjecture fails.

Written proof; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25729426](https://doi.org/10.5281/zenodo.25729426)

## Abstract

First Fit Decreasing fills a fixed number of bins one at a time, giving each bin every remaining item that still fits, from largest to smallest. It can pack all the items at one bin capacity and leave some out at a larger one. Huang and Segal-Halevi conjectured a monotonicity property that rules this out, for the algorithm and for a wider class of packings, once the capacity is at least $8/7$ of the optimum, the smallest capacity that admits a packing. This was a step toward dividing chores in polynomial time so that everyone does at most $13/11$ of their fair (maximin) share. We disprove the conjecture with 40 items of positive integer size and 14 bins: the algorithm packs all of them at exactly $8/7$ of the optimum and leaves one out at $1439/1256$ of it. So even their weaker property, which concerns only the algorithm's own packings, fails. The proof is a short hand calculation, and two independent programs confirm it.

This work has not yet been reviewed by experts. The proofs, computations, code and text, and the literature searches and reviews, were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The proof can be followed by hand from one table in the paper. Two separate programs also check the example from [a file](data/witness.txt) that lists the items and the packings. With Python 3.9 or later and no other packages, from this folder:

```sh
sh checks/check.sh
```

It takes under a second and ends with `PASS: 3 of 3 checks`. The [checker documentation](checks/README.md) describes the file, what each program establishes and what lies outside them.

Every theorem and corollary of our own is checked by exact certificates verified by sh checks/check.sh in the build job; none is proved in Lean. An independent AI reader compared the main results' wording with their certificates.

## Credits

The question, the definitions and the lemma that relates the two forms of monotonicity are from Xin Huang and Erel Segal-Halevi's [A reduction from chores allocation to job scheduling](https://arxiv.org/abs/2302.04581v4), which also proves monotonicity, for positive costs, for two bins and, from $10/9$ on, for three. The example was developed from an instance with 12 machines that Donald Friesen and Michael Langston used in their [evaluation of a MULTIFIT-based scheduling algorithm](https://doi.org/10.1016/0196-6774(86)90037-4), in the form written out by [Matteo Fischetti](https://doi.org/10.5281/zenodo.25508660).

An AI-generated counterexample that uses a chore of cost zero was posted earlier by [Rad Niazadeh and coauthors](https://github.com/AI-in-Math-OR/open-problems-in-or); the example here has positive costs only and also refutes the weaker form of monotonicity. The checkers are plain Python with integer arithmetic. Exact references are in [Further credits](checks/README.md#further-credits).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamFfdMonotonicity2026,
  author = {Graham, Peter},
  title = {{A counterexample to Huang and Segal-Halevi's monotonicity conjecture for First Fit Decreasing}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/ffd-monotonicity-v2/results/ffd-monotonicity}},
  doi          = {10.5281/zenodo.25729426}
}
```
