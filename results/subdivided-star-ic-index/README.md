# The IC-index of the once-subdivided star

[![Checks](https://github.com/6/clank-lab/actions/workflows/subdivided-star-ic-index.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/subdivided-star-ic-index.yml)

Put a positive whole number on every point of a finite connected network so that each number from 1 up to the total is the sum over some connected piece of it. How large can the total be? This is a [graph](https://en.wikipedia.org/wiki/Graph_theory) version of the [postage stamp problem](https://en.wikipedia.org/wiki/Postage_stamp_problem), and the largest total is called the IC-index of the graph. Take a [star](https://en.wikipedia.org/wiki/Star_(graph_theory)) with $n$ arms and put one extra point in the middle of every arm. Ebrahim Salehi, Sin-Min Lee and Mahdad Khatirinejad found labels with total $3^n+3$ and conjectured in 2005 that no larger total is possible when $n\ge 4$. We prove their conjecture.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25697037](https://doi.org/10.5281/zenodo.25697037)

Lean proves the whole theorem, for connected subgraphs of the graph itself, and its kernel evaluates the two finite searches in the proof. The comparison of the Lean definitions with those of the 2005 paper is not checked by Lean.

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

## Abstract

In 2005 Ebrahim Salehi, Sin-Min Lee and Mahdad Khatirinejad conjectured that for every $n\ge 4$ the star with $n$ edges, each subdivided once, has IC-index $3^n+3$. They proved the lower bound, and we prove equality. An IC-coloring of a finite connected graph labels the vertices with positive integers so that every integer from $1$ to the sum $S$ of all labels is the sum of the labels on some connected subgraph, and the IC-index is the largest possible $S$. For $n\ge 6$ we show that in any IC-coloring with a larger sum, all but two of the $n$ two-edge arms would have equal labels on their two non-center vertices, namely $1$ on one arm, $3$ on the next, and so on up to $3^{n-3}$. The other two arms could not then bring the sum above $3^n+3$. An exhaustive search settles $n=4$ and $n=5$, and the full theorem is checked in Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization, the review and the text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan), then run the following commands from this folder. Allow several minutes for the Mathlib download. The build takes about half an hour on two cores and needs about 4 GB of memory for each core in use.

```sh
cd lean
lake exe cache get
lake build
```

The build also checks the statement, small examples of the definitions and the axioms. The definitions and the statement are in [Challenge.lean](lean/Challenge.lean), and the [Lean notes](lean/README.md) describe the other files.

## Credits

Salehi, Lee and Khatirinejad posed the conjecture and proved the lower bound with the labels that our proof also uses. Stephen Penrice had studied the same question for other graphs in 1995. Baogen Xu stated a lower bound for subdivisions of stars with at least two edges in 2006, and Jianfeng Chen improved lower bounds for such graphs in 2012. Zhenying Jiang and Ligong Wang determined the IC-index of a related family of trees of diameter four in 2017. Joseph Gallian's survey of graph labeling lists the conjecture.

The upper bound is new here. It counts how many sums are lost when two connected subgraphs have equal or nearly equal sums, and uses this to fix the labels one arm at a time. The formal proof uses Lean and its library Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSubdividedStarIcIndex2026,
  author       = {Graham, Peter},
  title        = {{The IC-index of the once-subdivided star}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/subdivided-star-ic-index-v1/results/subdivided-star-ic-index}},
  doi          = {10.5281/zenodo.25697037}
}
```
