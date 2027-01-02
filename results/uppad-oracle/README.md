# Randomized reductions from End-of-Line to Unique-End-of-Line with shared advice

[![Checks](https://github.com/6/clank-lab/actions/workflows/uppad-oracle.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/uppad-oracle.yml)

In End-of-Line you know where one path starts. You can ask for the predecessor and successor of any vertex. Your task is to find a path end or another start. Can a randomized algorithm turn this into one search with exactly one answer, even if it only has to work occasionally?

Give the algorithm one hint for a whole collection of graphs. Each query reads one row, the predecessor and successor of a vertex, in any graph in the collection, and whoever chooses the hint can see all the graphs first. We show that if the query budget is small enough, there is a collection on which every $h$-bit hint keeps the sum of the success probabilities at most $2(h+1)$. Each graph has three answers.

Success means producing a valid Unique-End-of-Line instance and translating its unique answer back correctly with the same random choices (the random tape). Other tapes may break the promise. For any given sequence of families of row-query advice programs, we pack collections into one row oracle. Each family has a width at least its index in the sequence where the sum bound holds for every hint.

Ghosh, Goldberg and Hollender asked for a black-box separation of UPPAD from [PPAD](https://en.wikipedia.org/wiki/PPAD_(complexity)). We claim no novelty in the deterministic promise-preserving case. In 1998 Beame, Cook, Edmonds, Impagliazzo and Pitassi observed that finding the unique answer to a single-valued total NP search problem is equivalent to deciding its bits. If a random tape produces several answers, they can disagree on a bit. Whether UPPAD equals PPAD without an oracle remains open.

![The path from s ends at A₀ on both sides. Cutting one arrow of the cycle creates a second path from B₀ to A₁. Double circles mark the solutions.](one-cut.svg)

Checked in Lean from the definitions, for reductions modeled as decision trees over oracle rows; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25888530](https://doi.org/10.5281/zenodo.25888530)

The 2 passages headed "Connecting step" in the paper are short linking arguments. Each was checked by a separate AI session that had no part in writing it, not by machine proof. Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; one supporting lemma's wording was not separately compared.

Lean proves the finite bounds of the paper (Theorems 1 and 3 and Proposition 1) and both diagonalizations (Theorems 2 and 4) for reductions given as adaptive decision trees that read rows of an oracle. The paper gives written proofs outside Lean for the limiting ratio after Proposition 1 and both connecting steps. The connecting steps apply Theorems 2 and 4 to entries that recur at arbitrarily large indices. The paper makes no claim about translating polynomial-time oracle machines into this model.

## Abstract

In our randomized reductions from End-of-Line to Unique-End-of-Line, each query reads a row of a graph table giving one vertex's predecessor and successor. A run succeeds if it builds a valid target instance with exactly one solution and translates that solution back to a correct answer for the original graph. Other runs may violate the uniqueness promise. With $p$ queries to build the target, $t$ to evaluate each target pointer and $d$ to translate the answer, put $Q=p+2t+d+1$ and $n=2^b-1$. For fixed random bits, success has probability at most $2Q/n$ on a random table from our distribution with three solutions and $2^{b+1}$ vertices. If $2mQ\le n$, there are $m$ such tables on which the success probabilities over random bits sum to at most $2(h+1)$ for every shared $h$-bit hint, even when the reduction on one input may query the others.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The [Lean statements](lean/Challenge.lean) restate the numbered theorems, lemmas and proposition with the library's definitions and check that each uses only Lean's three standard axioms. With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

Downloading the Mathlib cache takes a few minutes; the build itself takes under a minute on two cores. The [Lean notes](lean/README.md) list the modules and the declarations behind each statement.

## Credits

Abheek Ghosh, Paul W. Goldberg and Alexandros Hollender introduced UPPAD and asked for a black-box separation from PPAD in [The complexity of computing a unique Nash equilibrium](https://arxiv.org/abs/2612.13114). End-of-Line and PPAD go back to [Christos H. Papadimitriou](https://doi.org/10.1016/S0022-0000(05)80063-7). [Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo and Toniann Pitassi](https://doi.org/10.1006/jcss.1998.1575) ruled out polynomial-time Turing reductions of SOURCE.OR.SINK to any type-2 NP ∩ coNP decision problem. See the opening of Section 5 and Lemma 18 on page 17. Their Theorem 20 compares local decision paths on two related graphs, as our proof does.

[Yakov Babichenko and Aviad Rubinstein](https://arxiv.org/abs/1608.06580) cut a random path subject to a bit condition. [Mika Göös and Aviad Rubinstein](https://arxiv.org/abs/1805.06387) sampled the same pair of paths by deletion and by shortcutting, then averaged over two kinds of answers for a selector correct everywhere. Their paths cover every vertex. Our tables can also contain cycles, and the reduction may fail on every graph obtained by restoring the deleted edge.

[Fangqi Dong, Qipeng Liu and Kewen Wu](https://arxiv.org/abs/2405.20281) already imply the same numerical advice bound for algorithms that query across copies and output an answer tested against the selected copy. Here the budget covers local checks given a candidate. The proof handles global uniqueness and correct decoding together, even when both depend on other tables.

[Alon Rosen, Gil Segev and Ido Shahaf](https://eccc.weizmann.ac.il/report/2016/059/) proved an average-case barrier for transfer to unique-TFNP requiring uniqueness for every source oracle and generated index. [Noah Fleming and coauthors](https://arxiv.org/abs/2611.05308) study a potential-line problem with violation outputs under a random oracle. Our oracle is constructed.

For the potential-line class UEOPL of [John Fearnley, Spencer Gordon, Ruta Mehta and Rahul Savani](https://doi.org/10.1016/j.jcss.2020.05.007), [Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere and Ran Tao](https://doi.org/10.1145/3663758) proved an oracle separation from EOPL. [Fedor Kiselev](https://doi.org/10.4230/LIPIcs.CCC.2026.42) gave conditions under which deterministic black-box separations between total search problems, including those from PPAD, extend to randomized ones, and random isolation goes back to [Leslie G. Valiant and Vijay V. Vazirani](https://doi.org/10.1016/0304-3975(86)90135-0). The formal proofs use [Lean](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUppadOracle2026,
  author = {Graham, Peter},
  title = {{Randomized reductions from End-of-Line to Unique-End-of-Line with shared advice}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/uppad-oracle-v1/results/uppad-oracle}},
  doi          = {10.5281/zenodo.25888530}
}
```
