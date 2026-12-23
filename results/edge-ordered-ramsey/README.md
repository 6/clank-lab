# Edge-ordered Ramsey numbers of degenerate graphs

[![Checks](https://github.com/6/clank-lab/actions/workflows/edge-ordered-ramsey.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/edge-ordered-ramsey.yml)

[Ramsey's theorem](https://en.wikipedia.org/wiki/Ramsey%27s_theorem) says that a large enough network whose links are colored red or blue contains any given small network in a single color. Now number the links of both networks, and ask that the copy also has its links in the right order. We may choose the big network and its numbering, but not the colors. How large must it be? For sparse networks, Jacob Fox and Ray Li conjectured in [2019](https://arxiv.org/abs/1906.08234) that a fairly small one is enough: if the small network has $n$ points and is $d$-[degenerate](https://en.wikipedia.org/wiki/Degeneracy_(graph_theory)), meaning that every part of it has a point with at most $d$ links inside that part, then $n^{Cd}$ points suffice, with the same constant $C$ in all cases. We prove the conjecture. Fox and Li had proved a bound with an exponent of order $d^3\log d$. We also find, up to the constant in the exponent, how large one network must be to serve all networks on $n$ points at once.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25579668](https://doi.org/10.5281/zenodo.25579668)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements.

## Abstract

The edge-ordered Ramsey number of a graph $H$ with a linear order on its edges is the least $N$ for which some edge-ordered graph on $N$ vertices contains, in every coloring of its edges with two colors, a copy of $H$ in one color with its edges in the prescribed order. We prove that this number is at most $n^{Cd}$ for every edge-ordered $d$-degenerate graph on $n$ vertices, where $C$ is an absolute constant. This was conjectured by Jacob Fox and Ray Li, who proved a bound whose exponent grows like $d^3\log d$. A single edge-ordered complete graph works for all such graphs and all orders of their edges. With $d=n$ this gives one graph with $2^{O(n\log n)}$ vertices for all edge-ordered graphs on $n$ vertices. By a count of Fox and Li this is the right order in the exponent. They had such a bound for graphs of bounded chromatic number. The order comes from a random tree of nested vertex sets, and copies are built by choosing one vertex at a time so that an explicit potential stays small. The results are checked in Lean.

This work has not yet been reviewed by experts. The proofs, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 5 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proof, the statements and the axioms they use. [lean/README.md](lean/README.md) explains how the statements match the paper. [checks/README.md](checks/README.md) has the constants and further reading.

Theorems 1 and 2, the paper's only numbered statements, are proved in Lean, with no cited theorem assumed. Section 2 of the paper is an outline of that proof, not a full written proof. Lean does not check the paper's statements about earlier work.

## Credits

Martin Balko and Máté Vizer introduced edge-ordered Ramsey numbers and proved that they always exist. Jacob Fox and Ray Li posed the conjecture, which Balko's survey states again, and proved a polynomial bound for each fixed $d$. They also introduced Ramsey universal graphs, single graphs that serve a whole family, and found the right order in the exponent for graphs of bounded chromatic number. The lower bound in Theorem 2 is their count, proved again in Lean. How large the number can be for one edge-ordered complete graph is a question of theirs and of Balko and Vizer, and it stays open.

Like Fox and Li, we split vertex sets again and again along pairs with few edges of one color. Sharing the degree among these sets comes from David Conlon, Fox and Benny Sudakov, and a product inequality that picks the color is similar to one of Fox and Sudakov. The main new step is the host, whose vertex sets shrink together with the intervals of the order. We know of no earlier use of such a host. Two smaller changes go with it: a vertex gets its set only when it is placed, and cheap cuts are discarded when a much sparser one appears below them. One step uses a cut decomposition of matrices as in the work of Alan Frieze and Ravi Kannan, and another the minimax theorem from Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamEdgeOrderedRamsey2026,
  author = {Graham, Peter},
  title = {{Edge-ordered Ramsey numbers of degenerate graphs}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/edge-ordered-ramsey-v1/results/edge-ordered-ramsey}},
  doi          = {10.5281/zenodo.25579668}
}
```
