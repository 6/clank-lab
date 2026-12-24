# Divisorial gonality of the hypercube

[![Checks](https://github.com/6/clank-lab/actions/workflows/hypercube-gonality.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/hypercube-gonality.yml)

In the [chip-firing game](https://en.wikipedia.org/wiki/Chip-firing_game) on a finite connected graph, chips sit on vertices and a move fires a set of vertices together, each sending one chip along every edge leaving the set, with no vertex going into debt. The divisorial gonality of a graph is the fewest chips that can be placed so that every vertex can be reached by such subset-firing moves. For example, on the square $Q_2$ with one chip on each of two opposite corners, no single vertex can fire without going into debt, whereas firing the three-vertex set consisting of those two opposite corners together with one empty corner sends one chip from each occupied corner to the fourth corner with no vertex going into debt. On the $n$-dimensional hypercube $Q_n$, placing one chip on every vertex of one bipartition class gives $2^{n-1}$ chips that can reach any vertex. Josse van Dobben de Bruyn conjectured the grid formula $\mathrm{gon}(G) = |G| / \max_i m_i$ in his [2012 bachelor's thesis](https://web.archive.org/web/2020id_/https://www.math.leidenuniv.nl/scripties/BachvanDobbendeBruyn.pdf) (Conjecture 4.6, p. 21; the case with all sides equal to $2$ is $Q_n$), and Josse van Dobben de Bruyn and Dion Gijswijt repeated the cube case in [2014](https://arxiv.org/abs/1407.7055) (published [2020](https://doi.org/10.5802/alco.124)); it was previously proved in the refereed literature for $n \le 5$. We prove that the divisorial gonality of $Q_n$ is $2^{n-1}$ for every integer $n \ge 1$, settling the case with all sides equal to $2$ (the two-dimensional case and some higher-dimensional cases are known; we do not treat larger side lengths).

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25612772](https://doi.org/10.5281/zenodo.25612772)

Every statement of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. The supporting lemmas' wording was not separately compared. No independent AI reader checked the wording of Theorem 1 or the wording of Lemma 3.

One exception: the remark in Section 1 that the scramble number of $Q_n$ is strictly smaller than its gonality for every $n \ge 6$ is not checked in Lean; it combines Theorem 1 with Theorem 3.7 of Cenek et al.

Theorem 1, Lemma 2, and Lemma 3 are proved from the definitions in standalone Lean 4 with no external dependencies (no Mathlib) and no cited theorem assumed. The compiled proof replays from scratch in Lean's kernel (`leanchecker --fresh`) and is accepted by the independent checker `nanoda` 0.4.33. Lean uses the Laplacian definition of linear equivalence; that this agrees with the description by subset-firing moves is van Dobben de Bruyn and Gijswijt (2020, Lemma 2.3) and is not formalized. Lean does not check the paper's statements about earlier work.

## Abstract

The divisorial gonality of a finite connected graph is the fewest chips that can be placed so that every vertex can be reached by moves in which a set of vertices fires together, each sending one chip along every edge leaving the set, with no vertex going into debt. We prove that the divisorial gonality of the $n$-dimensional hypercube $Q_n$ is $2^{n-1}$ for every integer $n \ge 1$, settling the case with all sides equal to $2$ of Josse van Dobben de Bruyn's 2012 grid gonality conjecture (restated for the cube by van Dobben de Bruyn and Dion Gijswijt and previously proved in the refereed literature for $n \le 5$); the two-dimensional case and some higher-dimensional cases are known, and we do not treat larger side lengths. Given any positive-rank divisor of degree less than $2^{n-1}$, an elementary edge-isoperimetric bound on $Q_n$ produces an equivalent divisor at which every empty vertex has Dhar burning closure smaller than $2^{n-2}$. On the other hand, splitting $Q_n$ into two $(n-1)$-dimensional subcubes and applying subgraph monotonicity of burning closures yields by induction an empty vertex whose burning closure has size greater than $3 \cdot 2^{n-2}$, a contradiction. The proof of Theorem 1 is formalized and checked from the definitions in standalone Lean 4.

This work has not yet been reviewed by experts. The proofs, Lean formalization, review and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake build
```

No Mathlib or other external dependencies are needed; the build compiles standalone Lean 4.34.0 in a few seconds and checks the theorem, lemmas, sanity checks, and axiom guards. [Challenge.lean](lean/Challenge.lean) states the results, and [lean/LEAN.md](lean/LEAN.md) documents the declarations and bridge theorems.

## Credits

Josse van Dobben de Bruyn posed the general grid gonality conjecture (Conjecture 4.6, p. 21) in his [2012 Leiden bachelor's thesis](https://web.archive.org/web/2020id_/https://www.math.leidenuniv.nl/scripties/BachvanDobbendeBruyn.pdf) (supervised by Dion Gijswijt), and Josse van Dobben de Bruyn and Dion Gijswijt stated the hypercube (all-sides-2) case explicitly in [Treewidth is a lower bound on graph gonality](https://doi.org/10.5802/alco.124) ([arXiv:1407.7055](https://arxiv.org/abs/1407.7055)), building on chip-firing and divisor theory of Matthew Baker and Serguei Norine and Matthew Baker, and noting the treewidth bound of L. Sunil Chandran and Telikepalli Kavitha. Michael Harp, Elijah Jackson, David Jensen, and Noah Speeter proved the cases $n = 3$ and $n = 4$ via scramble number; Marino Echavarria, Max Everett, Robin Huang, Liza Jacoby, Ralph Morrison, and Ben Weber settled several higher-dimensional grid families and noted an inductive tree-product approach to $Q_n$; and Lisa Cenek, Lizzie Ferguson, Eyobel Gebre, Cassandra Marcussen, Jason Meintjes, Ralph Morrison, Liz Ostermeyer, and Shefali Ramakrishna settled $n = 5$ and showed that scramble number drops strictly below $2^{n-1}$ for $n \ge 6$. For multiplicity-free divisors, Frances Dean, Max Everett, and Ralph Morrison proved the analogous bound for all $n$. In a Zenodo note that is not peer-reviewed ([doi:10.5281/zenodo.24641733](https://doi.org/10.5281/zenodo.24641733)), Lluis Eriksson proved that scramble number and screewidth on $Q_n$ are $o(2^n)$. An unrefereed GitHub repository ([Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures)) also gives a written proof of $\mathrm{gon}(Q_6) = 32$ using Huang's signed cube and a computer-assisted lower bound $56 \le \mathrm{gon}(Q_7) \le 64$.

Lemma 2 is a weak form of the classical hypercube edge-isoperimetric inequality of L. H. Harper, J. H. Lindsey II, A. J. Bernstein, and Sergiu Hart. Choosing an extremal representative of a divisor class is standard in chip-firing, as in Baker and Norine's reduced divisors and van Dobben de Bruyn and Gijswijt's reduced-divisor and level-set arguments, together with Deepak Dhar's burning algorithm; here we take the pointwise maximum of firing scripts normalized by their median level. An initial maximum-script reduction was drafted by an OpenAI model, and the edge-isoperimetric and weighted burning closure lemmas, the completed proof, the standalone Lean 4 formalization, and the paper text were produced by models from Google, working under the author's direction; models from Anthropic did review and small edits to the credits.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHypercubeGonality2026,
  author = {Graham, Peter},
  title = {{Divisorial gonality of the hypercube}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/hypercube-gonality-v1/results/hypercube-gonality}},
  doi          = {10.5281/zenodo.25612772}
}
```
