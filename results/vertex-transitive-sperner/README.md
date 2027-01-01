# A vertex-transitive graph whose independent sets have an antichain larger than every layer

[![Checks](https://github.com/6/clank-lab/actions/workflows/vertex-transitive-sperner.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/vertex-transitive-sperner.yml)

An [independent set](https://en.wikipedia.org/wiki/Independent_set_%28graph_theory%29) of a graph is a set of vertices with no edge between any two of them. An antichain is a family of sets none of which contains another. The independent sets of one fixed size always form an antichain, and [Sperner's theorem](https://en.wikipedia.org/wiki/Sperner_family) says that when the graph has no edges, no antichain is larger than the largest such layer. [Victor Falgas-Ravry](https://arxiv.org/abs/1302.6039v2) conjectured in 2013 that the same holds for every [vertex-transitive graph](https://mathworld.wolfram.com/Vertex-TransitiveGraph.html), a graph in which every vertex looks like every other. [Adam Zsolt Wagner](https://arxiv.org/abs/1903.05495v1) recalled the conjecture in 2019. We show that it is false. Replace each corner of the [cube](https://mathworld.wolfram.com/HypercubeGraph.html) by two adjacent vertices, the twins, and for each cube edge join both twins at one end to both at the other. The resulting 16-vertex graph is vertex-transitive and has 1, 16, 64, 64 and 32 independent sets of sizes 0 to 4. It also has an antichain of 80 independent sets: all 64 triples and the 16 pairs that lie over opposite corners. Falgas-Ravry's companion conjecture for paths, and the case of cycles, remain open.

<img src="data/figure.svg" width="442" alt="A cube with a box of two dots at each corner. One dot is blue and larger in each of two opposite corners.">

The 16-point network: points in the same box are joined, and a line joins all points of two boxes. The blue pair, from opposite corners, cannot take a third non-neighbor. The 16 such pairs, added to the 64 triples, give 80 sets.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25059060](https://doi.org/10.5281/zenodo.25059060)

## Abstract

We construct a vertex-transitive graph on 16 vertices with an antichain of 80 independent sets, that is, 80 independent sets no one of which contains another, although at most 64 of its independent sets have any one size. This disproves a conjecture of Falgas-Ravry that in every vertex-transitive graph no antichain of independent sets is larger than the largest family of independent sets of a single size, as Sperner's theorem guarantees for graphs with no edges. The graph is built from the three-dimensional cube: replace each cube vertex by two adjacent vertices, and for each cube edge join both vertices at one end to both at the other. It has 1, 16, 64, 64 and 32 independent sets of sizes 0 to 4 and none larger, and the antichain consists of all 64 independent triples together with the 16 pairs lying over opposite corners of the cube. The proof is a short count. Two independently written programs verify the construction exhaustively. Falgas-Ravry's companion conjecture for paths, which Falgas-Ravry proved up to a constant factor, and the case of cycles remain open.

This work has not yet been reviewed by experts. The proofs, the certificate checkers, the figure and the text were produced by AI models (from OpenAI and Anthropic), working under the author's direction.

## Check it

You need Python 3.10 or newer; it uses only the standard library. From this folder, run:

```sh
python3 -I checks/check.py
```

It takes about a second. Both checkers read the certificate in `data/certificate.json`, recompute the graph from its definition, test all 65,536 vertex subsets for independence, and check the antichain and the 16 symmetries. Each checker must then reject four deliberately altered certificates for the intended reason. The [checking notes](checks/README.md) describe the certificate and the two checkers.

## Credits

Victor Falgas-Ravry asked for the largest antichain of independent sets in a general graph and posed the conjecture, as Problem 6 and Conjecture 9 of *Sperner's problem for G-independent families* ([arXiv:1302.6039v2](https://arxiv.org/abs/1302.6039v2), October 7, 2013). The same section poses the conjecture for paths, which goes back to a question of Gérard Cohen, Emanuela Fachini and János Körner ([arXiv:1003.3986v1](https://arxiv.org/abs/1003.3986v1), Section 4, 2010). Falgas-Ravry proved that it holds up to a constant factor and settled the paths $P_n$ with $n<11$. Adam Zsolt Wagner verified the path conjecture for $n\le 24$ by integer programming and restated the vertex-transitive conjecture in *Refuting conjectures in extremal combinatorics via linear programming* ([arXiv:1903.05495v1](https://arxiv.org/abs/1903.05495v1), March 13, 2019). The journal versions appeared in Combinatorics, Probability and Computing 24 (2015), IEEE Transactions on Information Theory 57 (2011) and Journal of Combinatorial Theory, Series A 169 (2020).

The counterexample is the lexicographic product of the cube with an edge. Its layer counts follow from the product formula for independence polynomials of Jason Brown, Carl Hickman and Richard Nowakowski ([*The independence fractal of a graph*](https://doi.org/10.1016/S0095-8956(02)00014-X), Journal of Combinatorial Theory, Series B 87 (2003), Theorem 1.1), whose case for a clique Jason Brown and Richard Hoshino also use; our step is the choice of the cube and the added pairs over opposite corners. Emanuel Sperner's theorem is the case of graphs with no edges. The checks are written in Python. [Further credits](checks/README.md#further-credits) list the problem collection in which Falgas-Ravry restated the questions for paths and cycles.

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamVertexTransitiveSperner2026,
  author       = {Graham, Peter},
  title        = {{A vertex-transitive graph whose independent sets have an antichain larger than every layer}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/vertex-transitive-sperner-v1/results/vertex-transitive-sperner}},
  doi          = {10.5281/zenodo.25059060}
}
```
