# Uniform hyperbolicity of the disk graphs of handlebodies

[![Checks](https://github.com/6/clank-lab/actions/workflows/uniform-disk-graphs.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/uniform-disk-graphs.yml)

Is there one number $\delta$ such that the geodesic triangles (with corners at vertices) in the disk graphs of all handlebodies of genus at least two are $\delta$-thin? We prove that there is. A [handlebody](https://en.wikipedia.org/wiki/Handlebody) is a solid ball with handles attached, and its genus is the number of handles. Take the simple closed curves on its surface: each goes around once and visits no point twice before closing. Those that cannot shrink to a point on the surface, and bound a disk in the solid that meets the surface only in the curve, are the vertices of the disk graph, where two curves that can be deformed into each other on the surface, with either direction, count as one vertex. Two different vertices are joined by an edge if they have curves that do not meet. A geodesic triangle has three vertices as corners and shortest paths between them as sides. It is $\delta$-thin if every vertex on a side is within $\delta$ of a vertex on another side, and a graph with such a $\delta$ for all its geodesic triangles is called [hyperbolic](https://en.wikipedia.org/wiki/Hyperbolic_metric_space). Howard Masur and Saul Schleimer proved that the disk graph of each handlebody is hyperbolic, with a $\delta$ that may depend on the genus. Thomas Ng and Saul Schleimer suggested the question whether one $\delta$ works for all handlebodies, and Naomi Andrew, Sebastian Hensel, Sam Hughes and Richard D. Wade recorded it as Problem 4 of [Problems on handlebody groups](https://doi.org/10.1098/rsos.250502).

Written proof, with a Lean proof from twelve facts and the existence of a vertex; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25792547](https://doi.org/10.5281/zenodo.25792547)

## Abstract

We prove that the disk graphs of all handlebodies of genus at least two are uniformly hyperbolic: in every geodesic triangle with corners at vertices, each vertex on a side is within 1,540,000 of a vertex on another side. This answers a question suggested by Ng and Schleimer and recorded by Andrew, Hensel, Hughes and Wade; Masur and Schleimer proved hyperbolicity for each fixed genus. Representing a finite family of meridians in minimal position and repeatedly cutting along a fixed guide yields a sequence of maps taking each meridian to the class of an essential resulting curve. If the middle vertex of a four-edge geodesic of the disk graph with vertices in the family is at distance at least ten from its image, the images of the two ends are at distance at most three, a contraction related to results of Clay, Rafi and Schleimer, Handel and Mosher, and Hilion and Horbez. Lean derives the bound from the existence of a vertex and formalized statements of twelve published facts about curves, surfaces and disks.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With elan installed, run the following from this result directory. The build takes a few minutes.

```sh
cd lean
lake exe cache get
lake build
```

Lean checks an implication. [Challenge.lean](lean/Challenge.lean) states it. Take a smooth handlebody $M$ of genus at least two with its boundary surface $S$, and assume the twelve facts below. If its disk graph has a vertex, then it is connected, and in every geodesic triangle with corners at vertices, each vertex on one side is within $1540000$ of a vertex on another side. Its vertices also satisfy Gromov's four-point inequality with the constant $4620001$. The disk graph is defined in [Surface.lean](lean/Surface.lean), and handlebodies in [Statements.lean](lean/Statements.lean), as a disk with holes times an interval. More generally, `uniformly_thin` in [Handlebody.lean](lean/Handlebody.lean) proves the same for one boundary component $S$ of a compact smooth 3-manifold $M$, from the same facts about $S$ and $M$. These facts include that $S$ and $M$ are connected.

The file Surface.lean states formalized versions of the twelve facts as conditions on $S$ and $M$. They hold for a smooth handlebody $M$ of genus at least two and its boundary $S$. Lean does not check that they hold or that the published theorems (with their smooth-structure and counting conventions, discussed in Appendix A of the paper) match these formalized statements:

- Smooth closed curves can be moved slightly into general position: they have no cusps and meet only in transverse double points (William Goldman, *Invariant functions on Lie groups and Hamiltonian flows of surface group representations*, Section 5.5).
- Every closed curve on a surface can be approximated by a smooth one, and close approximations are homotopic to it (Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Section 1.2.2).
- Reidemeister moves change curves in general position into curves that cross as little as possible (Maurits de Graaf and Alexander Schrijver, Theorem 1).
- Two transverse simple closed curves that cross as little as possible form no bigon (Farb and Margalit, Proposition 1.7).
- If two transverse simple closed curves form no bigon, a lift of the first and a lift of the second to the universal cover of the surface meet at most once (Farb and Margalit, Lemma 1.8).
- A simple closed curve that can be shrunk to a point on a surface bounds a disk there (David Epstein, Theorem 1.7).
- A closed surface of genus at least two has a hyperbolic metric, and every essential simple closed curve on it is homotopic to a simple closed geodesic (Farb and Margalit, Theorem 1.2 and Propositions 1.3 and 1.6).
- Homotopic simple closed curves that bound no disk on the surface are ambient isotopic (Epstein, Theorem 2.1).
- The boundary of a compact manifold has a collar (Allen Hatcher, *Algebraic Topology*, Proposition 3.42).
- Dehn's lemma: a smoothly embedded circle on the boundary of a 3-manifold that can be shrunk to a point inside bounds a smooth disk that is transverse to the boundary (Jeffrey Meier and Evan Scott, *An equivariant Laudenbach–Poénaru theorem*, Theorem 3.4 of the [arXiv version](https://arxiv.org/abs/2501.10524), for the trivial group). They credit the theorem to William Meeks and Shing-Tung Yau and quote it in the wording of Allan Edmonds, who gave a topological proof for piecewise linear manifolds and disks.
- Such a disk has a neighborhood that is its product with an interval (Morris Hirsch, *Differential Topology*, Theorem 4.6.3 and Corollary 4.2.5).
- Connected surfaces and 3-manifolds have simply connected covering spaces (Hatcher, *Algebraic Topology*, Section 1.3). Lean assumes this once for $S$ and once for $M$, so the twelve facts are thirteen hypotheses there.

That the disk graph has a vertex is also outside Lean. For handlebodies of genus at least two, the paper cites this from Sangbum Cho, Yuya Koda and Jung Hoon Lee (Lemma 14).

Three connections between the formal statement and the theorem in the paper are also outside Lean. They are short, and the paper has them:

- *All handlebodies.* Lean is about smooth handlebodies. Every handlebody is homeomorphic to a smooth one, for example to the one written down in the [Lean notes](lean/README.md), and a homeomorphism preserves the disk graph and its distances.
- *The genus of the boundary.* The boundary of a handlebody of genus $g$ is a closed surface of genus $g$: two copies of a disk with $g$ holes, joined along their $g+1$ boundary circles.
- *Which curves are vertices.* In Lean a curve is a vertex if it bounds a disk that has a neighborhood of the form disk times interval. In the paper it bounds a disk that meets the surface only in the curve. These are the same curves by Lemma 13 (`DiskGraphs.handlebody_bounds`).

For Dehn's lemma we rely on the arXiv version of Meier and Scott's paper. We have not seen the published version.

Every theorem, proposition, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; one supporting lemma's wording was not separately compared.

This is about the formal statements, under their stated hypotheses. The twelve facts, the vertex and the three connections above are outside Lean. The supporting lemma is the example on four vertices (Lemma 17, `DiskGraphs.Example.hasPictures`).

See the [Lean notes](lean/README.md). Lean does not check every step as printed in the paper.

With TeX Live, rebuild the PDF by running

```sh
cd paper
latexmk -pdf paper.tex
```

## Credits

The question was suggested by Thomas Ng and Saul Schleimer and is Problem 4 of the [survey](https://doi.org/10.1098/rsos.250502) of Naomi Andrew, Sebastian Hensel, Sam Hughes and Richard D. Wade. Hyperbolicity for each fixed genus is a theorem of [Howard Masur and Saul Schleimer](https://doi.org/10.1090/S0894-0347-2012-00742-5). Ursula Hamenstädt gave [another proof](https://doi.org/10.4171/ggd/352). The proof follows the strategy of [Matt Clay, Kasra Rafi and Saul Schleimer](https://arxiv.org/abs/1302.5519) for curve graphs, where surgery on a whole system gives two of its parts a common descendant, and until then the descendants of the system stay within distance five of it. That holds if every member of the system is at distance at least six from the arc along which it is cut.

For each fixed rank, [Michael Handel and Lee Mosher](https://arxiv.org/abs/1111.1994) proved a contraction for free splittings, and [Arnaud Hilion and Camille Horbez](https://arxiv.org/abs/1210.6183) proved that surgery paths of spheres come together after a bounded movement. Their hypotheses and conclusions differ from ours.

[Ursula Hamenstädt](https://arxiv.org/abs/2106.05663) showed that the disk graph of a handlebody of genus at least two with one marked point is not hyperbolic, so the result does not extend to all handlebodies with marked points. That every handlebody of genus at least two has a meridian is cited from [Sangbum Cho, Yuya Koda and Jung Hoon Lee](https://arxiv.org/abs/1812.10241). The density of curves in general position is proved in the book of Martin Golubitsky and Victor Guillemin. Danny Calegari's and Allen Hatcher's notes on 3-manifolds also treat this. The Lean proof uses Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamUniformDiskGraphs2026,
  author = {Graham, Peter},
  title = {{Uniform hyperbolicity of the disk graphs of handlebodies}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/uniform-disk-graphs-v1/results/uniform-disk-graphs}},
  doi          = {10.5281/zenodo.25792547}
}
```
