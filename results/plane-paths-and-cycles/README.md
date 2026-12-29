# A proof of the Suk–Zeng conjecture on plane paths and a polynomial bound for plane cycles

[![Checks](https://github.com/6/clank-lab/actions/workflows/plane-paths-and-cycles.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/plane-paths-and-cycles.yml)

Draw a [complete graph](https://en.wikipedia.org/wiki/Complete_graph) by
joining every pair of points with a curve. No curve may cross itself
or pass through a third point. Two curves may meet at most once, at a
shared end or a proper crossing. How many points can you visit along
these curves without repeating a point or crossing your own path? In
2022 Andrew Suk and Ji Zeng conjectured that the number you can visit
grows at least as fast as some fixed positive power of the total.
In 2023 Suk asked whether the same holds if you must return to
the start. Building on their work and that of Alfredo García,
Alexander Pilz and Javier Tejel, we prove both guarantees. For $n$
points with $n\ge 3$, you can visit at least a constant times the fourth root of
$n$ along a path or a constant times the fifth root on a round trip.
These bounds fall short of Rafla’s conjecture that a round trip can visit every point.

<img src="figures/plane-path.svg" width="480" alt="Six points joined in pairs. The thick blue path zigzags from 1 to 6 in order.">

Follow the blue edges from 1 to 6. The edge from 3 to 4 crosses the
gray edge from 1 to 6. The path is *plane* because no two blue edges
cross each other.

Written proof, with bounds checked in Lean given crossing rules and a theorem for cycles; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25744782](https://doi.org/10.5281/zenodo.25744782)

## Abstract

In a simple drawing of the complete graph on $n$ vertices, two edges
meet at most once, at a shared end or a proper crossing.
For $n\ge3$ we prove that every such drawing contains a crossing-free
path on $\Omega(n^{1/4})$ vertices and a crossing-free cycle on
$\Omega(n^{1/5})$ vertices, improving earlier guarantees of order
$\log n/\log\log n$. This proves the conjecture of Suk and Zeng that
a positive power of $n$ is guaranteed for paths and answers Suk's analogous
question for cycles. Our path alternates between two groups of vertices
chosen in the cyclic order around a fixed vertex. Lean proves the
integer bounds from numbered cyclic orders and crossing rules on four
and five vertices proved here by hand. For the cycle bound Lean also
assumes the theorem of García, Pilz and Tejel on maximal plane subgraphs.

This work has not yet been reviewed by experts. The proofs, Lean
formalization, computations and text were produced by AI models from OpenAI,
Anthropic and Google, working under the author's direction.

## Check it

With [Elan](https://github.com/leanprover/elan) installed, run these
commands from this folder. The project uses Lean 4.34.0 and Mathlib.
Allow several minutes plus the initial downloads.

```sh
(cd lean && lake exe cache get && lake build)
python3 -B checks/table.py
```

Every theorem and lemma of our own is proved in Lean and replayed by the Lean kernel, or checked by a program run in the build job, `python3 -B checks/table.py` (not covered by the kernel replay). The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; one supporting lemma's wording was not separately compared.

The paper translates a drawing into numbered cyclic orders around its
vertices. Lemma 1 proves by hand how their orders determine crossings on four vertices
and which pattern of three crossings on five vertices is impossible.
These rules give `TriangleRule`. The translation and the final reading
of integer bounds as roots are by hand.

For $n\ge3$, [`maxima`](lean/TriangleRule.lean) gives a longest plane
path and cycle, with $P$ and $C$ vertices respectively. Every triangle
is plane and deleting a cycle edge leaves a path, so $3\le C\le P$.
[`TriangleRule.guarantees`](lean/TriangleRule.lean) gives witnesses for
all three bounds. [Challenge.lean](lean/Challenge.lean) checks the
statements and axioms in `TwoAnchors`.

- [`tradeoff`](lean/Tradeoff.lean) gives $n\le 2^{137}C^3P$.
- [`path_bound`](lean/Tradeoff.lean) gives $n\le 2^{137}P^4$.
  The edge count satisfies $n\le 2^{141}(P-1)^4$ and $n\le(P-1)^{145}$.
- [`cycle_bound`](lean/Augment.lean) gives $n\le 2^{137}C^5$ using
  one further hypothesis, `MaximalPlaneTheorem`.

That hypothesis is [García, Tejel and Pilz, Theorem 3.1](https://doi.org/10.26493/1855-3974.2226.e93)
([Theorem 3 in the preprint, p. 5](https://arxiv.org/pdf/2209.03072v1#page=5)).
In any complete subdrawing on at least three vertices, every maximal
plane subgraph spans and is 2-connected. Lean proves
[`augmentable_of_maximal`](lean/Augment.lean) from this theorem.
It extends the path to a maximal plane graph on its vertices.
Deleting an internal vertex leaves a connected graph, so some edge
joins an earlier vertex to a later one. With these edges Lean proves
$P\le C^2$.

[`TriangleRule.chart`](lean/TriangleRule.lean) supplies the restrictions
used by [`Chart.good`](lean/Five.lean). Lean proves the ten implications
in Appendix A with [`local_rules`](lean/Rotor.lean) and
[`allZ` and `opposed`](lean/Chain.lean). Lemmas 2 and 3 are
[`height_bound` and `array_path`](lean/PaperLemmas.lean).
Lemma 4 is [`block`](lean/Block.lean).

[The Python 3 checker](checks/table.py) gives a second way to check the
geometry lemma using only the standard library. It takes two facts from
[Bergold and Scheucher](https://arxiv.org/pdf/2504.02650v1#page=3).
Figure 1 gives the two possible drawings on four vertices up to symmetry.
Proposition 2.2 rules out the first five-vertex obstruction in Figure 2.
The checker verifies the sign table for both drawings under every
labeling and orientation. It then fixes the cyclic order at one vertex
and tries all $6^4$ choices at the other four. Of the 81 systems that
pass the sign test, exactly ten contain the three crossings in the lemma,
and these are precisely the relabelings of the obstruction. This test
alone does not establish that all 71 remaining systems can be drawn.
The Python check covers Lemma 1 alone.

## Credits

[Andrew Suk and Ji Zeng](https://arxiv.org/pdf/2204.04293#page=12)
conjectured a polynomial bound for paths after proving a bound of order
$\log n/\log\log n$. Independently,
[Oswin Aichholzer, Alfredo García, Javier Tejel, Birgit Vogtenhuber and Alexandra Weinberger](https://doi.org/10.1007/s00454-023-00610-0)
proved a bound of the same order for cycles. Suk
[asked the cycle question](https://mathweb.ucsd.edu/~asuk/short.pdf#page=142).
[Version 1](https://arxiv.org/abs/2307.08165v1) of Suk's paper stated
a path bound of $\Omega(n^{1/9})$ as Theorem 1.2.
[Version 2](https://arxiv.org/abs/2307.08165v2) omits that theorem
and lists a polynomial bound as Conjecture 4.2.

We use the triple coloring of
[János Pach, József Solymosi and Géza Tóth](https://doi.org/10.1007/s00454-003-0012-9),
also used by Suk and Zeng. The deletion argument for zigzag paths
goes back to Perles, as described by
[Zoltán Füredi, Tao Jiang, Alexandr Kostochka, Dhruv Mubayi and Jacques Verstraëte](https://doi.org/10.19086/aic.12044).

[Alfredo García Olaverri, Javier Tejel Altarriba and Alexander Pilz](https://doi.org/10.26493/1855-3974.2226.e93)
proved the theorem on maximal plane subgraphs used for cycles. The five local
exclusions are relabelings of the first five-vertex obstruction in Figure 2 of
[Helena Bergold and Manfred Scheucher](https://arxiv.org/abs/2504.02650).
They verified Rafla's stronger conjecture on cycles through every
vertex for drawings on up to ten vertices.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPlanePathsAndCycles2026,
  author       = {Graham, Peter},
  title        = {{A proof of the Suk--Zeng conjecture on plane paths and a polynomial bound for plane cycles}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/plane-paths-and-cycles-v1/results/plane-paths-and-cycles}},
  doi          = {10.5281/zenodo.25744782}
}
```
