# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run `lake build` in this directory. The build pins Lean 4.34.0 and needs no other library. It fails if a result uses an axiom other than Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

[Challenge.lean](Challenge.lean) states the results.

| Paper | Lean, in `Challenge` | Assumes |
| --- | --- | --- |
| Theorem 1 (i) | `treeAlgorithm` | `BDK35` |
| Theorem 1 (ii) | `treeCost` | nothing |
| Theorem 1 (iii) | `treeOperations` | `BDK35` |
| Theorem 2 | `star`, with `packing` | `BDK35` |
| Equation (1) | `starSum` | `BDK35` |
| Theorem 3 | `speed` | nothing |
| Theorem 4 | `oneColour` | nothing |
| Proposition 5 | `ranking` | nothing |
| Lemma 6 | `attach` | nothing |
| Lemma 7 | `packing` | nothing |
| Corollary 8 | `subdivision` | `BDK35` |
| Algorithms for hypergraphs and forests | `hypergraphAlgorithm`, `forestAlgorithm` | nothing |

`BDK35` is a hypothesis of the five results marked. It is Theorem 3.5 of Bujtás, Dokyeesun and Klavžar, [Maker-Breaker domination game on trees when Staller wins](https://doi.org/10.46298/dmtcs.10515), about the game on the graph of a tree. `forestAlgorithm` decides the same game without it.

## Not proved in Lean

- That every finite tree is built by attaching branches to a root, which is how the type `T` describes trees. `TreeGame.graph` is the graph of such a tree.
- That the recursive descriptions `Built` of the edge ranking number, `Fits` of the visible ranks and `Piece` of tight hypergraphs agree with the usual definitions.
- That `focus id v` is the same tree with its root moved to `v`, so that `TreeGame.graph` gives the same graph up to the numbering of the vertices.
- That `Kept r u` holds exactly when `u` is the tree R(S) of a set S as in display (3) of the paper that contains the root of `r`.
- That `sd` subdivides every edge once, and that `Star.spider` is a star with subdivided legs.
- That `BDK35` agrees with the published wording of Theorem 3.5. The source uses recursively defined families of graphs. `BDK35` uses `occurs`, which is stated with `focus`, `Kept` and `Built`. Appendix C of the paper proves that the families match the sets S in (3) with edge ranking number k - 1.
