# Lean proof

These files prove Theorem 1.1 of the paper from four published theorems, which are hypotheses of
the Lean theorem: a finitely generated group has an ET0L word problem if and only if it is
virtually free. The statement is `et0l_iff_virtuallyFree` in `Challenge.lean`.

The proof has two parts. Theorem 3.1 says that the word problem of a finitely generated group that
admits tours is not ET0L. Proposition 2.2 says that the groups in question admit tours. Only
Proposition 2.2 uses the four theorems. Without them the files also prove Proposition C.1 (the word
problem of ℤ² with respect to x, x⁻¹, y, y⁻¹ is not ET0L) and all of Section 4: virtually free groups
have ET0L word problems, an ET0L word problem passes to finitely generated subgroups
(Lemma C.3), a group that contains ℤ² has none (Corollary C.4), and a one-ended virtually nilpotent
group contains ℤ² (Lemma C.5).

| Published theorem | Hypothesis | File |
|---|---|---|
| Breuillard, Green and Tao, Theorem 11.1 (Hrushovski) | `DoublingInput` | `Et0l/Geometry/Families.lean` |
| Georgakopoulos and Papasoglu, Theorem 8.1 | `TwoPathsInput` | `Et0l/Geometry/Routing.lean` |
| Dicks and Dunwoody, Theorem II.2.20, as Theorem 6 of Hamann (2015) | `TightCutsInput` | `Et0l/Geometry/CaseB.lean` |
| Araújo and Silva, Theorem 4.1, (i) and (iv) | `BottleneckInput` | `Et0l/Geometry/CaseB.lean` |

The project uses Lean 4.34.0 and Mathlib at commit
`5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

## Statement

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 | `et0l_iff_virtuallyFree` | `Challenge.lean` |
| Theorem 3.1 | `tours_exclude_et0l` | `Challenge.lean` |
| Lemma 3.2 | `Et0l.frontier` | `Et0l/Tree.lean` |
| Lemma 3.3 | `Et0l.exists_free_choice` | `Et0l/Count.lean` |
| Lemma 3.4 | `Et0l.wide` | `Et0l/Steps.lean` |
| Lemma 3.5 | `Et0l.marks` | `Et0l/Steps.lean` |
| Proposition C.1 | `plane_not_et0l` | `Challenge.lean` |
| One direction of Theorem 1.1 | `virtuallyFree_et0l` | `Challenge.lean` |
| Lemma C.3 | `et0l_subgroup` | `Challenge.lean` |
| Corollary C.4 | `no_plane_subgroup` | `Challenge.lean` |
| Lemma C.5 | `Et0l.Nilp.plane_of_oneEnded` | `Et0l/Geometry/Nilpotent.lean` |
| Theorem 1.1 from Proposition 2.2 | `Et0l.main_of_admits` | `Et0l/Reduction.lean` |
| Proposition 2.2 | `Et0l.Assembly.admits` | `Et0l/Geometry/Assembly/Main.lean` |
| Lemma C.2 | `Et0l.Erase.no_chain` | `Et0l/Plane/Erase.lean` |
| Proposition B.1 | `Et0l.Families.propositionB1` | `Et0l/Geometry/Families/Main.lean` |
| Proposition E.2 | `Et0l.Routing.routing` | `Et0l/Geometry/RoutingProof.lean` |
| Lemma F.3 | `Et0l.CaseB.tightCuts` | `Et0l/Geometry/CaseB/TightCuts.lean` |
| Lemma F.4(i) | `Et0l.CaseB.exists_vertex` | `Et0l/Geometry/CaseB/Vertex.lean` |
| Lemma F.4(ii) | `Et0l.CaseB.stab_side'` | `Et0l/Geometry/CaseB/Vertex.lean` |
| Proposition F.5 | `Et0l.CaseB.chainStatement` | `Et0l/Geometry/CaseB/Chain.lean` |
| Lemma G.1 | `Et0l.CaseB.exitStatement` | `Et0l/Geometry/CaseB/Exits.lean` |
| Lemma G.2 | `Et0l.CaseB.lineStatement` | `Et0l/Geometry/CaseB/Line.lean` |
| Proposition H.1 | `Et0l.Edge.goal` | `Et0l/Geometry/Edge/Main.lean` |
| Lemma H.2 | `Et0l.Assembly.endBounds` | `Et0l/Geometry/Assembly/Steps.lean` |
| Lemma H.3 | `Et0l.Edge.exists_detour` | `Et0l/Geometry/Edge/Basic.lean` |
| Lemma H.4 | `Et0l.Edge.Dat.localPaths` | `Et0l/Geometry/Edge/Steps.lean` |
| Lemma H.5 | `Et0l.Edge.Dat.localScales` | `Et0l/Geometry/Edge/Steps.lean` |
| Lemma H.6 | `Et0l.Edge.Dat.detour` | `Et0l/Geometry/Edge/Tests.lean` |
| Lemma H.7 | `Et0l.Edge.Dat.ballTests` | `Et0l/Geometry/Edge/Steps.lean` |
| Lemma H.8 | `Et0l.Edge.growth` | `Et0l/Geometry/Edge/Steps.lean` |
| Lemma H.9 | `Et0l.Edge.tracks` | `Et0l/Geometry/Edge/Steps.lean` |
| Lemma H.10 | `Et0l.Edge.fill_uniform` | `Et0l/Geometry/Edge/Fill.lean` |
| Lemma H.11 | `Et0l.Edge.Dat.replace` | `Et0l/Geometry/Edge/Replace.lean` |
| Lemma I.1 | `Et0l.JunctionA.exists_chain` | `Et0l/Geometry/JunctionA/Linked.lean` |
| Proposition I.2 | `Et0l.JunctionA.statement` | `Et0l/Geometry/JunctionA/Main.lean` |
| Proposition J.1 | `Et0l.Assembly.junctionB` | `Et0l/Geometry/Assembly/Main.lean` |
| Lemma K.1 | `Et0l.Assembly.stages` | `Et0l/Geometry/Assembly/Steps.lean` |

In Lemmas H.4 to H.7 and H.11 the data of an edge at one large scale are one structure,
`Et0l.Edge.Dat`. It contains the data at the two ends and the numbers of the ambient graph, with
the inequalities (13) and (14) of the paper. The number 4000 stands for 4K, since K = 1000.

`Et0l.Drawn` is the situation of Lemmas 3.4 and 3.5, and `Et0l.Pieces` is an intermediate word of a
derivation with the piece of the derived word that belongs to each symbol.

## Where a printed proof differs from the Lean proof

In these places Lean checks the statement in the paper, but not the printed argument.

- Section 4 cites Muller and Schupp for virtually free groups. Lean proves this direction directly.
- Lemma C.3 cites Culik for inverse homomorphisms. Lean uses the construction in the second paragraph
  of the printed proof.
- Appendix C takes the same steps, but some estimates differ.
- Proposition E.2 differs in three points, listed below.
- In Appendix K, Lean adds one set of families that belongs to no port.

The other printed proofs take the same steps as the Lean proofs. This was compared step by step by the AI
model that wrote the paper, not line by line.

## Notions

| Notion in the paper | Lean | File |
|---|---|---|
| ET0L system, ET0L language | `Et0l.System`, `Et0l.IsET0L` | `Et0l/Defs.lean` |
| Finite generating set closed under inverses | `Et0l.IsSymmGen` | `Et0l/Defs.lean` |
| Word problem | `Et0l.wordProblem` | `Et0l/Defs.lean` |
| Anchors, lists and constants, (T1) to (T3) | `Et0l.Families` | `Et0l/Tour.lean` |
| The closed walk and its slots, (T4) | `Et0l.Tour`, `Et0l.Tour.Good` | `Et0l/Tour.lean` |
| The group admits tours (Definition 2.1) | `Et0l.HasTours` | `Et0l/Tour.lean` |

Vertices of the binary tree are lists of truth values, and an edge is named by
its lower vertex. A port `(c, true)` is the lower end of the edge `c`, and
`(c, false)` is its upper end. `wlen` is the word length. `Et0l.MainStatement`
writes down Theorem 1.1, and `Et0l.AdmitsStatement` Proposition 2.2.
`Et0l.main_of_admits` derives the first from the second.

## The statements of Section 4

Section 4 cites Muller and Schupp for virtually free groups. Lemma C.3 cites Culik
for inverse homomorphisms. The Lean files use neither. `Et0l/Closure/Transduce.lean` proves
that ET0L languages are closed under inverse images of finite automata with
nonempty outputs. `Et0l/Closure/Easy.lean` gives a system for the words of value
one in a free group and pulls it back along an automaton whose states are the
cosets of a free subgroup of finite index. Subgroups and other generating sets
are the case of one state.

## Proposition B.1 and its hypothesis

`Et0l/Geometry/Families.lean` states the proposition and the hypothesis,
`DoublingInput`. The hypothesis is Theorem 11.1 of Emmanuel Breuillard, Ben Green
and Terence Tao, *The structure of approximate groups*, Publications
mathématiques de l'IHÉS 116 (2012), credited there to Ehud Hrushovski. Theorem
3.1 and Proposition C.1 do not use it.

The proposition is stated in two parts. `StepStatement` adds one family to
finitely many earlier ones and keeps an infinite set of the earlier scales. It
contains (F1), the distinct values and the comparison properties (i) to (iii) of
Appendix B, and (F2) is property (i). Repeating this step gives the sequence of
families in the paper; it is repeated in Lean in `Et0l/Geometry/Assembly/State.lean`, for
Appendix K. `FiniteStatement` is (F3).
Appendix B follows the Lean proof.

## Proposition E.2 and its hypothesis

`Et0l/Geometry/Routing.lean` states the proposition as `Statement` and the
hypothesis as `TwoPathsInput`. The hypothesis is Theorem 8.1 of Agelos
Georgakopoulos and Panos Papasoglu, *Graph minors and metric spaces*,
Combinatorica 45 (2025), article 33. It is weaker than the published theorem: it
covers only geodesic metric spaces and leaves out the last sentence, on the
choice of end points. Theorem 3.1 and Proposition C.1 do not use it.

Lean tests the growth bounds at integer radii. Round degree and growth bounds
and exponents up to natural numbers and choose smaller positive rational lower
bounds for edge lengths. The proof in `RoutingProof.lean` takes the threshold
for the local addition to be 2M(2M + L) + 2.

For a real local radius σ, raise that threshold by 6. Apply the integer statement
to the vertices within distance 6 of Ω and radius ⌊σ⌋ − 6. The tested region
lies in the original σ-neighborhood. A vertex within σ/2 of Ω is within
⌊(⌊σ⌋ − 6)/2⌋ of the enlarged set. Indeed, if its distance exceeds 6, follow a
shortest path from Ω to that vertex. The last vertex within the first 6 units
of the path lies more than 5 units along it, since edges have length at most 1.
The remaining distance is less than σ/2 − 5. The same two paths therefore work
for all local data, with the stated dependence of the bounds.

The proof follows Appendix E except in three points.

- The exterior is closed up in rounds. Each round adds all short paths between
  different components at once, where the paper adds them one at a time (Step 1).
- The components of the exterior and the terminals are not contracted. Their
  edges get length zero.
- The graph is not subdivided. It is realized as a geodesic metric space, to
  which the hypothesis applies.

## Proposition H.1

`Et0l/Geometry/Edge/Statement.lean` states the proposition. Its only hypothesis is
`TwoPathsInput`, through Proposition E.2. Cases A and B are one case: `EndFam`
holds what is chosen at an end before the other end is known, with a bound for
each quantity in `Bd`. `IsHalf` holds what is used of a half, and `Tracks` is the
conclusion. The numbers `R` and `m` depend on one end only, and `Rg` on the edge.
That the ends and halves of the paper satisfy these structures is proved in
`Et0l/Geometry/JunctionA/Ends.lean` for Case A and in `Et0l/Geometry/JunctionB/Ends.lean` for Case B. This
concerns the choice of the terminals and Lemma H.2, which `Et0l.Assembly.endBounds` states for both cases
together. Its part (b), on the two halves of an edge, is `exists_kappa` in `Et0l/Geometry/Assembly`. The
numbers `m` and the positions `i₀` are the window and the position of the proposition. Appendix H follows the Lean proof.

## Propositions I.2 and J.1

`Et0l/Geometry/Junction.lean` states what is needed at one vertex, in the order of the
choices, as `Supplies`. First the steps and the number of families are given. Then the
ends are chosen, then the ports and the number `Q`, and for each `t` a number `t'`. The
tracks come last. `Arrive` says what is known about them in the ball of radius `t'`, and
`Connect` is the conclusion: shortened tracks and connections in the ball of radius `Q`,
and different connections with their tracks are far apart. `StatementA` is Appendix I in
this form, with Appendices H.1 and H.2 for Case A. It has no hypothesis taken from others.
`StatementB` is Appendix J in this form, with Appendices H.1 and H.2 for Case B.
`Et0l.JunctionB.goal` derives it from Proposition F.5 and Lemmas G.1 and G.2, and `Et0l.Assembly.junctionB`
from the two theorems that these use. The common interface allows shortening.
In Case B the witnesses use the original tracks in both positions of `Connect`.
See `connect_one` in `Junction/One.lean` for degree one and `Frame.connect` in
`JunctionB/Connect.lean` for degrees two and three. Appendices I and J follow the Lean proof.

## Appendix K

`Et0l/Geometry/Assembly/Main.lean` derives Proposition 2.2 from the statements about one step
of the families, one edge and one vertex. `Inv` in `State.lean` holds what is known after
some stages (Lemma K.1, stated as `stages` in `Steps.lean`), and `Inter` is its part (iii). `Inv.stage`
in `Stage.lean` is one stage. `glue` in `Glue.lean` shortens the tracks at the vertices
of even depth and then at those of odd depth. `Pieces.tour` in `Slots.lean` builds the closed walk and
checks (T4). The Lean proof adds one set of families at the beginning that belongs to no port. This
only avoids empty lists. Appendix K follows the Lean proof.

## Appendices F and G and their hypotheses

`Et0l/Geometry/CaseB.lean` states Proposition F.5 (`ChainStatement`), Lemma G.1
(`ExitStatement`) and Lemma G.2 (`LineStatement`), and two hypotheses.
`TightCutsInput` is Theorem II.2.20 of Warren Dicks and Martin Dunwoody, *Groups
acting on graphs*, in the form of Theorem 6 of Matthias Hamann, *Generating the cycle space of
planar graphs*, Electronic Journal of Combinatorics 22(2) (2015), #P2.34. It uses the
definitions given there, with cuts as sets of edges (`Cuts.TightCut`, `Cuts.NestedCuts`, `Cuts.Sums`). It
is weaker in two ways: it covers simple graphs only, and "canonical" means only invariant under all
automorphisms. As in all four hypotheses, the types are in the lowest universe `Type`. The definition of nested cuts there has a misprint, which `Cuts.lean` names.
`tightCuts` derives Lemma F.3, for all cuts and for sets of vertices. `BottleneckInput` is the equivalence of (i) and
(iv) in Theorem 4.1 of V. Araújo and Pedro V. Silva, *Geometric characterizations of
virtually free groups*, for walks between vertices. Lemmas F.4(i) and G.2 use only
the second, and Lemma F.4(ii) uses neither. `Et0l/Geometry/Cayley.lean` holds the
definitions: walks outside a ball, one-ended, undistorted.

`Fam` is a cut family, `Ori` a vertex, `Zone` its zone and `Near` the set of
vertices whose zone contains 1. No tree is constructed. Appendix F and Lemma G.1
follow the Lean proof.

## Axioms

The build checks that the statements in the table under "Statement" (Lemmas 3.2, C.2, C.5 and I.1 through
the theorems that use them) use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Where the steps are

| Step in the paper | Files |
|---|---|
| Depth-first tours, symmetric order, erasing the edges (Lemma 3.2) | `Tree` |
| Choice of the words (Lemma 3.3) | `Count` |
| Positions in the walk | `Slots` |
| Equal values of wide factors (Lemma 3.4) | `Wide`, `Steps` |
| Pieces of a derivation, changing the remaining tables | `Grammar` |
| Edges with one marked slot (Lemma 3.5) | `Marks`, `Final`, `Steps` |
| Conclusion | `Final`, `Challenge` |
| ℤ²: erasing a sequence of signs (Lemma C.2) | `Plane/Erase` |
| ℤ²: the word and its blocks | `Plane/Grid` |
| ℤ²: estimates for pieces | `Plane/Walk` |
| ℤ²: marks, thresholds, conclusion | `Plane/Main` |
| ET0L languages and finite automata | `Closure/Transduce` |
| Virtually free groups, subgroups, groups that contain ℤ² | `Closure/Easy` |
| One-ended virtually nilpotent groups contain ℤ² | `Geometry/Nilpotent` |
| Theorem 1.1 from Proposition 2.2 | `Reduction` |
| Families of words: growth of balls, random steps | `Geometry/Families/Ball`, `Walk`, `Steps` |
| Families of words: scales, the infinite word, the choice of letters | `Geometry/Families/Codes`, `Choice`, `Construct` |
| Families of words: comparison and (F3) | `Geometry/Families/Products`, `NewFamily`, `Compare`, `Main` |
| Separated paths: graphs as geodesic spaces | `Geometry/Realization` |
| Separated paths: closing the exterior, ranks (Steps 1 to 3) | `Geometry/Closing` |
| Separated paths: Steps 4 to 6 | `Geometry/RoutingProof` |
| Cuts: definitions, from tight cuts to all cuts (Lemma F.3) | `Geometry/Cuts`, `Geometry/CaseB/TightCuts` |
| Cut families, vertices, zones, retraction | `Geometry/CaseB/Tree` |
| A stabilizer that is not virtually free (Lemma F.4) | `Geometry/CaseB/Key`, `Vertex` |
| Cosets that see one side of a ball (Proposition F.5) | `Geometry/CaseB/Chain` |
| Exits and lines (Lemmas G.1 and G.2) | `Geometry/CaseB/Exits`, `Line`, `Main` |
| Edges: links, detours (Lemma H.3), ambient graph (Lemma H.4), two scales (Lemma H.5) | `Geometry/Edge/Basic`, `Ambient`, `Config` |
| Edges: lifting, ball tests, growth, tracks (Lemmas H.6 to H.9) | `Geometry/Edge/Tests`, `Raw`, `Route` |
| Edges: Lemmas H.4, H.5 and H.7 to H.9 in the words of the paper | `Geometry/Edge/Steps` |
| Edges: fillings, replacement (Lemmas H.10 and H.11), projection (Proposition H.1) | `Geometry/Edge/Fill`, `Replace`, `Main` |
| Junctions: statements, vertices of degree one | `Geometry/Junction`, `Geometry/Junction/One` |
| Junctions in Case A: rays, ends of the edges (Lemma H.2), linked rays (Lemma I.1) | `Geometry/JunctionA/Walks`, `Rays`, `Ends`, `Linked` |
| Junctions in Case A: connecting paths, shortened tracks, connections (Proposition I.2) | `Geometry/JunctionA/Config`, `Tracks`, `Connections`, `Main` |
| Junctions in Case B: walks along fixed words, ends of the edges (Lemma H.2) | `Geometry/JunctionB/Seg`, `Ends` |
| Junctions in Case B: connections, anchors, return walk (Proposition J.1) | `Geometry/JunctionB/Connect`, `Anchors`, `Main` |
| Order of the choices: ports, connections and tracks in the tour | `Geometry/Assembly/Ports`, `Joints`, `Pairs` |
| Order of the choices: the stages (Lemma K.1) | `Geometry/Assembly/State`, `Stage` |
| Lemmas H.2 and K.1 in the words of the paper | `Geometry/Assembly/Steps` |
| Order of the choices: joining the pieces, the closed walk, Proposition 2.2 | `Geometry/Assembly/Glue`, `Slots`, `Main` |
