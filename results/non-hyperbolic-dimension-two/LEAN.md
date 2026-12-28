# The definitions inside the four hypotheses

`lean/Challenge.lean` shows the main theorem, the definitions in its conclusion and the four published theorems that it assumes. Those four theorems use more definitions of ours. This page says in plain words what each one means and where it is defined. All files are in `lean/CdTwo/`.

## Cube complexes

- **`CubeCx`** (`Cube.lean`): a cube complex with colored directions and a height. Each cube has a finite set of colors, one for each direction in which it extends. For each of its colors it has a lower and an upper face, and faces in two directions commute. The height of a cube is the height of its lowest vertex, and going up an edge raises the height by one. The hypotheses use three colors, so cubes have dimension at most three.
- **`Conn`** (`FinPres.lean`): connected. A property of vertices that is preserved along edges holds at all vertices if it holds at one.
- **`LoopFree`** (`Loops.lean`): simply connected, for a connected complex. Suppose the edges are labeled by elements of any group so that the two ways round each square agree. Then the labels come from labels on the vertices.
- **`Flag`** (`Fibre.lean`): the vertex links are flag simplicial complexes. Two squares with the same two edges at a vertex are equal. Three squares that pairwise share edges at a vertex are faces of exactly one cube.
- **`Acyclic`** (`Cube.lean`): the reduced integral homology of the cellular chain complex vanishes. The boundary map is written as a finite sum, and `acyclic_iff` proves that this agrees with the linear map `bd` used in the proofs.
- **`IsCAT0`** (`Hyp.lean`): the complex has a vertex and satisfies `Conn`, `LoopFree` and `Flag`. The name refers to the theorem that such a complex is CAT(0), which is not proved here.
- **`vg`** (`Hyp.lean`): the graph of vertices and edges of the complex.
- **`FlatRect`** (`Hyp.lean`): a flat rectangle with sides `a` and `b`, both at least one. It is a map from the grid points of the rectangle to the vertices. It sends unit squares to squares of the complex and preserves distances in `vg`.
- **`Hyp`** (`Hyp.lean`): Gromov's four-point condition for the distance in a graph. `Challenge.lean` shows it.

## Groups

- **`HypGroup`** (`Hyp.lean`): a hyperbolic group. `Challenge.lean` shows it.
- **`HasZ2`** (`Main.lean`): there is an injective homomorphism from the free abelian group of rank two.
- **`IsSurf`** (`Free.lean`): isomorphic to the fundamental group of a closed surface, orientable or not, given by its standard presentation. The sphere and the projective plane are included.
- **`IsFree`** (`Free.lean`): isomorphic to a free group, of any rank.
