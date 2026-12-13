# Lean proof

Run `lake build` here using the toolchain in [lean-toolchain](lean-toolchain).
The project uses the Lean standard library.

[Challenge.lean](Challenge.lean) gives the statements for direct comparison
with the paper. [Statement.lean](Statement.lean) defines the graph, the
orientation predicate and the directed Wiener index. The distance is the least
length of a walk when one exists, and zero otherwise. The zero-length walk
takes care of the diagonal. Deleting repetitions turns any shortest walk into
a shortest path.

[Result.lean](Result.lean) proves `KST.exact_minima` and
`KST.counterexample`, together with connectedness, the vertex count and the
edge count. [Cover.lean](Cover.lean) proves that every orientation of index at
most 8,161,011 is one of the eight triangle orientations or its reversal.
[Labels.lean](Labels.lean) proves that the finite checks on the labels suffice
to determine the shortest-walk lengths on the full graph.
[Values.lean](Values.lean) checks the labels and weighted sums by kernel
reduction. The [distance-check instructions](../checks/README.md) describe
how to regenerate the table and replay the exported proof.
