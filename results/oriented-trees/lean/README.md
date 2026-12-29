# Lean companion

From this directory run `lake build` with [elan](https://github.com/leanprover/elan).
The toolchain file selects Lean 4.34.0. No Mathlib download is needed.
[Challenge.lean](Challenge.lean) checks the types of the statements below
and guards their axiom lists. Each uses `propext`, `Classical.choice` and
`Quot.sound`. The theorem arguments remain explicit assumptions.

## All finite oriented trees

[P18.lean](P18.lean) proves `Triad.Affine.p18` with the two algebraic
inputs described below. No bound on the number of leaves enters this
proof. The paper uses an arbitrary weak near-unanimity operation in
Sections 2–3. Lean selects a special one using the second hypothesis.
The following are useful places to start reading.

* `minimalLift` and `Marks.Lifted.route` lead from the affine quotient
  to an active vertex. `deepest` selects one of maximum depth.
  `impossible` constructs two walks there. The proof uses a special
  weak near-unanimity operation throughout.
* `Triad.Affine.outer` rules out the two walks ending no deeper than
  their start. It stops at a first return and uses
  `Return.Graph.matchedOfRigid` to establish the band condition.
  `Return.Graph.Frame.best` equates depth with the minimum number of
  color changes from a representative of the chosen root class.
  The class tree, the root and the comparison of depths are built
  inside the proof.
* [P18Graph.lean](P18Graph.lean) proves `Return.Graph.together` for
  a pair of walks ending at their original height with no intermediate
  return. They start along different edges and agree in height.
  `Matched` requires the equal minima for each signed height interval,
  in the component containing the starting vertex when it meets both
  extremes. The two endpoints then agree on whether they are the start.
  Truncating at the first return gives Lemma 2.

## The return induction

The same file gives two interfaces to the induction. The graph proof
builds the paths in `Pair.build` and proves separation in `From.separate`.
The more abstract `Return.returnTogether` takes path statistics and
metric data (`Bands`) instead. Both use `Return.returnLocal`. Here is how
the abstract inputs correspond to the paper.

1. In `Data`, index times from zero through `n`. The two Boolean indices
   choose a sign of height and a walk. Use the common heights and their
   negatives for `z`. Hold values constant beyond the time interval.
   Arc directions give `UnitStep`. Choose the sign making both first
   steps upward. Until the stop, each walk stays in its initial branch
   except for a possible final return, so every nonempty path starts
   upward. Both initial lengths vanish.
2. In `Trails`, use the unique simple path from the start to each
   position, padded at its endpoint. For a current level at or below
   the start, take the head, record and inside flag of Section 4.
   Unit steps force strict inequality before the first visit to the
   level. These maxima and their witnesses give `UpRecord`. For a higher
   level set head and record to that level and the flag to false as in
   `skip`. For `split` take the last common vertex of the two paths for
   one walk at the given times. Both closed suffixes lie on the simple
   path between the positions, hence on the intervening walk. A vertex
   strictly before its own endpoint must occur at a time other than
   that endpoint's time.
3. `Bands` asks for data only when both walks have a central visit at
   the same time. In the indicated sign take the band component of the
   start. Use the tree of classes from Section 3, its selected root and
   ordinary distance. The four-point inequality follows by counting
   edge cuts. Cuts separating one of four points contribute equally to
   all pair sums. Cuts separating two from two all give the same split.
4. `Low` describes a lower vertex in the component by its rooted path.
   `Central` says this path also avoids the upper level. Use the actual
   classes at both extremes, the central class elsewhere, and let
   `high` mean an upper vertex in the component. This gives `center`.
   A crossing from the central class gives `cross`, and equal depths
   give `sync`. If the upper level is absent, use a singleton tree and
   an empty upper set. Every low is central and no crossing is possible.
5. Define `meets` for all pairs by whether the simple path between the
   two positions hits a vertex of the central class. Section 3 gives
   `project` by projection of this path. A walk contains the simple path
   between its endpoints, giving `cover` even outside the band. For
   `other` the earlier vertex is strictly before the stop in the other
   branch. The path goes through the start. The head bound places its
   first lower vertex from there in the central class.

### What Lean proves from these inputs

`Transfer.change` and `Transfer.transfer` control changes of records and
reversal of heights. `Return.direction` and `Return.separation` use the
metric to rule out a first mismatch of records under the preceding
status conditions. `Return.ofTrails` assembles the local facts.
`Return.blockInduction` treats both signs together, and
`Return.returnTogether` specializes it at the starting level.

## Separate proof for trees with at most three leaves

[Triad.lean](Triad.lean) proves `Triad.Affine.triad` independently of
the return induction. This covers every oriented triad, with arbitrary
orientations and arm lengths, as well as paths and the singleton.
`Listed` supplies an exhaustive list of vertices. The arc relation
excludes opposite edges and loops. To supply `Rooted`, take distance
from each chosen root and the unique neighbor toward it.
[ThreeLeaves.lean](ThreeLeaves.lean) defines `Three` by counting vertices
of degree one.

## The algebra and the two steps outside Lean

`Poly E` uses all positive-arity idempotent operations preserving arcs.
[Taylor and MeetSD](Affine.lean) express the Taylor identities and the
meet-semidistributive law for congruences in all models of the algebra's
identities. In particular, the conclusion concerns the generated variety.
The passage from the idempotent algebra to all polymorphisms is by hand
as in Section 2 of the paper. Each Taylor term of the full algebra
induces an idempotent operation preserving arcs, hence a basic operation
of the reduct. All weak near-unanimity terms obtained for the reduct
remain terms of the full algebra. By Maróti and McKenzie, Theorems
1.1–1.2, Taylor supplies a WNU term and WNU terms in all sufficiently
large arities give congruence meet-semidistributivity. Thus Theorem 1
gives the full-algebra conclusion.

The complexity corollary in Section 1 is also outside Lean. Passing to
a core preserves the homomorphism problem and gives a subtree. On the
core, failure of Taylor gives NP-completeness. Otherwise Theorem 1 and
the bounded-width theorem give solvability by local consistency, or
equivalently bounded treewidth duality. The conclusion for all
polynomial-time cases assumes P differs from NP.

## Inputs to both proofs

Two hypotheses enter both proofs. Here is how to obtain them from the
literature. These deductions are by hand. For a carrier of size at most
one the identity x = y rules out failure of the congruence law, and the
unique binary operation satisfies the special WNU identities.

1. `FiniteDivisorTheorem` takes a finite idempotent algebra given by a
   finite list of operations including a Taylor witness. If meet
   semidistributivity fails, [Freese and Valeriote, Theorem 4.3 and
   Proposition 2.1](https://math.hawaii.edu/~ralph/Preprints/IJAC_1901_P41.pdf)
   (using Hobby and McKenzie, Theorem 9.10, for type omission)
   give a nontrivial strictly simple quotient of a subalgebra of type
   1 or 2. A projection fails the Taylor identity at its selected
   coordinate, leaving the idempotent reduct of a module up to term
   equivalence. Its additive group supplies the group in `Domain`.
   Extend the quotient map by zero off its domain. The quotient
   operations are additive and the idempotent module term `x - y + z`
   is a term of the quotient. Use the same term on representatives.
   Strict simplicity rules out a proper closed subset containing zero
   and a nonzero element. This gives `Domain.Divisor`.
   Lean proves the extension to an infinite signature in `fullDivisor`.
2. `SpecialWNUTheorem` applies to any finite digraph with a Taylor
   polymorphism. Keep just this operation. The variety it generates is
   locally finite since the free algebra on finitely many generators
   embeds in a finite set of term functions. [Barto and Kozik, Theorem
   1.3](https://arxiv.org/abs/1201.0557) give a weak near-unanimity
   term. [Maróti and McKenzie, Definition 4.6 and Lemma
   4.7](https://www.math.u-szeged.hu/~mmaroti/pdf/2008%20Weakly%20symmetric%20operations.pdf)
   give one for which the value `trace x y` on repeated x and one y
   satisfies `trace x (trace x y) = trace x y`. Terms preserve arcs by
   composition. This is the operation required in [Special.lean](Special.lean).
