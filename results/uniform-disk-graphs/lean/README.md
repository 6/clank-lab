# Lean notes

The package needs the Lean version in `lean-toolchain` and the Mathlib commit in
`lake-manifest.json`. `lake build` checks all files. `Challenge.lean` restates the main theorem in
full, and fails to build if the proof uses an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

## Statements

| Paper | Lean name | File |
| --- | --- | --- |
| Theorem 1 | `DiskGraphs.handlebody_thin` | `Statements.lean` |
| Corollary 2 | `DiskGraphs.handlebody_hyperbolic` | `Statements.lean` |
| Proposition 3 | `DiskGraphs.handlebody_drawing` | `Statements.lean` |
| Theorem 4(i) | `DiskGraphs.connected_of_pictures` | `Rule.lean` |
| Theorem 4(ii) | `DiskGraphs.thin_of_pictures` | `Rule.lean` |
| Theorem 5 | `DiskGraphs.surgery_of_picture` | `Rule.lean` |
| Lemma 6 | `DiskGraphs.stage_persist` | `Statements.lean` |
| Lemma 7 | `DiskGraphs.stage_crossing_unique` | `Statements.lean` |
| Proposition 8 | `DiskGraphs.stage_pair` | `Statements.lean` |
| Lemma 9 | `DiskGraphs.area_le` | `Filling.lean` |
| Theorem 10 | `DiskGraphs.thin_of_surgery` | `ThinTriangles.lean` |
| Lemma 12 | `DiskGraphs.closed_surface_general_position` | `Statements.lean` |
| Lemma 13 | `DiskGraphs.handlebody_bounds` | `Statements.lean` |
| Lemma 15 | `DiskGraphs.four_point` | `FourPoint.lean` |
| Lemma 17 | `DiskGraphs.Example.hasPictures` | `Example.lean` |
| Section A.6, conditions 1 to 23 | fields of `DiskGraphs.Picture` | `Picture.lean` |
| Condition 23, parts (a) to (h) | fields of `DiskGraphs.Drawing.Disk` | `Picture.lean` |

`Statements.lean` has these eight statements with the hypotheses that they have in the paper. Each
follows from a more general theorem, which does not need all of them:

| In `Statements.lean` | From | More general because |
| --- | --- | --- |
| `handlebody_thin`, `handlebody_hyperbolic`, `handlebody_drawing` | `uniformly_thin`, `uniformly_hyperbolic`, `pictures` in `Handlebody.lean` | `M` is any compact smooth 3-manifold, and `i` maps the closed surface `S` onto a union of components of its boundary |
| `handlebody_bounds` | `essential_bounds` in `Collar.lean` | the same |
| `closed_surface_general_position` | `general_position` in `Generic.lean` | `S` need not be compact, connected or oriented |
| `stage_persist` | `Pair.persist` in `Process.lean` | the sets of cuts need only satisfy `Inv`, and `v` and `w` may be any two different vertices |
| `stage_crossing_unique` | `crossing_unique` in `Leaves.lean` | the set of cuts need only satisfy `Inv` |
| `stage_pair` | `pair_of_moved` in `Rule.lean` | the guide need not be in `A` |

A handlebody of genus `g` is defined there as in the paper: a 3-manifold homeomorphic to the product
of a disk with `g` round holes and an interval (`IsHandlebody`).

## The hypotheses can be met

For Lemmas 6 and 7 and Proposition 8 this is proved in `Deep.lean` (`Deep.persists`, `Deep.leaves`,
`Deep.moved`). It has a drawing in which the cuts move a curve of the member `M` to a distance of at
least `L` from `M`, for any `L ≥ 1`. The three members other than the guide have `2 ^ L - 1` cuts each.
`Challenge.lean` states the case `L = 10`.

For the statements about handlebodies and surfaces there is an example, but no proof in Lean that
it meets the hypotheses. Let `q(w)` be the product of `(3g + 2)² - |w|²` and of `|w - 3k|² - 1` for
`k = 1, …, g`. Then `M = {(w, t) ∈ ℂ × ℝ : t² ≤ q(w)}` is a smooth handlebody of genus `g`. The
points `w` with `q(w) ≥ 0` are the disk with `g` holes, and `t² - q(w)` has no critical point on the
surface `t² = q(w)`. The surface `S` is the boundary of `M`, with `i` the inclusion. The segment of the real axis
from `-(3g + 2)` to `2` is an arc in the holed disk, and the part of `M` over it is a disk. The boundary of
this disk is a meridian: it crosses the circle `|w - 3| = 1`, `t = 0` on `S` exactly once, so it is
essential. The twelve facts hold for `S` and `M` because they are theorems. For Lemma 13 take this
meridian as the curve. For Lemma 12 take `S`, which is closed and orientable, with any closed curves.

The nested chains in the proof of Proposition 8 are in `Nested.lean`. The end of that proof, in
Appendix B of the paper, is `propagate` in `Disks.lean` and `matched_next` in `Nested.lean`. `Example.lean` gives drawings for all finite families in a graph
on four vertices.

The proof of Proposition 3 follows Appendix A of the paper:

| Topic | Files |
| --- | --- |
| Definitions and hypotheses | `Surface.lean` |
| Covers, the two sides of a curve, parity | `Cover`, `Sides`, `Count`, `Share`, `Per` |
| The strip along the guide, places, labels | `Band`, `Push`, `Step`, `Strip`, `Guided`, `Interp`, `Param`, `Turn`, `Arcs`, `Exists`, `Scene` |
| Dehn's lemma for continuous curves, sides of trivial curves | `Collar`, `TrivialSides` |
| General position, curves in minimal position | `Generic`, `Regular` |
| The drawn curves | `Region`, `Drawn`, `Lift`, `Where`, `Flat`, `Signs`, `Pass`, `Class` |
| The 23 conditions | `Known`, `Cuts`, `Holo`, `Shift`, `Parent`, `Guide`, `Cross`, `Arc`, `Pair`, `Inside`, `Trivial`, `Disk` |
| All together | `Handlebody.lean` |

## What Lean assumes

The main theorem has thirteen hypotheses about the handlebody `M` and its boundary `S`,
stated in `Surface.lean`. They are twelve facts, since `us` and `um` are one theorem for `S` and for
`M`. All are published theorems.

| Hypothesis | Published theorem |
| --- | --- |
| `ge : GenericDense S` | W. M. Goldman, *Invariant functions on Lie groups and Hamiltonian flows of surface group representations*, Section 5.5 |
| `sa : SmoothApproximation S` | B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Section 1.2.2 |
| `mc : MinimalCrossing S` | M. de Graaf and A. Schrijver, *Making curves minimally crossing by Reidemeister moves*, Theorem 1 |
| `bc : BigonCriterion S` | the book of Farb and Margalit, Proposition 1.7 (forward direction) |
| `bl : BigonLift S` | the same book, Lemma 1.8 |
| `tb : TrivialBounds S` | D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Theorem 1.7 |
| `sr : SmoothRepresentative S` | the book of Farb and Margalit, Theorem 1.2 and Propositions 1.3 and 1.6 |
| `ai : AmbientIsotopy S` | the paper of Epstein, Theorem 2.1 |
| `co : HasCollar` of the boundary of `M` | A. Hatcher, *Algebraic Topology*, Proposition 3.42 |
| `dehn : DehnLemma M` | J. Meier and E. Scott, *An equivariant Laudenbach–Poénaru theorem*, Theorem 3.4 (arXiv version), for the trivial group |
| `tn : TubularNeighborhood M` | M. W. Hirsch, *Differential Topology*, Theorem 4.6.3 and Corollary 4.2.5 |
| `us`, `um : HasUniversalCover` | the book of Hatcher, Section 1.3 |

Meier and Scott credit the theorem behind `dehn` to W. H. Meeks and S.-T. Yau and quote it in the
wording of A. L. Edmonds, *A topological proof of the equivariant Dehn lemma*. Edmonds works with
piecewise linear manifolds, curves and disks. The smooth form with a neat disk is the one of Meier
and Scott. We rely on the arXiv version of their paper and have not seen the published one.

`ge` and `sa` together give general position: `general_position` in `Generic.lean` proves that every
finite family of closed curves is homotopic to a regular system (`GeneralPosition`). In `ge`, a
neighborhood is one in the compact-open topology. Goldman has a finer one, so his statement is
stronger.

`GeneralPosition` and `mc` use the definition of a regular system in the paper of de Graaf and Schrijver.
`mc` and `ai` are stated only for curves that are not null-homotopic. `bc` assumes only the
forward direction of Proposition 1.7 (minimal position implies no bigon): minimizing crossings over
all closed curves with multiplicity implies minimizing common points over simple closed curves, and
an empty-interior bigon is in particular a bigon in the book's sense. A bigon in `bc` and `bl` has
no points of the two curves in its interior, like the innermost disk in the proof of Lemma 1.8 in
the book. `sr` is stated only for essential curves, as in the source. A geodesic is smooth with constant
nonzero speed. `dehn` gives a smooth disk that
meets the boundary of `M` exactly in its own boundary and is not tangent to it there (`NeatDisk`), and
`tn` gives its product neighborhood. `Collar.lean` joins them: `bounds_of_neat` shows that the
neighborhood meets `S` in the part over the boundary circle, and `essential_bounds` proves the
conclusion for essential continuous curves.

The map `i` is a smooth embedding: a topological embedding (`hi`) that is smooth (`hs`) with
injective derivative (`hd`).

The hypotheses hold when `M` is a compact connected orientable smooth 3-manifold and `S` is one component of its
boundary, of genus at least two. The general theorem `uniformly_thin` says that `S` and `M` are compact and smooth. It
does not name the genus, the orientations and the connectedness, since it uses them only through
the hypotheses. In particular, `us` gives a continuous map from a
simply connected space onto `S`, so it holds only if `S` is connected, and `um` in the same way only
if `M` is.

## What Lean does not check

Lean does not check that the hypotheses hold for a handlebody. This rests on the published
theorems.

The main theorem also assumes that `diskGraph` has a vertex. For handlebodies of genus at least
two, the paper cites this fact from S. Cho, Y. Koda and J. H. Lee (Lemma 14).

The steps of the proofs printed in the paper are not all statements in Lean.

The vertices of `diskGraph` are curves up to free homotopy, as in the paper. Many papers take curves
up to isotopy. The two agree by Proposition 1.10 of Farb and Margalit.

## A second kernel

The proof can be replayed without Lean's own kernel. Export it with
[lean4export](https://github.com/leanprover/lean4export) and check the output with
[nanoda](https://github.com/ammkrn/nanoda_lib):

```sh
lake env lean4export Challenge -- DiskGraphs.handlebody_thin DiskGraphs.handlebody_hyperbolic \
  DiskGraphs.handlebody_drawing DiskGraphs.handlebody_bounds \
  DiskGraphs.closed_surface_general_position DiskGraphs.stage_persist \
  DiskGraphs.stage_crossing_unique DiskGraphs.stage_pair DiskGraphs.Deep.moved \
  DiskGraphs.Deep.persists DiskGraphs.Deep.leaves DiskGraphs.uniformly_thin \
  DiskGraphs.uniformly_hyperbolic DiskGraphs.pictures DiskGraphs.thin_of_pictures \
  DiskGraphs.connected_of_pictures DiskGraphs.four_point \
  DiskGraphs.Example.hasPictures DiskGraphs.Example.really_cut > out.export
```

Then run nanoda on `out.export` with a configuration that permits only the three axioms above.
