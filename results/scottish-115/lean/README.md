# Checking the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from this directory.

```sh
lake exe cache get
lake build
```

The project uses Lean 4.34.0. The [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. The default build checks [Challenge.lean](Challenge.lean), which imports the proof and restates the conclusions directly using Mathlib's homeomorphisms, iterates and density. The guards in [Scottish115.lean](Scottish115.lean) compare the axiom lists with `propext`, `Classical.choice` and `Quot.sound`. All three final theorems are unconditional.

## From the paper to Lean

Read the types in [Statement.lean](Scottish115/Statement.lean) in the namespace `Scottish115`. A full orbit takes the union of the iterates of a map and of its inverse. The exponent is a natural number in each branch, so time zero is allowed.

| Paper | Declaration | Conclusion |
| --- | --- | --- |
| Theorem 1 | `scottish115 : Claim` | A minimal homeomorphism on each space. The maps are chosen separately. |
| Theorem 2 | `fixed_origin : Extension` | A homeomorphism fixing zero with every other orbit dense in all of space, and a minimal homeomorphism on the punctured space agreeing with it there. |
| Lemma 3 | `sphere : SphereClaim` | Any two specified points on the unit three-sphere can be fixed, with all other full orbits dense. The two points can coincide. |

[Restriction.lean](Scottish115/Restriction.lean) transfers the sphere dynamics to the open chart. Take the same mark twice to remove just infinity. For the extension take the second mark at the image of zero. The two witnesses in `Extension` are related by pointwise equality on the subtype. Restricting gives the second half of `Claim`.

## How the sphere proof works

[Setup.lean](Scottish115/Setup.lean) defines the finite tests. We measure distance between two homeomorphisms by the larger of the two uniform distances, one for maps and one for inverses. Each stage uses a conjugate of a finite-order scalar rotation on the unit sphere in two complex coordinates. At each mark there is a path to its image whose translates at times −2, −1, 0 and 1 stay within radius *r* of the mark. The [initial map](Scottish115/Initial.lean) is the identity with *r* = 1/20.

1. [Fibres.lean](Scottish115/Fibres.lean) spreads the circles of the action using three shears. The current finite map stays the same. [Geometry.lean](Scottish115/Geometry.lean) uses this freedom to make every circle meet every ball of radius ε/8. A rational rotation gives segments of at most *N* steps hitting every ball of radius ε/4 in each direction. We can choose the period greater than 8*N* + 32.
2. [Finish.lean](Scottish115/Finish.lean) proves the thin tube construction. [Preparation.lean](Scottish115/Preparation.lean) uses the tubes to choose a comparison map *G*, a closed set *S* and a time bound *N*. From each point in the compact test set, some direction avoids *S* through time *N*. In both directions the segments for *G* meet every ball of radius ε/2.
3. [Stability.lean](Scottish115/Stability.lean) gives a single positive tolerance ρ. It works for **every** homeomorphism whose two single steps agree with those of *G* off *S*. Within ρ of any such homeomorphism, each test point has a segment hitting every ball of radius ε. The direction can depend on the point.
4. Only now does [Iteration.lean](Scottish115/Iteration.lean) choose the next radius *t*, with 12*t* < ρ and *t* < *r*/2. The preparation works for arbitrarily small *t*. It gives the next map at distance less than 6*r* from the current one and short paths at radius *t*. [Limit.lean](Scottish115/Limit.lean) bounds the remaining change by 12*t* and proves that the two uniform limits are inverse to each other.

The test at stage *n* takes ε = 1/(*n* + 1) and all points at distance at least ε from both marks. The radius satisfies 10*r* < ε. As the tests get finer, every unmarked point eventually qualifies at every stage. All its visits use the same limiting homeomorphism, even when the directions differ between tests.
