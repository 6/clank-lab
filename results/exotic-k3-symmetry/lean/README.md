# Lean proofs of three lemmas

With [elan](https://github.com/leanprover/elan) installed, run `lake build` in this directory. The project uses Lean 4.34.0 and no other library.

| Paper | Lean |
| --- | --- |
| Lemma 7, the group form of the local lemma | `ExoticK3.localLemma` in [Gluing.lean](Gluing.lean) |
| Lemma 8 (i), distance to another family, for integers | `ExoticK3.awayOther` in the same file |
| Lemma 8 (ii), distance to the same family, for integers | `ExoticK3.awayOwn` in the same file |
| Lemma 14, the coefficients of a basic class | `ExoticK3.coefficient` in the same file |

[Challenge.lean](Challenge.lean) states each of these again in full and lists the definitions. The build fails if a statement differs or if a proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

How the statements correspond:

- `Grp G` is a group given by an associative product, a left identity and left inverses. The right-hand laws are proved.
- `alt n u v` is the alternating word with `n` letters that begins with `u`, written [u, v] with index n in the paper, and `pow c n` is the power of `c`.
- `Signed x y` means that `x` is `y` or its inverse. Each use has its own sign.
- The odd number q is `2*g+1`, for every natural number `g`. The names `l`, `a`, `z` stand for λ, a′, z, and the primed names for the letters with index 1 in the paper.
- In Lemma 8 the conclusion |t| > 2r is written as `2*r < t ∨ t < -(2*r)`. `H` is the period, which is π in the application.

Not in Lean: Theorem 1; Lemma 8 (iii), which is the same statement for real numbers; the presentation of the torus knot group and its longitude; van Kampen's theorem and its uses; and all of the geometry. The paper proves these by hand or quotes them from the literature.
