# Lean proof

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
| Theorem 1 | `UniversalLines.trivial_type` | `Challenge.lean` |

`Challenge.lean` restates every definition it uses. `height a v t₁ t₂ t₃ i` is
the determinant whose columns are the point of the line at the parameter with
index `i` and the three directions. `IsUniversal I a v σ` says that for all
`t₁ < t₂ < t₃` in `I` the heights are strictly increasing in the order given by
`σ`. The indices are 0, 1, 2, so `1` is the type 123 and `Equiv.swap 0 2` is
the type 321. The set `I` is any nonempty open set of real numbers. The file
also checks the definitions on the lines through $(t,0,0,0)$ in direction
$(1,t,t^2,t^3)$, for $t>0$, whose type is the identity.

## Axioms

The build checks that the theorem uses no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. No cited theorem is assumed.

## Where the steps are

| Step in Section 2 of the paper | Lean | File in `BKP/` |
|---|---|---|
| Independence of four directions | `fourIndep_of_universal` | `Algebra.lean` |
| Crossing and touching, (1) | `normalForm` | `NormalForm.lean` |
| Countably many corners of a plane curve | `planar_countable` | `Planar.lean` |
| Smooth parameters are dense | `smooth_dense` | `Density.lean` |
| Touching gives tangency, (2) | `touch` | `Touch.lean` |
| Increasing spans become constant | `stabilize` | `Stabilize.lean` |
| A hyperplane through the tangent is not crossed | `no_cross` | `Touch.lean` |
| Conclusion | `core` | `Core.lean` |

The files `Endpoint.lean` and `Checks.lean` state the theorem for a bounded open
interval and check the axioms of the main steps. In `Core.lean` the trivector
$S(s)$ of the paper is replaced by a pair of a bilinear and a linear form with
the same values.
