# Lean proof

The project uses Lean 4.34.0 and Mathlib at commit
`5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

## Statements

| Paper | Lean | File |
|---|---|---|
| Theorem 1(a) | `GasullProblemOne.degree_two` | `Challenge.lean` |
| Theorem 1(b), and Gasull's Problem 1 | `GasullProblemOne.gasull_problem_one` | `Challenge.lean` |
| Proposition 2 | `Gasull.multiplier_one` | `Gasull/Multiplier.lean` |

`Challenge.lean` restates every definition it uses. `rigid F` is the vector
field $(-y+xF,\ x+yF)$. A set `γ` satisfies `IsPeriodicOrbit V γ` if it is the
image of a solution defined for all times that has a positive period and is not
constant. It satisfies `IsLimitCycle V γ` if, in addition, some open set
contains it and contains no other periodic orbit. `encard` counts the elements
of a set and is infinite for an infinite set.

## Axioms

The build checks that these three theorems use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. No cited theorem is assumed.

## Where the steps are

The names in the files differ from the paper in two places. The normal form
parameters $\beta,\kappa,\lambda$ are `b`, `k`, `l`, and `M`, `C` are `lin`,
`quad`.

| Step | Files |
|---|---|
| Periodic orbits and the scalar equation | `Plane`, `Sol` |
| Reduction to the normal form | `Scalar`, `Bound` |
| $A$, $B$ not both positive or both negative | `Opposite` |
| The two half turns and the bound $a\kappa>-\beta$ | `Arcs` |
| $\lambda\ge0$: every closed solution repels | `Static`, `Upper`, `Clock`, `Expand` |
| Multiplier one: new time and pairing | `Normal`, `Slope`, `Branches`, `Neutral` |
| Multiplier one: the inequalities (4) | `Order`, `Ordering` |
| Multiplier one: the integral, and Proposition 2 | `Curvature`, `Multiplier` |
| Solutions depending on a parameter, and counting | `Flow`, `Family`, `Count` |
| A system with exactly two limit cycles | `Curves`, `Two` |
