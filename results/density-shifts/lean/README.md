# Checking the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from this directory.

```sh
lake exe cache get
lake build
```

The project uses Lean 4.34.0. The [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. The default build checks [Challenge.lean](Challenge.lean), which writes out every definition with Mathlib's notions, restates the results and compares their axioms with `propext`, `Classical.choice` and `Quot.sound`.

## From the paper to Lean

| Paper | Declaration in `Challenge.lean` | Proved in |
| --- | --- | --- |
| Theorem 1 | `not_soficGeneral`, and `not_sofic` for nearest-neighbor shifts | [DensityShiftD/Main.lean](DensityShiftD/Main.lean) |
| Lemma 2 | `gluing` | [DensityShiftD/CutPaste.lean](DensityShiftD/CutPaste.lean) |
| Lemma 3 | `tests` | [Steps.lean](Steps.lean), from [DensityShiftD/Params.lean](DensityShiftD/Params.lean) for dimension at least 3 and [DensityShift/Params.lean](DensityShift/Params.lean) for the plane |

`S d a` is the density shift: the maps from integer points to `Bool` with at most `n ^ a` values `true` in every cube of side `n ≥ 1`, where the power is the real power. `SoficGeneral` allows any finite alphabet, any finite set of forbidden finite patterns and any block code with a finite window. [DensityShiftD/General.lean](DensityShiftD/General.lean) proves that it agrees with the nearest-neighbor form `Sofic`. The file also checks that the unmarked configuration satisfies every bound and that the shift is sofic when `a ≥ d`.

## The construction in dimension at least 3

| File in `DensityShiftD` | Content |
| --- | --- |
| [Lattice.lean](DensityShiftD/Lattice.lean) | The lattice, its separation and its counts on lines and in boxes |
| [Switch.lean](DensityShiftD/Switch.lean) | The two states of a switch and their effect on a cube |
| [Boxes.lean](DensityShiftD/Boxes.lean) | Sums of a periodic function over cubes, and removing points evenly |
| [Par.lean](DensityShiftD/Par.lean), [Base.lean](DensityShiftD/Base.lean), [Exist.lean](DensityShiftD/Exist.lean) | The sizes, the periodic configuration and its existence |
| [Config.lean](DensityShiftD/Config.lean), [Assembly.lean](DensityShiftD/Assembly.lean) | The configurations `Z(x,y)`, the counts for every side and the family of tests |
| [Numeric.lean](DensityShiftD/Numeric.lean), [Ineq.lean](DensityShiftD/Ineq.lean), [Params.lean](DensityShiftD/Params.lean) | Convexity, inequalities for smaller cubes and the choice of constants |
| [Planar.lean](DensityShiftD/Planar.lean), [Reduction.lean](DensityShiftD/Reduction.lean) | The plane as the case of dimension 2 |

## The plane

The folder [DensityShift](DensityShift) has the same structure for squares in the plane, with the six-cell switches described at the end of Section 3 of the paper. The columns of a switch are adjacent. Its three low rows and its three high rows are `m` apart, and `L` is the distance from a low row to the corresponding high row.
