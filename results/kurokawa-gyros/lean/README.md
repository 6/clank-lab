# Checking the proof

From this directory, run `lake exe cache get` and `lake build` with
[elan](https://github.com/leanprover/elan) and Git installed. The toolchain is
Lean 4.34.0 and the manifest pins Mathlib at
`5ed2965256430c3649e86755f9576b54eca72435`.

Start with [Challenge.lean](Challenge.lean). It states the three results of
the paper with every definition written out and checks that each proof uses
exactly `propext`, `Classical.choice` and `Quot.sound`. The build treats
warnings as errors.

| Paper | Lean |
| --- | --- |
| Theorem 1 | `Gyro.finite_singular_settings` in [Gimbal.lean](Gimbal.lean) |
| Theorem 2 | `Gyro.angles_constant` in [Gimbal.lean](Gimbal.lean) |
| Corollary 3 | `Gyro.kurokawa_conjecture` in [Gimbal.lean](Gimbal.lean) |
| The derivative of the momentum is `g × h` | `Gyro.hasDerivAt_momentum` in [Gimbal.lean](Gimbal.lean) |
| The standard pyramid is of independent type | `Gyro.pyramid_independent` in [Gimbal.lean](Gimbal.lean) |
| Two gyros with a common axis | `Gyro.parallel_axes_infinite` in [Gimbal.lean](Gimbal.lean) |

[GyroFibres.lean](GyroFibres.lean) holds the main argument, with singular
settings described by determinants. `Gyro.finite_singular_fibre` is the
finiteness statement. Its proof has these steps.

1. `not_integral` and `outside`: an infinite set of settings gives a coordinate
   that is transcendental over the reals in a field of germs of sequences, and
   a valuation ring that contains the reals but not that coordinate.
2. `rescale`: dividing by the largest coordinate and reducing modulo the
   maximal ideal gives a nonzero solution of the equations at infinity.
3. `separated` and `no_infinity`: for pairwise nonparallel axes there is no
   such solution. The paper proves this step with complex eigenvectors, the
   Lean file with dot products and triple products.

`Gimbal.lean` passes from torques that do not span space to determinants, and
from constant momenta to constant gimbal angles.
