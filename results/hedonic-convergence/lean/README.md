# Reading the theorem

Start with [Challenge.lean](Challenge.lean). A state is a function from players to labels. The move test checks strict gain and weak consent at the destination. The argument of `universal` is a Boolean. The value `true` restricts the weights to nonnegative values. The value `false` permits all real weights. Size zero is unused.

The comparison theorem follows by definitional equality from `Club.result` in [Result.lean](Result.lean). The hospitable case includes the signed conclusion again. The examples check constant and fractional coefficients and an admission from two singletons.

- [Core.lean](Core.lean) defines the model, finite ascent and the hospitable reduction. [SignedCore.lean](SignedCore.lean) adds the unrestricted real case.
- [MoveFacts.lean](MoveFacts.lean) and [BinaryPotential.lean](BinaryPotential.lean) handle changes of coalition and potential. The fractional bound uses the potential multiplied by the square of the player count.
- [CyclePadding.lean](CyclePadding.lean) adds stationary players. [NeutralCycles.lean](NeutralCycles.lean) checks the pair and triple cycles. [SteepCycle.lean](SteepCycle.lean) clears denominators and checks polynomial coefficients for every move of the signed cycle using kernel reduction.

The toolchain pins Lean 4.34.0 and the Lake manifest pins Mathlib and its dependencies. The build guards the output of `#print axioms Challenge.convergence`. The list is `propext`, `Classical.choice`, `Quot.sound`.
