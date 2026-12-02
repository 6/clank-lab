# The signed-distance identity

Use Elan and run `lake exe cache get` followed by `lake build` from this directory. The toolchain file pins Lean 4.34.0 and the manifest pins Mathlib and its dependencies. The default target rebuilds the two proofs and the repeated-position example, checks the statements below and audits both theorems' axioms. Each uses `propext`, `Classical.choice` and `Quot.sound`.

[Challenge.lean](Challenge.lean) states the ordered-pair distance identity and the inertia inequality. A site carries a real position and two real weights. Each entire list of weights has total zero. On each consecutive gap the prefix weights are the sums through its left endpoint. Ties contribute gaps of length zero. The identity equates the mixed sum of distance times the two weights to minus twice the sum of gap length times the two prefixes. The bound controls the quadratic form in the paper by minus the sum of gap length times the sum of the two squared prefixes. [Definitions and proofs](SignedDistance.lean) · [Repeated-site calculation](RepeatedSiteControl.lean)

The paper proves the remaining geometric statements in writing. The rational computations test finite instances of those statements.
