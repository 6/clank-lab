import Threshold

/-!
# Audit of the threshold: it rests on exactly Lean's three standard axioms
-/

/-- info: 'StarGame.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.threshold

/-- info: 'StarGame.bias_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.bias_tendsto
