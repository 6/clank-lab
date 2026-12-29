import StarDone

/-!
# Audit of the final theorem: it rests on exactly Lean's three standard axioms
-/

/-- info: 'StarGame.regular_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.regular_partition

/-- info: 'StarGame.breaker_wins_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.breaker_wins_all
