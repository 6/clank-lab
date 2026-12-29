import MakerWins

/-! Axioms of the theorems of `MakerWins.lean`. -/

/-- info: 'StarGame.maker_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.maker_triangle

/-- info: 'StarGame.exists_obeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.exists_obeys

/-- info: 'StarGame.maker_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.maker_wins

/-- info: 'StarGame.maker_wins_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.maker_wins_large

/-- info: 'StarGame.threshold_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms StarGame.threshold_of

/-- Without Breaker's pairs Maker wins on three vertices, -/
example : ¬ StarGame.BreakerWins 3 0 := StarGame.maker_wins (by norm_num)

/-- and with bias 10 on 68 vertices. -/
example : ¬ StarGame.BreakerWins 68 10 := StarGame.maker_wins (by norm_num)
