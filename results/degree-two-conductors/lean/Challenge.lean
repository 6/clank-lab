import Final

/-! Headline statement. `Data`, `Data.valid`, `Occurs`, `Allowed` and `Claim` are
written out in `Reduction.lean`; `Obligations` (in `Final.lean`) holds the two
hypotheses proved on paper; `KPR_Lemma6` (in `Assembly.lean`) is the one
cited-input axiom. -/

example : KPR.Obligations → KPR.Claim := KPR.main_of_obligations

/-- info: 'KPR.main_of_obligations' depends on axioms: [propext, Classical.choice, KPR.KPR_Lemma6, Quot.sound] -/
#guard_msgs in #print axioms KPR.main_of_obligations
