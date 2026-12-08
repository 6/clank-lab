import Application
import Yannakakis
import Endpoint

namespace FieldGap

/-- A factorization of size n exists, and every factorization has size at least n. -/
example {I J : Type} {A : I → J → ℚ} {n : ℕ} :
    ExactRank A n ↔ HasSize A n ∧ ∀ m, HasSize A m → n ≤ m := Iff.rfl

example (d : HostData) (h : Checked d) :
    ExactRank (iterMatrix (retained realSeed (realD d)) (realW d) 833) 1686 ∧
    ExactRank (iterMatrix (retained seed d.D) d.w 833) 1687 := seed_gap d h

end FieldGap

/-- info: 'FieldGap.seed_gap' depends on axioms: [propext, Classical.choice, FieldGap.ckmsw_2017_theorem_3_1, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldGap.seed_gap

/-- info: 'FieldGap.extension_gives_factor' depends on axioms: [propext, Classical.choice, FieldGap.dvorakKolmogorov_equalityFarkas, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldGap.extension_gives_factor

/-- info: 'FieldGap.factor_gives_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldGap.factor_gives_extension

/-- info: 'FieldGap.endpoint_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldGap.endpoint_weights
