import Audit

/-! Integral matrices are triples of rows. The definitions of determinant, multiplication,
    the move relation and its finite paths are at the start of Reduction.lean.
    Checked, in Audit.lean, is the external certificate obligation. -/
open Gompf Gompf.Gram.Finite

example : tr X = 70 ∧ tr A₀ = 2 ∧ N A₀ = 3 := by decide
example : Twist X (mul Δ X) ∧ tr (mul Δ X) = 211 := by unfold Twist; decide

-- Spell out the objects and generators used below, with definitional checks.
example : X = ⟨⟨0,-2659,-3605⟩,⟨0,104,141⟩,⟨1,0,-34⟩⟩ := rfl
example : A₀ = ⟨⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,1⟩⟩ := rfl
example : Δ = ⟨⟨1,-1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩⟩ := rfl
example (A : M) : CS A ↔ det A = 1 ∧ det (minusId A) = 1 := Iff.rfl
example (A B : M) : Sim A B ↔
    ∃ P, (det P = 1 ∨ det P = -1) ∧ mul A P = mul P B := Iff.rfl
example (A B : M) : Twist A B ↔
    A.a.x = 0 ∧ A.b.x = 0 ∧ A.c.x = 1 ∧ (B = mul Δ A ∨ B = mul A Δ) := Iff.rfl
example (A B : M) : Step A B ↔
    CS A ∧ CS B ∧ (Sim A B ∨ Sim B A ∨ Twist A B ∨ Twist B A) := Iff.rfl

theorem separation {out : Flag → Prop} (cert : Checked out) :
    CS X ∧ CS A₀ ∧ ¬Path X A₀ :=
  main_of_checked cert

theorem trace_bound {out : Flag → Prop} (cert : Checked out) (B : M)
    (p : Path X B) : 70 ≤ max (tr B) (5 - tr B) :=
  endpoint (fill cert.book.atlas.estimates) p

/-- info: 'Gompf.Gram.Finite.main_of_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gompf.Gram.Finite.main_of_checked
/-- info: 'separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separation
/-- info: 'trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trace_bound

theorem reduction {out : Flag → Prop} (cert : Checked out) :
    CS X ∧ CS A₀ ∧ (∀ B, Path X B → 70 ≤ N B) ∧ ¬Path X A₀ :=
  ⟨(separation cert).1, (separation cert).2.1, trace_bound cert, (separation cert).2.2⟩

theorem estimates :
    (∀ A B f, Ray A B f → 70 ≤ N A → h A ≤ f.d →
      N A < N B → 30000 < N B → Dual A → Dual B) ∧
    (∀ A f, Has A f → 70 ≤ N A → Dual A → h A ≤ f.d → Mark f →
      ∃ s, (Small A s 1 ∧ Mark s) ∨ (Small A s 3 ∧ ReverseThree A s)) ∧
    (∀ A f s g, Has A f → 30000 < N A → Dual A → f.d ≤ h A →
      ¬Mark f → Small A s g → g = 1 ∧ s = f) :=
  ⟨fun _ _ _ => Gram.liftDual, fun _ _ => Gram.largeMark, fun _ _ _ _ => Gram.pair⟩

/-- info: 'reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduction
/-- info: 'estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms estimates
