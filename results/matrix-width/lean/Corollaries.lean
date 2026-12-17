import PublishedLower

namespace Challenge.Questions
open Width Matrix

def Three44 (n : ℕ) : Prop :=
  ∀ f : F, ¬ Identity n f → ¬ Central n f →
    ∀ T : MatrixN n, trace T = 0 → freeRepresent f T 3

def Three46 (n : ℕ) : Prop :=
  ∀ f : F, ¬ CyclicIdentity n f → ¬ Central n f →
    ∀ T : MatrixN n, freeRepresent f T 3

theorem negative (I : LowerInputs) {n q : ℕ} (hn : 8 ≤ n) (odd : Odd q)
    (size : n = 2*q ∨ n = 4*q) :
    ¬ Three44 n ∧ ¬ Three46 n ∧ ¬ Bound46 3 := by
  obtain ⟨g,_,_,_,_,i,c,y,T,z,bad⟩ := both_fail I hn odd size
  exact ⟨fun h => bad ⟨3,le_rfl,h _ i c T z⟩, fun h => bad ⟨3,le_rfl,h _ y c T⟩,
    fun h => bad (h n (by omega) _ y c T)⟩

theorem lower_family (I : LowerInputs) (J : Inputs) {n q : ℕ} (hn : 8 ≤ n)
    (odd : Odd q) (size : n = 2*q ∨ n = 4*q) : ¬ freeBound n 3 := by
  obtain ⟨g,_,_,_,_,_,c,y,T,_,bad⟩ := both_fail I hn odd size
  exact fun h => bad (h _ T ⟨5,J.bs n (by omega) _ y c T⟩)

/-- info: 'Challenge.Questions.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms negative
/-- info: 'Challenge.Questions.lower_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_family

end Challenge.Questions
