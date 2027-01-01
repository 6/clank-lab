import NBody.Tight

/-!
# Choosing the distinguished pair
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i} {A E v R : ℝ} {q u : Config ι}

/-- A close pair meets no other close pair. -/
lemma Tight.alone {i j : ι} (hs : Safe hm A v q u) (h : Tight A v q i j) :
    (∀ b, Tight A v q i b → b = j) ∧ ∀ b, Tight A v q j b → b = i :=
  ⟨fun _ hb => hb.unique hs h, fun _ hb => hb.unique hs h.symm⟩

lemma diameter_le {i j k : ι} (h : diameter q i j k ≤ R) :
    ‖q j - q i‖ ≤ R ∧ ‖q k - q i‖ ≤ R ∧ ‖q k - q j‖ ≤ R := by
  simpa only [diameter, max_le_iff, and_assoc] using h

/-- In a close triple there is a pair which meets no close pair other than itself. Its second
member may have to be taken outside the triple. -/
lemma select_pair (hs : Safe hm A v q u) (hR : A * len v ≤ R) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (h : diameter q i j k ≤ R) :
    ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ‖q b - q a‖ ≤ R ∧ ‖q c - q a‖ ≤ R ∧
      (∀ x, Tight A v q a x → x = b) ∧ ∀ x, Tight A v q b x → x = a := by
  obtain ⟨h₁,h₂,h₃⟩ := diameter_le h
  by_cases hi : ∃ l, Tight A v q i l
  · obtain ⟨l,hl⟩ := hi
    obtain ⟨g₁,g₂⟩ := hl.alone hs
    by_cases hj : l = j
    · subst hj
      exact ⟨i,l,k,hij,hik,hjk,h₁,h₂,g₁,g₂⟩
    · exact ⟨i,l,j,hl.1,hij,hj,hl.2.le.trans hR,h₁,g₁,g₂⟩
  by_cases hj : ∃ l, Tight A v q j l
  · obtain ⟨l,hl⟩ := hj
    obtain ⟨g₁,g₂⟩ := hl.alone hs
    have hli : l ≠ i := by
      rintro rfl
      exact hi ⟨j,hl.symm⟩
    exact ⟨j,l,i,hl.1,hij.symm,hli,hl.2.le.trans hR,by rw [norm_sub_rev]; exact h₁,g₁,g₂⟩
  · exact ⟨i,j,k,hij,hik,hjk,h₁,h₂,fun x hx => absurd ⟨x,hx⟩ hi,fun x hx => absurd ⟨x,hx⟩ hj⟩

lemma center_far (p : PairMass) (x y z : Space) :
    ‖z - p.center x y‖ ≤ ‖z - x‖ + ‖y - x‖ := by
  have h : z - p.center x y = (z - x) - p.l • (y - x) := by
    unfold PairMass.center
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (p.left_norm _))

lemma center_size (p : PairMass) (q : Config ι) (i j k : ι) :
    ‖q k - p.center (q i) (q j)‖ ≤ 4 * ‖q‖ := by
  have h := center_far p (q i) (q j) (q k)
  have h₁ := norm_sub_le (q k) (q i)
  have h₂ := norm_sub_le (q j) (q i)
  have hi := norm_le_pi_norm q i
  have hj := norm_le_pi_norm q j
  have hk := norm_le_pi_norm q k
  linarith

end NBody
