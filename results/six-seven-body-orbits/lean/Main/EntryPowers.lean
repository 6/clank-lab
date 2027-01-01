import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-! Appendix E, checking the entry powers. Allow additive errors in the
logarithmic constraints. No exact equality of comparable scales is used. -/
namespace SixSeven.Entry

def Qclass (k f ε : ℝ) : Prop :=
  (7/8 - ε ≤ k ∧ -ε ≤ f) ∨
  (5/8 - ε ≤ k ∧ 2*(1-k) - ε ≤ f) ∨
  (1/4 - ε ≤ k ∧ 3*(1-k) - ε ≤ f)

theorem Q_power {r k f ε : ℝ} (hε : ε ≤ 1/1000)
    (hr : r ≤ 1 + ε) (hc : Qclass k f ε) :
    3*r-5*k-f ≤ -0.49 := by
  rcases hc with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

def Sclass (r z k f ε : ℝ) : Prop :=
  (7/8 - ε ≤ k ∧ -ε ≤ f) ∨
  (5/8 - ε ≤ k ∧ k ≤ 7/8 + ε ∧ 2*(1-k) - ε ≤ f ∧
    (r ≤ k + ε ∨ z ≤ max (1/8) (3*k - 2*r) + ε)) ∨
  (1 - ε ≤ r ∧ k ≤ 7/8 + ε ∧ 6 - 3*max (2*k) (k+z) - ε ≤ f)

def saving (r z g ε : ℝ) : Prop :=
  2*r - ε ≤ g ∨ 3*z - 3*max 0 (1/4-z) - ε ≤ g

/-- The smaller exponent has a uniform negative margin. The slow case
can take the second saving with zero gain at z = 1/8. -/
theorem S_power {r z k f g ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/1000)
    (hz : 1/8 - ε ≤ z) (hzr : z ≤ r + ε) (hr : r ≤ 1 + ε)
    (hret : f ≤ 1/4 + z + ε) (hc : Sclass r z k f ε) (hg : saving r z g ε) :
    min (4*r+2*z-5*k-f) (4*r+2*z-5*min k r-f-g) ≤ -1/10 := by
  have hgain : 2*z - g ≤ 1/4 + 5*ε := by
    rcases hg with h|h
    · linarith
    · rw [max_def] at h
      split at h <;> linarith
  rcases hc with ⟨hk,hf⟩ | ⟨hk,hu,hf,hs⟩ | ⟨hr',hu,hf⟩
  · rcases le_total r (3/8) with h|h
    · exact (min_le_left _ _).trans (by linarith)
    · apply (min_le_right _ _).trans
      rw [min_def]
      split <;> linarith
  · apply (min_le_right _ _).trans
    rcases hs with h|h
    · rw [min_def]
      split <;> linarith
    · rw [min_def]
      split
      · rw [max_def] at h
        rcases hg with ho|ho
        · split at h <;> linarith
        · rw [max_def] at ho
          split at ho <;> split at h <;> linarith
      · linarith
  · apply (min_le_right _ _).trans
    rw [min_eq_left (show k ≤ r by linarith)]
    rw [max_def] at hf
    rcases hg with ho|ho
    · split at hf <;> linarith
    · rw [max_def] at ho
      split at ho <;> split at hf <;> linarith

end SixSeven.Entry
