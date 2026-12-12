import CyclicResultants.Base
import Mathlib.Tactic.Ring

/-! Calculus in a valued field. Small means membership in the maximal ideal. -/
noncomputable section
namespace SZ.Local
variable {K E : Type} [Field K] [Field E] {O : ValuationSubring E}
  {x y z : E} {j : K →+* E}

lemma integral (h : x ∈ O.nonunits) : x ∈ O :=
  (O.valuation_le_one_iff _).mp ((O.mem_nonunits_iff.mp h).le)

lemma small_mul (h : x ∈ O.nonunits) (k : y ∈ O) : x * y ∈ O.nonunits := by
  rw [O.mem_nonunits_iff, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr k))
    (O.mem_nonunits_iff.mp h)

lemma mul_small (h : x ∈ O) (k : y ∈ O.nonunits) : x * y ∈ O.nonunits := by
  rw [mul_comm]
  exact small_mul k h

lemma not_one (O : ValuationSubring E) : (1 : E) ∉ O.nonunits := by
  simp [O.mem_nonunits_iff]

lemma tiny_const (hj : ∀ c, j c ∈ O) {c : K} (h : j c ∈ O.nonunits) : c = 0 := by
  rcases O.mem_nonunits_iff_or.mp h with h | h
  · exact j.injective (by simpa using h)
  · exact (h (by simpa using hj c⁻¹)).elim

lemma near_const (hj : ∀ c, j c ∈ O) {c : K} (hc : c ≠ 0)
    (h : x - j c ∈ O.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ O := by
  have hn : x ∉ O.nonunits := by
    intro hx
    exact hc (tiny_const hj (by simpa using O.nonunits.sub_mem hx h))
  simpa [O.mem_nonunits_iff_or] using hn

lemma some_small {ι : Type} (s : Finset ι) (f : ι → E)
    (h : (∏ i ∈ s, f i) ∈ O.nonunits) : ∃ i ∈ s, f i ∈ O.nonunits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [not_one] at h
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at h
    by_cases he : f i ∈ O.nonunits
    · exact ⟨i, Finset.mem_insert_self .., he⟩
    have hv := O.mem_nonunits_iff_or.not.mp he
    push Not at hv
    have hz := small_mul h hv.2
    rw [mul_comm (f i), mul_assoc, mul_inv_cancel₀ hv.1, mul_one] at hz
    obtain ⟨l, hl, hl'⟩ := ih hz
    exact ⟨l, Finset.mem_insert_of_mem hl, hl'⟩

lemma max_diff {g : ℕ} (O : ValuationSubring E) {w v : Fin g → E} (hne : w ≠ v) :
    ∃ i, w i - v i ≠ 0 ∧ ∀ k, (w k - v k) / (w i - v i) ∈ O := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => O.valuation (w i - v i))
    ⟨k, Finset.mem_univ _⟩
  have key (l : Fin g) := (O.valuation_le_iff _ _).mp (hi l (Finset.mem_univ _))
  have hz : w i - v i ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := key k
    exact sub_ne_zero.mpr hk (by rw [← ha, h, mul_zero])
  refine ⟨i, hz, fun l => ?_⟩
  obtain ⟨a, ha⟩ := key l
  rw [← ha, mul_div_cancel_right₀ _ hz]
  exact a.property

lemma scaled_prod {ι : Type} (s : Finset ι) (f g : ι → E) (d : E)
    (hf : ∀ i ∈ s, f i ∈ O) (hg : ∀ i ∈ s, g i ∈ O)
    (hd : ∀ i ∈ s, (f i - g i) / d ∈ O) :
    ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) / d ∈ O := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [O.zero_mem]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf hg hd
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have h := O.toSubring.add_mem
      (O.toSubring.mul_mem (hd.1) (O.toSubring.prod_mem hf.2))
      (O.toSubring.mul_mem (hg.1) (ih hf.2 hg.2 hd.2))
    change _ ∈ O.toSubring
    convert h using 1
    ring

lemma close_prod {ι : Type} (s : Finset ι) (f g : ι → E)
    (hf : ∀ i ∈ s, f i ∈ O) (hg : ∀ i ∈ s, g i ∈ O)
    (hd : ∀ i ∈ s, f i - g i ∈ O.nonunits) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ O.nonunits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf hg hd
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have h := O.nonunits.add_mem
      (small_mul hd.1 (O.toSubring.prod_mem hf.2))
      (mul_small hg.1 (ih hf.2 hg.2 hd.2))
    convert h using 1
    ring
end SZ.Local
