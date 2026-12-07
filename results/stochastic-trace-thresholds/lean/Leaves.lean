import Suleimanova

open scoped BigOperators

namespace Suleimanova

/-- Cardinality of the smaller sign class supplies the sharp odd-order bound. -/
theorem odd_centered_unit_peak : OddCenteredUnitPeak := by
  intro m hodd v hcenter hunit
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) (by simp)
  set t := |v i| with ht
  have ht₀ : 0 ≤ t := abs_nonneg _
  have hmax (j : Fin (m + 2)) : |v j| ≤ t := hi j (Finset.mem_univ _)
  let P := Finset.univ.filter (fun j => 0 < v j)
  let N := Finset.univ.filter (fun j => ¬ 0 < v j)
  let p := ∑ j ∈ P, |v j|
  let q := ∑ j ∈ N, |v j|
  have hcards : P.card + N.card = m + 2 := by
    simpa [P, N] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => 0 < v j))
  have hsmall : 2 * P.card ≤ m + 1 ∨ 2 * N.card ≤ m + 1 := by
    rw [Nat.odd_iff] at hodd
    omega
  have hp (j : Fin (m + 2)) (hj : j ∈ P) : |v j| = v j :=
    abs_of_pos (Finset.mem_filter.mp hj).2
  have hq (j : Fin (m + 2)) (hj : j ∈ N) : |v j| = -v j :=
    abs_of_nonpos (le_of_not_gt (Finset.mem_filter.mp hj).2)
  have hpq : p = q := by
    have hc : (∑ j ∈ P, v j) + (∑ j ∈ N, v j) = 0 := by
      simpa only [P, N, Finset.sum_filter_add_sum_filter_not] using hcenter
    have hep : p = ∑ j ∈ P, v j := Finset.sum_congr rfl hp
    have heq : q = -(∑ j ∈ N, v j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hq
    linarith
  have hmass : (∑ j, |v j|) ≤ ((m : ℝ) + 1) * t := by
    have hpmax : p ≤ (P.card : ℝ) * t := by
      simpa [p, Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (fun j (_ : j ∈ P) => hmax j))
    have hqmax : q ≤ (N.card : ℝ) * t := by
      simpa [q, Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (fun j (_ : j ∈ N) => hmax j))
    have hsplit : p + q = ∑ j, |v j| :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← hsplit]
    rcases hsmall with hp' | hq'
    · have hr : 2 * (P.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hp'
      have hm := mul_le_mul_of_nonneg_right hr ht₀
      linarith [show 2 * p ≤ 2 * ((P.card : ℝ) * t) from by linarith]
    · have hr : 2 * (N.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hq'
      have hm := mul_le_mul_of_nonneg_right hr ht₀
      linarith [show 2 * q ≤ 2 * ((N.card : ℝ) * t) from by linarith]
  have hsq : 1 ≤ t * (∑ j, |v j|) := by
    rw [← hunit, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      v j * v j = |v j| * |v j| := by rw [← pow_two, ← pow_two, sq_abs]
      _ ≤ t * |v j| := mul_le_mul_of_nonneg_right (hmax j) (abs_nonneg _)
  have hresult := hsq.trans (mul_le_mul_of_nonneg_left hmass ht₀)
  refine ⟨i, (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr ?_⟩
  have hs : |v i| * |v i| = v i * v i := by rw [← pow_two, ← pow_two, sq_abs]
  calc
    1 ≤ t * (((m : ℝ) + 1) * t) := hresult
    _ = (|v i| * |v i|) * ((m : ℝ) + 1) := by rw [ht]; ring
    _ = _ := by rw [hs]

/-- Median compensation for an increasing list of 2k + 1 weights. -/
theorem median_compensation_clamp {k : ℕ} (f : Fin (k + (k + 1)) → ℝ)
    (hf : Monotone f) {lo hi : ℝ}
    (hlo : ∀ i, lo ≤ f i) (hhi : ∀ i, f i ≤ hi) :
    let c := f (Fin.natAdd k (0 : Fin (k + 1)))
    let y := ((∑ i, f i) - (k : ℝ) * c) / ((k : ℝ) + 1)
    lo ≤ y ∧ y ≤ hi := by
  dsimp only
  set c := f (Fin.natAdd k (0 : Fin (k + 1))) with hc
  let left : Fin k → ℝ := fun i => f (Fin.castAdd (k + 1) i)
  let right : Fin k → ℝ := fun i => f (Fin.natAdd k i.succ)
  have htotal : ∑ i, f i = (∑ i, left i) + c + ∑ i, right i := by
    rw [Fin.sum_univ_add, Fin.sum_univ_succ]
    simp only [left, right, hc]
    ring
  have hleft (i : Fin k) : left i ≤ c := by
    apply hf
    change i.val ≤ k + 0
    omega
  have hright (i : Fin k) : c ≤ right i := by
    apply hf
    change k + 0 ≤ k + (i.val + 1)
    omega
  have hbound_left : (k : ℝ) * lo ≤ ∑ i, left i := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
        hlo (Fin.castAdd (k + 1) i)))
  have hbound_right : (k : ℝ) * c ≤ ∑ i, right i := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hright i))
  have hbound_left' : (∑ i, left i) ≤ (k : ℝ) * c := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hleft i))
  have hbound_right' : (∑ i, right i) ≤ (k : ℝ) * hi := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
        hhi (Fin.natAdd k i.succ)))
  have hc_lo : lo ≤ c := hlo _
  have hc_hi : c ≤ hi := hhi _
  have hk : 0 < (k : ℝ) + 1 := by positivity
  constructor
  · apply (le_div_iff₀ hk).mpr
    nlinarith only [htotal, hbound_left, hbound_right, hc_lo]
  · apply (div_le_iff₀ hk).mpr
    nlinarith only [htotal, hbound_left', hbound_right', hc_hi]

#print axioms odd_centered_unit_peak

end Suleimanova
