import Reduction
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Metric
open scoped Classical BigOperators

namespace LineCase

universe u
variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

theorem annuli (μ : Measure X) (x : X) (H : Set X) (hH : μ H ≠ ⊤)
    (S : ℕ → Finset X) (N P J : ℕ) (hp : ∀ i, (S i).card ≤ P)
    (s : ℕ → ℝ) (hs : ∀ i j, s (i+j) = s i / 2^j) (hpos : ∀ i, 0 < s i)
    (δ K B : ℝ) (hd : 0 < δ) (_hk : 0 < K) (hb : 0 ≤ B) (hj : K < δ * 2^J)
    (v : ℕ → X → ℝ)
    (hv : ∀ i < N, ∀ c ∈ S i, ∃ A : Set X, MeasurableSet A ∧ A ⊆ H ∧
      (∀ z ∈ A, δ * s i ≤ dist x z ∧ dist x z ≤ K * s i) ∧ |v i c| ≤ B * μ.real A) :
    |∑ i ∈ Finset.range N, ∑ c ∈ S i, v i c| ≤ (P * (J+1:ℝ) * B) * μ.real H := by
  have hall : ∀ i c, ∃ A : Set X, MeasurableSet A ∧ A ⊆ H ∧
      (∀ z ∈ A, δ * s i ≤ dist x z ∧ dist x z ≤ K * s i) ∧
      (i < N → c ∈ S i → |v i c| ≤ B * μ.real A) := by
    intro i c
    by_cases h : i < N ∧ c ∈ S i
    · obtain ⟨A, hm, hsub, hr, hv'⟩ := hv i h.1 c h.2
      exact ⟨A, hm, hsub, hr, fun _ _ => hv'⟩
    · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simp,
        fun hi hc => (h ⟨hi, hc⟩).elim⟩
  choose A hAm hAH hAr hAv using hall
  let U (i : ℕ) : Set X := ⋃ c ∈ S i, A i c
  have hUm : ∀ i, MeasurableSet (U i) :=
    fun i => Finset.measurableSet_biUnion _ (fun c _ => hAm i c)
  have hUH : ∀ i, U i ⊆ H := by
    intro i z hz
    simp only [U, Set.mem_iUnion] at hz
    obtain ⟨c, _, hc⟩ := hz
    exact hAH i c hc
  have hUr : ∀ i z, z ∈ U i → δ * s i ≤ dist x z ∧ dist x z ≤ K * s i := by
    intro i z hz
    simp only [U, Set.mem_iUnion] at hz
    obtain ⟨c, _, hc⟩ := hz
    exact hAr i c z hc
  have hUfin : ∀ i, μ (U i) ≠ ⊤ := fun i => measure_ne_top_of_subset (hUH i) hH
  have hlevel : ∀ i < N, (∑ c ∈ S i, |v i c|) ≤ (P : ℝ) * B * μ.real (U i) := by
    intro i hi
    calc
      (∑ c ∈ S i, |v i c|) ≤ ∑ c ∈ S i, B * μ.real (U i) := by
        apply Finset.sum_le_sum
        intro c hc
        have hsub : A i c ⊆ U i := by
          intro z hz
          exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hc, hz⟩⟩
        exact (hAv i c hi hc).trans
          (mul_le_mul_of_nonneg_left (measureReal_mono hsub (hUfin i)) hb)
      _ = ((S i).card : ℝ) * (B * μ.real (U i)) := by simp
      _ ≤ (P : ℝ) * B * μ.real (U i) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp i)
          (mul_nonneg hb measureReal_nonneg)
  have hsep : ∀ i j : ℕ, i < j → i % (J+1) = j % (J+1) →
      Disjoint (U i) (U j) := by
    intro i j hij hmod
    have hdiv : J+1 ∣ j-i := (Nat.modEq_iff_dvd' hij.le).mp hmod
    have hgap : J ≤ j-i := (Nat.le_succ J).trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hdiv)
    have hpow : (2 : ℝ)^J ≤ 2^(j-i) := pow_le_pow_right₀ (by norm_num) hgap
    have heq : s j = s i / (2:ℝ)^(j-i) := by
      rw [← hs i (j-i), Nat.add_sub_of_le hij.le]
    have hscale : s i = s j * (2:ℝ)^(j-i) := by
      rw [heq, div_mul_cancel₀ _ (by positivity)]
    have hlt : K * s j < δ * s i := calc
      K * s j < (δ * (2:ℝ)^(j-i)) * s j :=
        mul_lt_mul_of_pos_right (hj.trans_le (mul_le_mul_of_nonneg_left hpow hd.le)) (hpos j)
      _ = δ * s i := by rw [hscale]; ring
    rw [Set.disjoint_left]
    intro z hzi hzj
    exact (not_lt_of_ge ((hUr i z hzi).1.trans (hUr j z hzj).2)) hlt
  have hfiber : ∀ r : ℕ, (∑ i ∈ (Finset.range N).filter (fun i => i % (J+1) = r),
      μ.real (U i)) ≤ μ.real H := by
    intro r
    let T := (Finset.range N).filter (fun i => i % (J+1) = r)
    have hdis : Set.PairwiseDisjoint (T : Set ℕ) U := by
      intro i hi j hj' hne
      have hmod : i % (J+1) = j % (J+1) :=
        (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj').2.symm
      rcases lt_or_gt_of_ne hne with h | h
      · exact hsep i j h hmod
      · exact (hsep j i h hmod.symm).symm
    change (∑ i ∈ T, μ.real (U i)) ≤ μ.real H
    rw [← measureReal_biUnion_finset hdis (fun i _ => hUm i) (fun i _ => hUfin i)]
    apply measureReal_mono _ hH
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, _, hi⟩ := hz
    exact hUH i hi
  have hsum : (∑ i ∈ Finset.range N, μ.real (U i)) ≤ (J+1:ℝ) * μ.real H := by
    calc
      (∑ i ∈ Finset.range N, μ.real (U i)) =
          ∑ r ∈ Finset.range (J+1),
            ∑ i ∈ (Finset.range N).filter (fun i => i % (J+1) = r), μ.real (U i) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i (Nat.succ_pos J)))
          (fun i => μ.real (U i))).symm
      _ ≤ ∑ r ∈ Finset.range (J+1), μ.real H :=
        Finset.sum_le_sum (fun r _ => hfiber r)
      _ = (J+1:ℝ) * μ.real H := by simp
  calc
    |∑ i ∈ Finset.range N, ∑ c ∈ S i, v i c| ≤
        ∑ i ∈ Finset.range N, |∑ c ∈ S i, v i c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, ∑ c ∈ S i, |v i c| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ Finset.range N, (P : ℝ) * B * μ.real (U i) :=
      Finset.sum_le_sum (fun i hi => hlevel i (Finset.mem_range.mp hi))
    _ = (P : ℝ) * B * (∑ i ∈ Finset.range N, μ.real (U i)) := by
      rw [Finset.mul_sum]
    _ ≤ (P : ℝ) * B * ((J+1:ℝ) * μ.real H) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg P) hb)
    _ = (P * (J+1:ℝ) * B) * μ.real H := by ring


end LineCase
