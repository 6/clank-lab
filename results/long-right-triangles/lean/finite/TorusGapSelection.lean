import DiskAvg
import GapSelection
import Periodization
import TorusFourier
import TriangleMotion

/-!
# Torus Spectral Gap Selection and Stability

Connects `Graham.GapSelection` to `Graham.TorusFourier` and `Graham.Periodization`:
1. `exists_torus_gap_exponent`: diagonal selection of a gap exponent `β ∈ (α₀, α₁)` for
   countably many `[0, 1]`-valued torus function sequences and countably many scale shifts `J`.
2. `torusDiskAvg_L2_approx_of_gap` and `annulusEnergy_comp_lipschitz_tendsto_zero`:
   rational trial approximation for Lipschitz compositions and interior cutoffs of disk averages
   at selected gap scales.
3. `periodize_comp_diskAvg_eq`: exact identity rewriting periodized masked planar disk averages
   as interior cutoffs of Lipschitz compositions of torus disk averages.
4. `torusDiskAvg_shift_L2_tendsto_zero_of_gap` and `diskAvg_shift_L1_tendsto_zero_of_gap`:
   uniform shift invariance at a spectral gap.
-/

noncomputable section

open scoped Real BigOperators ComplexConjugate Classical
open MeasureTheory Filter Topology Set
open Graham.TorusFourier Graham.GapSelection Graham.DiskAvg

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Graham.TorusGapSelection

/-! ### 1. Annulus energy and cumulative spectral energy on `T2` -/

/-- Spectral energy of `f : T2 → ℝ` in the annulus `1 / K < r * |ξ| < K`. -/
def annulusEnergy (L r K : ℝ) (f : T2 → ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ, if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy f k else 0

/-- Cumulative spectral energy of `f : T2 → ℝ` below `s0 * |ξ| ≤ H ^ x`. -/
def cumEnergy (L s0 H : ℝ) (f : T2 → ℝ) (x : ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ, if s0 * freqNorm L k ≤ H ^ x then energy f k else 0

lemma annulusEnergy_nonneg (L r K : ℝ) (f : T2 → ℝ) : 0 ≤ annulusEnergy L r K f := by
  unfold annulusEnergy
  exact tsum_nonneg fun k => by split_ifs <;> [exact energy_nonneg f k; exact le_rfl]

lemma summable_if_energy {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (P : (Fin 2 → ℤ) → Prop) [DecidablePred P] :
    Summable (fun k : Fin 2 → ℤ => if P k then energy f k else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact energy_nonneg f k; exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact energy_nonneg f k])
    (summable_energy (memLp_of_Icc hf hf01))

lemma cumEnergy_monotone {L s0 H : ℝ} (hH : 1 ≤ H)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Monotone (cumEnergy L s0 H f) := by
  intro x y hxy
  unfold cumEnergy
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_if_energy hf hf01 _) (summable_if_energy hf hf01 _)
  have hpow : H ^ x ≤ H ^ y := Real.rpow_le_rpow_of_exponent_le hH hxy
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (le_trans h1 hpow)
  · exact energy_nonneg f k
  · exact le_rfl

lemma cumEnergy_mem_Icc {L s0 H : ℝ}
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    cumEnergy L s0 H f x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · unfold cumEnergy
    exact tsum_nonneg fun k => by split_ifs <;> [exact energy_nonneg f k; exact le_rfl]
  · unfold cumEnergy
    calc ∑' k : Fin 2 → ℤ, (if s0 * freqNorm L k ≤ H ^ x then energy f k else 0)
        ≤ ∑' k : Fin 2 → ℤ, energy f k :=
          Summable.tsum_le_tsum (fun k => by split_ifs <;> [exact le_rfl; exact energy_nonneg f k])
            (summable_if_energy hf hf01 _) (summable_energy (memLp_of_Icc hf hf01))
      _ ≤ 1 := tsum_energy_le_one hf hf01

/-- Annulus energy at `r = s0 * H ^ (β + j)` is bounded by the difference of cumulative energies
over `[-(β + j) - log K / log H, -(β + j) + log K / log H]`. -/
lemma annulusEnergy_le_cumEnergy_sub {L s0 H β j K : ℝ}
    (hH : 1 < H) (_hs0 : 0 < s0) (hK : 1 < K)
    {f : T2 → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    annulusEnergy L (s0 * H ^ (β + j)) K f ≤
      cumEnergy L s0 H f (-(β + j) + Real.log K / Real.log H) -
      cumEnergy L s0 H f (-(β + j) - Real.log K / Real.log H) := by
  have hHpos : 0 < H := by linarith
  have hlogH : 0 < Real.log H := Real.log_pos hH
  have hKpos : 0 < K := by linarith
  have hHK : H ^ (Real.log K / Real.log H) = K := by
    rw [Real.rpow_def_of_pos hHpos, mul_div_cancel₀ _ hlogH.ne', Real.exp_log hKpos]
  have hHK_inv : H ^ (-(Real.log K / Real.log H)) = 1 / K := by
    rw [Real.rpow_neg hHpos.le, hHK, one_div]
  have hpow_hi : H ^ (-(β + j) + Real.log K / Real.log H) = K * H ^ (-(β + j)) := by
    rw [Real.rpow_add hHpos, hHK, mul_comm]
  have hpow_lo : H ^ (-(β + j) - Real.log K / Real.log H) = (1 / K) * H ^ (-(β + j)) := by
    rw [sub_eq_add_neg, Real.rpow_add hHpos, hHK_inv, mul_comm]
  unfold annulusEnergy cumEnergy
  have hsub_tsum :
      (∑' k : Fin 2 → ℤ, if s0 * freqNorm L k ≤ H ^ (-(β + j) + Real.log K / Real.log H) then energy f k else 0) -
      (∑' k : Fin 2 → ℤ, if s0 * freqNorm L k ≤ H ^ (-(β + j) - Real.log K / Real.log H) then energy f k else 0) =
      ∑' k : Fin 2 → ℤ,
        ((if s0 * freqNorm L k ≤ H ^ (-(β + j) + Real.log K / Real.log H) then energy f k else 0) -
         (if s0 * freqNorm L k ≤ H ^ (-(β + j) - Real.log K / Real.log H) then energy f k else 0)) :=
    (Summable.tsum_sub (summable_if_energy hf hf01 _) (summable_if_energy hf hf01 _)).symm
  rw [hsub_tsum]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_if_energy hf hf01 _)
    ((summable_if_energy hf hf01 _).sub (summable_if_energy hf hf01 _))
  have hpos_pow : 0 < H ^ (β + j) := Real.rpow_pos_of_pos hHpos _
  have hinv_pow : H ^ (-(β + j)) = (H ^ (β + j))⁻¹ := Real.rpow_neg hHpos.le _
  have hle_exp : H ^ (-(β + j) - Real.log K / Real.log H) ≤ H ^ (-(β + j) + Real.log K / Real.log H) := by
    refine Real.rpow_le_rpow_of_exponent_le hH.le ?_
    have : 0 ≤ Real.log K / Real.log H := div_nonneg (Real.log_pos hK).le hlogH.le
    linarith
  by_cases h1 : 1 / K < s0 * H ^ (β + j) * freqNorm L k ∧ s0 * H ^ (β + j) * freqNorm L k < K
  · have hnot3 : ¬ (s0 * freqNorm L k ≤ H ^ (-(β + j) - Real.log K / Real.log H)) := by
      intro h3
      have hmul : 1 / K < (s0 * freqNorm L k) * H ^ (β + j) := by linarith [h1.1]
      have hgt : (1 / K) * H ^ (-(β + j)) < s0 * freqNorm L k := by
        rw [hinv_pow, mul_inv_lt_iff₀ hpos_pow]; linarith
      rw [hpow_lo] at h3; linarith
    have h2 : s0 * freqNorm L k ≤ H ^ (-(β + j) + Real.log K / Real.log H) := by
      have hmul : (s0 * freqNorm L k) * H ^ (β + j) < K := by linarith [h1.2]
      have hlt : s0 * freqNorm L k < K * H ^ (-(β + j)) := by
        rw [hinv_pow, lt_mul_inv_iff₀ hpos_pow]; linarith
      rw [hpow_hi]; exact hlt.le
    simp only [h1, h2, hnot3, ↓reduceIte, sub_zero, and_self, le_rfl]
  · simp only [h1, ↓reduceIte]
    by_cases h3 : s0 * freqNorm L k ≤ H ^ (-(β + j) - Real.log K / Real.log H)
    · have h2 : s0 * freqNorm L k ≤ H ^ (-(β + j) + Real.log K / Real.log H) := le_trans h3 hle_exp
      simp only [h2, h3, ↓reduceIte, sub_self, le_rfl]
    · simp only [h3, ↓reduceIte, sub_zero]
      split_ifs <;> [exact energy_nonneg f k; exact le_rfl]

/-- Simultaneous diagonal gap selection on `T2`:
returns a subsequence `φ` and exponent `β ∈ (α₀, α₁)` with both `δ`-window continuity of
`cumEnergy` and vanishing of `annulusEnergy` at every `s0 * H ^ (β + j)` (`j ∈ J`). -/
theorem exists_torus_gap_exponent
    {L s0 H : ℕ → ℝ} (hH : Tendsto H atTop atTop) (hH2 : ∀ n, 2 ≤ H n) (hs0 : ∀ n, 0 < s0 n)
    (f : ℕ → ℕ → T2 → ℝ) (hf_meas : ∀ k n, Measurable (f k n))
    (hf01 : ∀ k n x, f k n x ∈ Icc (0 : ℝ) 1)
    {J : Set ℝ} (hJ : J.Countable) {α₀ α₁ : ℝ} (hα : α₀ < α₁) :
    ∃ (φ : ℕ → ℕ) (β : ℝ),
      StrictMono φ ∧ β ∈ Ioo α₀ α₁ ∧
      (∀ k : ℕ, ∀ j ∈ J, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
        cumEnergy (L (φ n)) (s0 (φ n)) (H (φ n)) (f k (φ n)) (-(β + j) + δ) -
        cumEnergy (L (φ n)) (s0 (φ n)) (H (φ n)) (f k (φ n)) (-(β + j) - δ) < ε) ∧
      (∀ k : ℕ, ∀ j ∈ J, ∀ K > (1 : ℝ),
        Tendsto (fun n => annulusEnergy (L (φ n)) (s0 (φ n) * (H (φ n)) ^ (β + j)) K (f k (φ n)))
          atTop (𝓝 0)) := by
  let E : ℕ → ℕ → ℝ → ℝ := fun k n x => cumEnergy (L n) (s0 n) (H n) (f k n) x
  have hE_mono : ∀ k n, Monotone (E k n) := fun k n =>
    cumEnergy_monotone (by linarith [hH2 n]) (hf_meas k n) (hf01 k n)
  have hE_bd : ∀ k n x, E k n x ∈ Icc (0 : ℝ) 1 := fun k n x =>
    cumEnergy_mem_Icc (hf_meas k n) (hf01 k n) x
  obtain ⟨φ, β, hφ, hβ, hgap⟩ :=
    exists_gap_exponent (M := fun _ => (1 : ℝ)) (fun _ => zero_le_one) E hE_mono hE_bd hJ hα
  refine ⟨φ, β, hφ, hβ, hgap, fun k j hj K hK => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hev⟩ := hgap k j hj ε hε
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hlogH : Tendsto (fun n => Real.log (H (φ n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (hH.comp hφ.tendsto_atTop)
  have hsmall : ∀ᶠ n in atTop, Real.log K / Real.log (H (φ n)) < δ := by
    filter_upwards [hlogH.eventually_gt_atTop (Real.log K / δ)] with n hn
    have hlog_pos : 0 < Real.log (H (φ n)) := Real.log_pos (by linarith [hH2 (φ n)])
    rw [div_lt_iff₀ hlog_pos]
    have := (div_lt_iff₀ hδpos).mp hn
    linarith
  have hall : ∀ᶠ n in atTop,
      dist (annulusEnergy (L (φ n)) (s0 (φ n) * (H (φ n)) ^ (β + j)) K (f k (φ n))) 0 < ε := by
    filter_upwards [hev, hsmall] with n hgn hsm
    have hnn := annulusEnergy_nonneg (L (φ n)) (s0 (φ n) * (H (φ n)) ^ (β + j)) K (f k (φ n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have h1 := annulusEnergy_le_cumEnergy_sub (L := L (φ n)) (s0 := s0 (φ n)) (H := H (φ n)) (β := β) (j := j)
      (by linarith [hH2 (φ n)]) (hs0 (φ n)) hK (hf_meas k (φ n)) (hf01 k (φ n))
    have h2 := hE_mono k (φ n) (show -(β + j) + Real.log K / Real.log (H (φ n)) ≤ -(β + j) + δ by linarith)
    have h3 := hE_mono k (φ n) (show -(β + j) - δ ≤ -(β + j) - Real.log K / Real.log (H (φ n)) by linarith)
    linarith
  exact Filter.eventually_atTop.mp hall

/-! ### 2. Rational trial approximation for Lipschitz compositions and cutoffs -/

/-- `L²` triangle inequality for `annulusEnergy`:
`annulusEnergy L r K g ≤ 2 * annulusEnergy L r K h + 2 * ∫ x : T2, (g x - h x)^2`. -/
lemma annulusEnergy_tri_le {L r K : ℝ} {g h : T2 → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hh : Measurable h) (hh01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    annulusEnergy L r K g ≤
      2 * annulusEnergy L r K h + 2 * ∫ x : T2, (g x - h x) ^ 2 := by
  have hgL2 : MemLp g 2 MeasureTheory.volume := memLp_of_Icc hg hg01
  have hhL2 : MemLp h 2 MeasureTheory.volume := memLp_of_Icc hh hh01
  have hsubL2 : MemLp (fun x => g x - h x) 2 MeasureTheory.volume := hgL2.sub hhL2
  rw [← tsum_energy_eq hsubL2]
  unfold annulusEnergy
  have hadd_tsum :
      2 * (∑' k : Fin 2 → ℤ, if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy h k else 0) +
      2 * (∑' k : Fin 2 → ℤ, energy (fun x => g x - h x) k) =
      ∑' k : Fin 2 → ℤ,
        (2 * (if 1 / K < r * freqNorm L k ∧ r * freqNorm L k < K then energy h k else 0) +
         2 * energy (fun x => g x - h x) k) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact (Summable.tsum_add ((summable_if_energy hh hh01 _).mul_left 2)
      ((summable_energy hsubL2).mul_left 2)).symm
  rw [hadd_tsum]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_if_energy hg hg01 _)
    (((summable_if_energy hh hh01 _).mul_left 2).add ((summable_energy hsubL2).mul_left 2))
  split_ifs with hk
  · have hfc : fCoeff g k = fCoeff h k + fCoeff (fun x => g x - h x) k := by
      rw [fCoeff_sub (hgL2.integrable one_le_two) (hhL2.integrable one_le_two)]
      ring
    have hnorm : ‖fCoeff g k‖ ≤ ‖fCoeff h k‖ + ‖fCoeff (fun x => g x - h x) k‖ := by
      rw [hfc]; exact norm_add_le _ _
    unfold energy
    have hnn0 : 0 ≤ ‖fCoeff g k‖ := norm_nonneg _
    have hnn1 : 0 ≤ ‖fCoeff h k‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖fCoeff (fun x => g x - h x) k‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖fCoeff h k‖ - ‖fCoeff (fun x => g x - h x) k‖)]
  · rw [mul_zero, zero_add]
    exact mul_nonneg (by norm_num) (energy_nonneg _ k)

/-- At a spectral continuity exponent `β + j`, `torusDiskAvg` at `s0 * H^(β + j)` is arbitrarily
close in `L²(T2)` to `torusDiskAvg` at nearby trial scales `s0 * H^(q + j)`. -/
theorem torusDiskAvg_L2_approx_of_gap
    {L s0 H : ℕ → ℝ} (hH : Tendsto H atTop atTop) (hH2 : ∀ n, 2 ≤ H n) (hs0 : ∀ n, 0 < s0 n)
    {f : ℕ → T2 → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf01 : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    {β j : ℝ}
    (hcont : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      cumEnergy (L n) (s0 n) (H n) (f n) (-(β + j) + δ) -
      cumEnergy (L n) (s0 n) (H n) (f n) (-(β + j) - δ) < ε) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q : ℝ, |q - β| < δ / 4 → ∀ᶠ n in atTop,
      ∫ x : T2,
        (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
         torusDiskAvg (L n) (s0 n * (H n) ^ (q + j)) (f n) x) ^ 2 < ε := by
  intro ε hε
  obtain ⟨δ, hδpos, hgap_ev⟩ := hcont (ε / 8) (by positivity)
  refine ⟨δ, hδpos, fun q hq => ?_⟩
  have hpow_lo : Tendsto (fun n => 4 * ((H n) ^ (-(δ / 2))) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (H n) ^ (-(δ / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp hH
    simpa using (h1.pow 2).const_mul 4
  have hpow_hi : Tendsto (fun n => 1600 / (1 + (H n) ^ (δ / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (1 : ℝ) + (H n) ^ (δ / 2)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) ((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp hH)
    have h2 : Tendsto (fun n => 1600 * (1 + (H n) ^ (δ / 2))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp h1).const_mul 1600
    simpa [div_eq_mul_inv] using h2
  have hev_lo := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hpow_lo) (ε / 4) (by positivity))
  have hev_hi := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hpow_hi) (ε / 4) (by positivity))
  filter_upwards [hgap_ev, hev_lo, hev_hi] with n hgn hlo hhi
  have hHpos : 0 < H n := by linarith [hH2 n]
  have hH1 : 1 ≤ H n := by linarith [hH2 n]
  set rβ : ℝ := s0 n * (H n) ^ (β + j)
  set rq : ℝ := s0 n * (H n) ^ (q + j)
  have hrβ : 0 < rβ := mul_pos (hs0 n) (Real.rpow_pos_of_pos hHpos _)
  have hrq : 0 < rq := mul_pos (hs0 n) (Real.rpow_pos_of_pos hHpos _)
  have hdβ_L2 : MemLp (torusDiskAvg (L n) rβ (f n)) 2 MeasureTheory.volume :=
    memLp_of_Icc (torusDiskAvg_measurable (hf_meas n)) (torusDiskAvg_mem_Icc hrβ (hf_meas n) (hf01 n))
  have hdq_L2 : MemLp (torusDiskAvg (L n) rq (f n)) 2 MeasureTheory.volume :=
    memLp_of_Icc (torusDiskAvg_measurable (hf_meas n)) (torusDiskAvg_mem_Icc hrq (hf_meas n) (hf01 n))
  have hsub_L2 : MemLp (fun x => torusDiskAvg (L n) rβ (f n) x - torusDiskAvg (L n) rq (f n) x) 2 MeasureTheory.volume :=
    hdβ_L2.sub hdq_L2
  rw [← tsum_energy_eq hsub_L2]
  have heq_k : ∀ k : Fin 2 → ℤ,
      energy (fun x => torusDiskAvg (L n) rβ (f n) x - torusDiskAvg (L n) rq (f n) x) k =
        (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 *
          energy (f n) k := fun k => by
    unfold energy
    rw [fCoeff_sub (hdβ_L2.integrable one_le_two) (hdq_L2.integrable one_le_two),
      mFourierCoeff_torusDiskAvg hrβ (hf_meas n) (hf01 n) k,
      mFourierCoeff_torusDiskAvg hrq (hf_meas n) (hf01 n) k,
      ← sub_mul, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [heq_k]
  let cLo : ℝ := 4 * ((H n) ^ (-(δ / 2))) ^ 2
  let cHi : ℝ := 1600 / (1 + (H n) ^ (δ / 2))
  have hpt : ∀ k : Fin 2 → ℤ,
      (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 *
        energy (f n) k ≤
      (cLo + cHi) * energy (f n) k +
        4 * ((if s0 n * freqNorm (L n) k ≤ (H n) ^ (-(β + j) + δ) then energy (f n) k else 0) -
             (if s0 n * freqNorm (L n) k ≤ (H n) ^ (-(β + j) - δ) then energy (f n) k else 0)) := by
    intro k
    have he_nn : 0 ≤ energy (f n) k := energy_nonneg _ k
    have hρ_nn : 0 ≤ freqNorm (L n) k := freqNorm_nonneg _ k
    have hq_le : q - β ≤ δ / 4 := (abs_lt.mp hq).2.le
    have hq_ge : -(δ / 4) ≤ q - β := (abs_lt.mp hq).1.le
    by_cases hlow : s0 n * freqNorm (L n) k ≤ (H n) ^ (-(β + j) - δ)
    · have hhigh : s0 n * freqNorm (L n) k ≤ (H n) ^ (-(β + j) + δ) :=
        le_trans hlow (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith))
      simp only [hlow, hhigh, ↓reduceIte, sub_self, mul_zero, add_zero]
      have hz1 : rβ * freqNorm (L n) k ≤ (H n) ^ (-(δ / 2)) := by
        calc rβ * freqNorm (L n) k
            = (s0 n * freqNorm (L n) k) * (H n) ^ (β + j) := by dsimp only [rβ]; ring
          _ ≤ (H n) ^ (-(β + j) - δ) * (H n) ^ (β + j) :=
              mul_le_mul_of_nonneg_right hlow (Real.rpow_pos_of_pos hHpos _).le
          _ = (H n) ^ (-δ) := by rw [← Real.rpow_add hHpos]; congr 1; ring
          _ ≤ (H n) ^ (-(δ / 2)) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have hz2 : rq * freqNorm (L n) k ≤ (H n) ^ (-(δ / 2)) := by
        calc rq * freqNorm (L n) k
            = (s0 n * freqNorm (L n) k) * (H n) ^ (q + j) := by dsimp only [rq]; ring
          _ ≤ (H n) ^ (-(β + j) - δ) * (H n) ^ (q + j) :=
              mul_le_mul_of_nonneg_right hlow (Real.rpow_pos_of_pos hHpos _).le
          _ = (H n) ^ ((q - β) - δ) := by rw [← Real.rpow_add hHpos]; congr 1; ring
          _ ≤ (H n) ^ (-(δ / 2)) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have hd1 := abs_diskMultiplier_sub_one_le (mul_nonneg hrβ.le hρ_nn)
      have hd2 := abs_diskMultiplier_sub_one_le (mul_nonneg hrq.le hρ_nn)
      have hdiff : |diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)| ≤
          2 * (H n) ^ (-(δ / 2)) := by
        have htri : |diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)| ≤
            |diskMultiplier (rβ * freqNorm (L n) k) - 1| + |diskMultiplier (rq * freqNorm (L n) k) - 1| := by
          have := abs_sub_le (diskMultiplier (rβ * freqNorm (L n) k)) 1 (diskMultiplier (rq * freqNorm (L n) k))
          rwa [abs_sub_comm 1] at this
        linarith
      have hsq : (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 ≤ cLo := by
        have h1 : (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 ≤
            (2 * (H n) ^ (-(δ / 2))) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        dsimp only [cLo]; linarith
      have hcHi_nn : 0 ≤ cHi := by dsimp only [cHi]; positivity
      exact mul_le_mul_of_nonneg_right (by linarith) he_nn
    · by_cases hmid : s0 n * freqNorm (L n) k ≤ (H n) ^ (-(β + j) + δ)
      · simp only [hlow, hmid, ↓reduceIte, sub_zero]
        have hd1 := abs_diskMultiplier_le_one (rβ * freqNorm (L n) k)
        have hd2 := abs_diskMultiplier_le_one (rq * freqNorm (L n) k)
        have hdiff : |diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)| ≤ 2 := by
          have := abs_sub (diskMultiplier (rβ * freqNorm (L n) k)) (diskMultiplier (rq * freqNorm (L n) k))
          linarith
        have hsq : (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 ≤ 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k))]
        have hnn : 0 ≤ (cLo + cHi) * energy (f n) k := mul_nonneg (by dsimp only [cLo, cHi]; positivity) he_nn
        nlinarith
      · simp only [hlow, hmid, ↓reduceIte, sub_self, mul_zero, add_zero]
        push Not at hmid
        have hz1 : (H n) ^ (δ / 2) ≤ rβ * freqNorm (L n) k := by
          calc (H n) ^ (δ / 2)
              ≤ (H n) ^ δ := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
            _ = (H n) ^ (-(β + j) + δ) * (H n) ^ (β + j) := by rw [← Real.rpow_add hHpos]; congr 1; ring
            _ ≤ (s0 n * freqNorm (L n) k) * (H n) ^ (β + j) :=
                mul_le_mul_of_nonneg_right hmid.le (Real.rpow_pos_of_pos hHpos _).le
            _ = rβ * freqNorm (L n) k := by dsimp only [rβ]; ring
        have hz2 : (H n) ^ (δ / 2) ≤ rq * freqNorm (L n) k := by
          calc (H n) ^ (δ / 2)
              ≤ (H n) ^ ((q - β) + δ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
            _ = (H n) ^ (-(β + j) + δ) * (H n) ^ (q + j) := by rw [← Real.rpow_add hHpos]; congr 1; ring
            _ ≤ (s0 n * freqNorm (L n) k) * (H n) ^ (q + j) :=
                mul_le_mul_of_nonneg_right hmid.le (Real.rpow_pos_of_pos hHpos _).le
            _ = rq * freqNorm (L n) k := by dsimp only [rq]; ring
        have hd1 := abs_diskMultiplier_le (mul_nonneg hrβ.le hρ_nn)
        have hd2 := abs_diskMultiplier_le (mul_nonneg hrq.le hρ_nn)
        have hsqrt1 : Real.sqrt (1 + (H n) ^ (δ / 2)) ≤ Real.sqrt (1 + rβ * freqNorm (L n) k) :=
          Real.sqrt_le_sqrt (by linarith)
        have hsqrt2 : Real.sqrt (1 + (H n) ^ (δ / 2)) ≤ Real.sqrt (1 + rq * freqNorm (L n) k) :=
          Real.sqrt_le_sqrt (by linarith)
        have hsqpos : 0 < Real.sqrt (1 + (H n) ^ (δ / 2)) := Real.sqrt_pos.mpr (by positivity)
        have hb1 : |diskMultiplier (rβ * freqNorm (L n) k)| ≤ 20 / Real.sqrt (1 + (H n) ^ (δ / 2)) :=
          le_trans hd1 (div_le_div_of_nonneg_left (by norm_num) hsqpos hsqrt1)
        have hb2 : |diskMultiplier (rq * freqNorm (L n) k)| ≤ 20 / Real.sqrt (1 + (H n) ^ (δ / 2)) :=
          le_trans hd2 (div_le_div_of_nonneg_left (by norm_num) hsqpos hsqrt2)
        have hdiff : |diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)| ≤
            40 / Real.sqrt (1 + (H n) ^ (δ / 2)) := by
          have := abs_sub (diskMultiplier (rβ * freqNorm (L n) k)) (diskMultiplier (rq * freqNorm (L n) k))
          have h40 : 20 / Real.sqrt (1 + (H n) ^ (δ / 2)) + 20 / Real.sqrt (1 + (H n) ^ (δ / 2)) =
              40 / Real.sqrt (1 + (H n) ^ (δ / 2)) := by ring
          linarith
        have hsq : (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 ≤ cHi := by
          calc _ = |diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)| ^ 2 := (sq_abs _).symm
            _ ≤ (40 / Real.sqrt (1 + (H n) ^ (δ / 2))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
            _ = 1600 / (Real.sqrt (1 + (H n) ^ (δ / 2))) ^ 2 := by ring
            _ = cHi := by dsimp only [cHi]; rw [Real.sq_sqrt (by positivity)]
        have hcLo_nn : 0 ≤ cLo := by dsimp only [cLo]; positivity
        exact mul_le_mul_of_nonneg_right (by linarith) he_nn
  have hsum_lhs : Summable (fun k : Fin 2 → ℤ =>
      (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 *
        energy (f n) k) := by
    have hfun : (fun k : Fin 2 → ℤ =>
        (diskMultiplier (rβ * freqNorm (L n) k) - diskMultiplier (rq * freqNorm (L n) k)) ^ 2 * energy (f n) k) =
        energy (fun x => torusDiskAvg (L n) rβ (f n) x - torusDiskAvg (L n) rq (f n) x) :=
      funext fun k => (heq_k k).symm
    rw [hfun]; exact summable_energy hsub_L2
  have hsum_rhs1 : Summable (fun k : Fin 2 → ℤ => (cLo + cHi) * energy (f n) k) :=
    (summable_energy (memLp_of_Icc (hf_meas n) (hf01 n))).mul_left _
  have hsum_rhs2 : Summable (fun k : Fin 2 → ℤ =>
      4 * ((if s0 n * freqNorm (L n) k ≤ (H n) ^ (-(β + j) + δ) then energy (f n) k else 0) -
           (if s0 n * freqNorm (L n) k ≤ (H n) ^ (-(β + j) - δ) then energy (f n) k else 0))) :=
    ((summable_if_energy (hf_meas n) (hf01 n) _).sub (summable_if_energy (hf_meas n) (hf01 n) _)).mul_left 4
  have htsum := Summable.tsum_le_tsum hpt hsum_lhs (hsum_rhs1.add hsum_rhs2)
  rw [Summable.tsum_add hsum_rhs1 hsum_rhs2, tsum_mul_left, tsum_mul_left,
    Summable.tsum_sub (summable_if_energy (hf_meas n) (hf01 n) _)
      (summable_if_energy (hf_meas n) (hf01 n) _)] at htsum
  have he1 : ∑' k, energy (f n) k ≤ 1 := tsum_energy_le_one (hf_meas n) (hf01 n)
  have hcLo_lt : cLo < ε / 4 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlo; exact hlo
  have hcHi_lt : cHi < ε / 4 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hhi; exact hhi
  have hprod : (cLo + cHi) * ∑' k, energy (f n) k ≤ cLo + cHi := by
    calc _ ≤ (cLo + cHi) * 1 := mul_le_mul_of_nonneg_left he1 (by dsimp only [cLo, cHi]; positivity)
      _ = cLo + cHi := mul_one _
  change _ < ε
  unfold cumEnergy at hgn
  linarith

/-- Transfer of vanishing annulus energy from rational trial exponents `q : ℚ` to a selected
continuity exponent `β`, under Lipschitz composition and `[0, 1]` cutoff. -/
theorem annulusEnergy_comp_lipschitz_tendsto_zero
    {L s0 H r' : ℕ → ℝ} (hH : Tendsto H atTop atTop) (hH2 : ∀ n, 2 ≤ H n) (hs0 : ∀ n, 0 < s0 n)
    {f : ℕ → T2 → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf01 : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    {β j : ℝ}
    (hcont : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      cumEnergy (L n) (s0 n) (H n) (f n) (-(β + j) + δ) -
      cumEnergy (L n) (s0 n) (H n) (f n) (-(β + j) - δ) < ε)
    {g : ℝ → ℝ} {K_lip : ℝ} (_hKlip : 0 ≤ K_lip) (hg_meas : Measurable g)
    (hg01 : ∀ u, g u ∈ Icc (0 : ℝ) 1) (hg_lip : ∀ u v, |g u - g v| ≤ K_lip * |u - v|)
    {χ : ℕ → T2 → ℝ} (hχ_meas : ∀ n, Measurable (χ n)) (hχ01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    {K : ℝ}
    (hrat : ∀ q : ℚ, Tendsto (fun n =>
      annulusEnergy (L n) (r' n) K
        (fun x => χ n x * g (torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x)))
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      annulusEnergy (L n) (r' n) K
        (fun x => χ n x * g (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := K_lip ^ 2 + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  obtain ⟨δ, hδpos, happrox⟩ := torusDiskAvg_L2_approx_of_gap hH hH2 hs0 hf_meas hf01 hcont (ε / (4 * M)) (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show β - δ / 4 < β + δ / 4 by linarith)
  have hq_dist : |(q : ℝ) - β| < δ / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hev1 := happrox q hq_dist
  have hev2 := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hrat q)) (ε / 4) (by positivity))
  have hall : ∀ᶠ n in atTop,
      dist (annulusEnergy (L n) (r' n) K
        (fun x => χ n x * g (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x))) 0 < ε := by
    filter_upwards [hev1, hev2] with n hn1 hn2
    let uβ : T2 → ℝ := fun x => χ n x * g (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x)
    let uq : T2 → ℝ := fun x => χ n x * g (torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x)
    have huβ_m : Measurable uβ := (hχ_meas n).mul (hg_meas.comp (torusDiskAvg_measurable (hf_meas n)))
    have huq_m : Measurable uq := (hχ_meas n).mul (hg_meas.comp (torusDiskAvg_measurable (hf_meas n)))
    have huβ_01 : ∀ x, uβ x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨mul_nonneg (hχ01 n x).1 (hg01 _).1,
        le_trans (mul_le_mul_of_nonneg_right (hχ01 n x).2 (hg01 _).1) (by rw [one_mul]; exact (hg01 _).2)⟩
    have huq_01 : ∀ x, uq x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨mul_nonneg (hχ01 n x).1 (hg01 _).1,
        le_trans (mul_le_mul_of_nonneg_right (hχ01 n x).2 (hg01 _).1) (by rw [one_mul]; exact (hg01 _).2)⟩
    have htri := annulusEnergy_tri_le (L := L n) (r := r' n) (K := K) huβ_m huβ_01 huq_m huq_01
    have hL2_le : ∫ x : T2, (uβ x - uq x) ^ 2 ≤
        K_lip ^ 2 * ∫ x : T2,
          (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
           torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x) ^ 2 := by
      rw [← integral_const_mul]
      have hHpos : 0 < H n := by linarith [hH2 n]
      have hrβ : 0 < s0 n * (H n) ^ (β + j) := mul_pos (hs0 n) (Real.rpow_pos_of_pos hHpos _)
      have hrq : 0 < s0 n * (H n) ^ ((q : ℝ) + j) := mul_pos (hs0 n) (Real.rpow_pos_of_pos hHpos _)
      have hint1 : Integrable (fun x : T2 => (uβ x - uq x) ^ 2) MeasureTheory.volume :=
        ((memLp_of_Icc huβ_m huβ_01).sub (memLp_of_Icc huq_m huq_01)).integrable_sq
      have hint2 : Integrable (fun x : T2 =>
          (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
           torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x) ^ 2) MeasureTheory.volume :=
        ((memLp_of_Icc (torusDiskAvg_measurable (hf_meas n)) (torusDiskAvg_mem_Icc hrβ (hf_meas n) (hf01 n))).sub
         (memLp_of_Icc (torusDiskAvg_measurable (hf_meas n)) (torusDiskAvg_mem_Icc hrq (hf_meas n) (hf01 n)))).integrable_sq
      refine integral_mono hint1 (hint2.const_mul _) fun x => ?_
      have hpt_abs : |uβ x - uq x| ≤
          K_lip * |torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
                   torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x| := by
        dsimp only [uβ, uq]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hχ01 n x).1]
        calc χ n x * |g _ - g _| ≤ 1 * |g _ - g _| := mul_le_mul_of_nonneg_right (hχ01 n x).2 (abs_nonneg _)
          _ = |g _ - g _| := one_mul _
          _ ≤ K_lip * |_ - _| := hg_lip _ _
      calc (uβ x - uq x) ^ 2 = |uβ x - uq x| ^ 2 := (sq_abs _).symm
        _ ≤ (K_lip * |torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
                      torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hpt_abs 2
        _ = K_lip ^ 2 * (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
                         torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x) ^ 2 := by
            rw [mul_pow, sq_abs]
    have hK_le : K_lip ^ 2 ≤ M := by dsimp only [M]; linarith
    have hL2_lt : ∫ x : T2, (uβ x - uq x) ^ 2 < ε / 4 := by
      have hnn : 0 ≤ ∫ x : T2,
          (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
           torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have h1 : K_lip ^ 2 * ∫ x : T2,
          (torusDiskAvg (L n) (s0 n * (H n) ^ (β + j)) (f n) x -
           torusDiskAvg (L n) (s0 n * (H n) ^ ((q : ℝ) + j)) (f n) x) ^ 2 < M * (ε / (4 * M)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK_le hnn) (mul_lt_mul_of_pos_left hn1 hM)
      have h2 : M * (ε / (4 * M)) = ε / 4 := by field_simp [hM.ne']
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (annulusEnergy_nonneg _ _ _ _)] at hn2 ⊢
    linarith
  exact Filter.eventually_atTop.mp hall

/-- Periodization of a masked planar disk average `g ∘ diskAvg r f` on `B(0, R)` equals the
interior cutoff of `g ∘ torusDiskAvg L r (periodize L R' f)` whenever `R + r < R' < L / 2`. -/
lemma periodize_comp_diskAvg_eq {L r R R' : ℝ}
    (hL : 0 < L) (_hr : 0 < r) (hmargin : R + r < R') (hR'L : R' < L / 2)
    (g : ℝ → ℝ) (f : ℂ → ℝ) :
    Graham.Periodization.periodize L R (fun z => g (diskAvg r f z)) =
      fun x => (if Graham.Periodization.fromTorus L x ∈ Metric.ball (0 : ℂ) R then (1 : ℝ) else 0) *
        g (torusDiskAvg L r (Graham.Periodization.periodize L R' f) x) := by
  ext x
  unfold Graham.Periodization.periodize
  by_cases hx : Graham.Periodization.fromTorus L x ∈ Metric.ball (0 : ℂ) R
  · simp only [hx, ↓reduceIte, one_mul]
    congr 1
    have hnorm : ‖Graham.Periodization.fromTorus L x‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    have hrad : Graham.Periodization.fromTorus L x ∈ Metric.ball (0 : ℂ) (R' - r) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have heq := Graham.Periodization.torusDiskAvg_periodize_eq_diskAvg hL hR'L f hrad
    have hto : Graham.Periodization.toTorus L (Graham.Periodization.fromTorus L x) = x := by
      ext i
      fin_cases i
      · simp only [Graham.Periodization.toTorus, Graham.Periodization.fromTorus, Fin.isValue,
          mul_div_cancel_left₀ _ hL.ne']
        exact (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ))).symm_apply_apply (x 0)
      · simp only [Graham.Periodization.toTorus, Graham.Periodization.fromTorus, Fin.isValue,
          mul_div_cancel_left₀ _ hL.ne']
        exact (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ))).symm_apply_apply (x 1)
    rw [hto] at heq
    exact heq.symm
  · simp only [hx, ↓reduceIte, zero_mul]

/-! ### 3. Uniform shift invariance at a spectral gap -/

/-- At a spectral gap of `f n` at scale `r n`, the `L²(T2)` shift error of `torusDiskAvg (L n) (r n) (f n)`
vanishes uniformly over all shifts `y` with `‖y‖ ≤ r n`. -/
theorem torusDiskAvg_shift_L2_tendsto_zero_of_gap
    {L r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    {f : ℕ → T2 → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf01 : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (hgap : ∀ K > (1 : ℝ), Tendsto (fun n => annulusEnergy (L n) (r n) K (f n)) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ y : ℂ, ‖y‖ ≤ r n →
      ∫ x : T2, (torusDiskAvg (L n) (r n) (f n) (shiftL (L n) y x) -
                 torusDiskAvg (L n) (r n) (f n) x) ^ 2 < ε := by
  -- Use `GapSelection.spectral_multiplier_tendsto_zero_of_gap` with `spectralMeasure (L n) 1 (f n)`!
  let μ : ℕ → Measure ℝ := fun n => spectralMeasure (L n) 1 (f n)
  let K : ℕ → ℝ → ℝ := fun n ρ => min 4 ((r n * ρ) ^ 2) * min 1 (400 / (1 + |r n * ρ|))
  have hμ_mass : ∀ n, (μ n Set.univ).toReal ≤ 1 := fun n => by
    have hle : μ n Set.univ ≤ 1 := by
      unfold μ spectralMeasure
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => energy_nonneg (f n) k)
          (summable_energy (memLp_of_Icc (hf_meas n) (hf01 n))), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (tsum_energy_le_one (hf_meas n) (hf01 n))
    calc (μ n Set.univ).toReal ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono (by norm_num) hle
      _ = 1 := by simp
  have hμ_fin : ∀ n, IsFiniteMeasure (μ n) := fun n => ⟨by
    have hle : μ n Set.univ ≤ 1 := by
      unfold μ spectralMeasure
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => energy_nonneg (f n) k)
          (summable_energy (memLp_of_Icc (hf_meas n) (hf01 n))), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (tsum_energy_le_one (hf_meas n) (hf01 n))
    exact hle.trans_lt ENNReal.one_lt_top⟩
  have hμ_supp : ∀ n, μ n (Iio 0) = 0 := fun n => by
    unfold μ spectralMeasure
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine ENNReal.tsum_eq_zero.mpr fun k => ?_
    have hnot : (1 : ℝ) * freqNorm (L n) k ∉ Iio (0 : ℝ) := by
      simp only [Set.mem_Iio, one_mul, not_lt]; exact freqNorm_nonneg (L n) k
    rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem hnot, smul_zero]
  have hμ_gap : ∀ A > (1 : ℝ), Tendsto (fun n => (μ n (Ioo (A⁻¹ / r n) (A / r n))).toReal) atTop (𝓝 0) := by
    intro A hA
    have heq : ∀ n, (μ n (Ioo (A⁻¹ / r n) (A / r n))).toReal = annulusEnergy (L n) (r n) A (f n) := fun n => by
      unfold μ spectralMeasure annulusEnergy
      rw [Measure.sum_apply _ measurableSet_Ioo]
      let g : (Fin 2 → ℤ) → ℝ := fun k =>
        if 1 / A < r n * freqNorm (L n) k ∧ r n * freqNorm (L n) k < A then energy (f n) k else 0
      have hterm : ∀ k : Fin 2 → ℤ,
          (ENNReal.ofReal (energy (f n) k) • Measure.dirac ((1 : ℝ) * freqNorm (L n) k))
            (Ioo (A⁻¹ / r n) (A / r n)) = ENNReal.ofReal (g k) := fun k => by
        simp only [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioo, smul_eq_mul, one_mul, g]
        have hiff : freqNorm (L n) k ∈ Ioo (A⁻¹ / r n) (A / r n) ↔
            1 / A < r n * freqNorm (L n) k ∧ r n * freqNorm (L n) k < A := by
          simp only [Set.mem_Ioo, div_lt_iff₀ (hr n), lt_div_iff₀ (hr n), one_div]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        by_cases hmem : freqNorm (L n) k ∈ Ioo (A⁻¹ / r n) (A / r n)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ite_eq_left_iff.mpr (fun h => (h (hiff.mp hmem)).elim)]
        · rw [Set.indicator_of_notMem hmem, mul_zero,
            ite_eq_right_iff.mpr (fun h => (hmem (hiff.mpr h)).elim), ENNReal.ofReal_zero]
      simp_rw [hterm]
      have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; split_ifs <;> [exact energy_nonneg _ k; exact le_rfl]
      have hg_sum : Summable g := summable_if_energy (hf_meas n) (hf01 n) _
      have hof : (∑' k : Fin 2 → ℤ, ENNReal.ofReal (g k)) = ENNReal.ofReal (∑' k : Fin 2 → ℤ, g k) :=
        (ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum).symm
      rw [hof, ENNReal.toReal_ofReal (tsum_nonneg hg_nn)]
    simp_rw [heq]
    exact hgap A hA
  have hK_tend : Tendsto (fun n => ∫ ρ, K n ρ ∂(μ n)) atTop (𝓝 0) := by
    refine spectral_multiplier_tendsto_zero_of_gap (M := 1) (B := 4) (C_lo := 4) (C_hi := 1600)
      (by norm_num) (by norm_num) (by norm_num) μ hμ_mass hμ_fin hμ_supp r hr hμ_gap K
      (fun n => (measurable_const.min ((measurable_const.mul measurable_id).pow_const 2)).mul
        (measurable_const.min (measurable_const.div (measurable_const.add
          (continuous_abs.measurable.comp (measurable_const.mul measurable_id))))))
      (fun n ρ => by
        dsimp only [K]
        exact mul_nonneg (le_min (by norm_num) (sq_nonneg _))
          (le_min zero_le_one (div_nonneg (by norm_num) (by positivity))))
      (fun n ρ => by
        dsimp only [K]
        calc min 4 ((r n * ρ) ^ 2) * min 1 (400 / (1 + |r n * ρ|))
            ≤ 4 * 1 := mul_le_mul (min_le_left _ _) (min_le_left _ _)
              (le_min zero_le_one (div_nonneg (by norm_num) (by positivity))) (by norm_num)
          _ = 4 := mul_one 4)
      (fun n ρ hρ => by
        dsimp only [K]
        have hz : 0 ≤ r n * ρ := mul_nonneg (hr n).le hρ
        have h1 : min 4 ((r n * ρ) ^ 2) ≤ 4 * (r n * ρ) := by
          rcases le_total (r n * ρ) 1 with h | h
          · exact le_trans (min_le_right _ _) (by nlinarith)
          · exact le_trans (min_le_left _ _) (by linarith)
        calc min 4 ((r n * ρ) ^ 2) * min 1 (400 / (1 + |r n * ρ|))
            ≤ min 4 ((r n * ρ) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (le_min (by norm_num) (sq_nonneg _))
          _ ≤ 4 * (r n * ρ) := by linarith)
      (fun n ρ hρ => by
        dsimp only [K]
        have hz : 0 < r n * ρ := mul_pos (hr n) hρ
        calc min 4 ((r n * ρ) ^ 2) * min 1 (400 / (1 + |r n * ρ|))
            ≤ 4 * (400 / (1 + |r n * ρ|)) :=
              mul_le_mul (min_le_left _ _) (min_le_right _ _)
                (le_min zero_le_one (div_nonneg (by norm_num) (by positivity))) (by norm_num)
          _ = 1600 / (1 + r n * ρ) := by rw [abs_of_pos hz]; ring
          _ ≤ 1600 / (r n * ρ) := div_le_div_of_nonneg_left (by norm_num) hz (by linarith))
  intro ε hε
  filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hK_tend) ε hε)] with n hn y hy
  have hd_m : Measurable (torusDiskAvg (L n) (r n) (f n)) := torusDiskAvg_measurable (hf_meas n)
  have hd_01 : ∀ x, torusDiskAvg (L n) (r n) (f n) x ∈ Icc (0 : ℝ) 1 :=
    torusDiskAvg_mem_Icc (hr n) (hf_meas n) (hf01 n)
  have hd_L2 : MemLp (torusDiskAvg (L n) (r n) (f n)) 2 MeasureTheory.volume := memLp_of_Icc hd_m hd_01
  have hsh_m : Measurable (fun x => torusDiskAvg (L n) (r n) (f n) (shiftL (L n) y x)) :=
    hd_m.comp ((continuous_shiftL_uncurry (L n)).measurable.comp (measurable_const.prodMk measurable_id))
  have hsh_L2 : MemLp (fun x => torusDiskAvg (L n) (r n) (f n) (shiftL (L n) y x)) 2 MeasureTheory.volume :=
    memLp_of_Icc hsh_m (fun x => hd_01 _)
  have hsub_L2 : MemLp (fun x => torusDiskAvg (L n) (r n) (f n) (shiftL (L n) y x) -
      torusDiskAvg (L n) (r n) (f n) x) 2 MeasureTheory.volume := hsh_L2.sub hd_L2
  rw [← tsum_energy_eq hsub_L2]
  have heq_k : ∀ k : Fin 2 → ℤ,
      energy (fun x => torusDiskAvg (L n) (r n) (f n) (shiftL (L n) y x) -
        torusDiskAvg (L n) (r n) (f n) x) k =
      ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1‖ ^ 2 *
        (diskMultiplier (r n * freqNorm (L n) k)) ^ 2 * energy (f n) k := fun k => by
    unfold energy
    rw [fCoeff_sub (hsh_L2.integrable one_le_two) (hd_L2.integrable one_le_two),
      fCoeff_shiftL, ← sub_one_mul, mFourierCoeff_torusDiskAvg (hr n) (hf_meas n) (hf01 n) k,
      norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
  simp_rw [heq_k]
  have hK_eq : ∫ ρ, K n ρ ∂(μ n) = ∑' k : Fin 2 → ℤ, K n (freqNorm (L n) k) * energy (f n) k := by
    unfold μ spectralMeasure
    rw [MeasureTheory.integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    congr 1; ext k
    rw [one_mul, smul_eq_mul, ENNReal.toReal_ofReal (energy_nonneg _ k), mul_comm]
  have hK_sum : Summable (fun k : Fin 2 → ℤ => K n (freqNorm (L n) k) * energy (f n) k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (le_min (by norm_num) (sq_nonneg _))
        (le_min zero_le_one (div_nonneg (by norm_num) (by positivity)))) (energy_nonneg _ k))
      (fun k => by
        have hle : K n (freqNorm (L n) k) ≤ 4 := by
          dsimp only [K]
          calc min 4 ((r n * freqNorm (L n) k) ^ 2) * min 1 (400 / (1 + |r n * freqNorm (L n) k|))
              ≤ 4 * 1 := mul_le_mul (min_le_left _ _) (min_le_left _ _)
                (le_min zero_le_one (div_nonneg (by norm_num) (by positivity))) (by norm_num)
            _ = 4 := mul_one 4
        exact mul_le_mul_of_nonneg_right hle (energy_nonneg _ k))
      ((summable_energy (memLp_of_Icc (hf_meas n) (hf01 n))).mul_left 4)
  have hpt : ∀ k : Fin 2 → ℤ,
      ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1‖ ^ 2 *
        (diskMultiplier (r n * freqNorm (L n) k)) ^ 2 * energy (f n) k ≤
      K n (freqNorm (L n) k) * energy (f n) k := fun k => by
    refine mul_le_mul_of_nonneg_right ?_ (energy_nonneg _ k)
    have hρ_nn : 0 ≤ freqNorm (L n) k := freqNorm_nonneg _ k
    have hz_nn : 0 ≤ r n * freqNorm (L n) k := mul_nonneg (hr n).le hρ_nn
    have hphase_le2 : ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]
        _ = 2 := by norm_num
    have hphase_le_z : ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1‖ ≤
        r n * freqNorm (L n) k := by
      calc _ ≤ |innerR (freqVec (L n) k) y| := Graham.TriangleMotion.norm_exp_I_mul_sub_one_le _
        _ ≤ ‖freqVec (L n) k‖ * ‖y‖ := abs_innerR_le _ _
        _ ≤ freqNorm (L n) k * r n := mul_le_mul_of_nonneg_left hy hρ_nn
        _ = r n * freqNorm (L n) k := mul_comm _ _
    have hphase_sq : ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1‖ ^ 2 ≤
        min 4 ((r n * freqNorm (L n) k) ^ 2) :=
      le_min (by nlinarith [norm_nonneg (Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1)])
        (pow_le_pow_left₀ (norm_nonneg _) hphase_le_z 2)
    have hdm_sq : (diskMultiplier (r n * freqNorm (L n) k)) ^ 2 ≤
        min 1 (400 / (1 + |r n * freqNorm (L n) k|)) := by
      refine le_min ?_ ?_
      · have h1 := abs_diskMultiplier_le_one (r n * freqNorm (L n) k)
        rw [← sq_abs]; nlinarith [abs_nonneg (diskMultiplier (r n * freqNorm (L n) k))]
      · have h2 := abs_diskMultiplier_le hz_nn
        rw [abs_of_nonneg hz_nn]
        calc (diskMultiplier (r n * freqNorm (L n) k)) ^ 2
            = |diskMultiplier (r n * freqNorm (L n) k)| ^ 2 := (sq_abs _).symm
          _ ≤ (20 / Real.sqrt (1 + r n * freqNorm (L n) k)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = 400 / (Real.sqrt (1 + r n * freqNorm (L n) k)) ^ 2 := by ring
          _ = 400 / (1 + r n * freqNorm (L n) k) := by rw [Real.sq_sqrt (by linarith)]
    exact mul_le_mul hphase_sq hdm_sq (sq_nonneg _) (le_min (by norm_num) (sq_nonneg _))
  have hsum_lhs : Summable (fun k : Fin 2 → ℤ =>
      ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1‖ ^ 2 *
        (diskMultiplier (r n * freqNorm (L n) k)) ^ 2 * energy (f n) k) := by
    have hfun : (fun k : Fin 2 → ℤ =>
        ‖Complex.exp (Complex.I * (innerR (freqVec (L n) k) y : ℂ)) - 1‖ ^ 2 *
          (diskMultiplier (r n * freqNorm (L n) k)) ^ 2 * energy (f n) k) =
        energy (fun x => torusDiskAvg (L n) (r n) (f n) (shiftL (L n) y x) - torusDiskAvg (L n) (r n) (f n) x) :=
      funext fun k => (heq_k k).symm
    rw [hfun]; exact summable_energy hsub_L2
  have hle := Summable.tsum_le_tsum hpt hsum_lhs hK_sum
  rw [← hK_eq] at hle
  have hK_nn : 0 ≤ ∫ ρ, K n ρ ∂(μ n) :=
    integral_nonneg fun ρ => mul_nonneg (le_min (by norm_num) (sq_nonneg _))
      (le_min zero_le_one (div_nonneg (by norm_num) (by positivity)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hK_nn] at hn
  exact lt_of_le_of_lt hle hn

/-- Local planar `L¹` shift invariance on `B(0, 30 * H n)` directly discharging
`InitialScaleSeq.p0_shift_tendsto`. -/
theorem diskAvg_shift_L1_tendsto_zero_of_gap
    {H r : ℕ → ℝ} (hH2 : ∀ n, 10 ≤ H n) (hr_pos : ∀ n, 0 < r n)
    (hr_le : ∀ᶠ n in atTop, r n ≤ H n)
    {f : ℕ → ℂ → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf01 : ∀ n z, f n z ∈ Icc (0 : ℝ) 1)
    (hgap : ∀ K > (1 : ℝ), Tendsto (fun n =>
      annulusEnergy (1000 * H n) (r n) K
        (Graham.Periodization.periodize (1000 * H n) (50 * H n) (f n))) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (1 / (Real.pi * (30 * H n) ^ 2)) * (1 / (Real.pi * (r n) ^ 2)) *
        ∫ y in Metric.ball (0 : ℂ) (r n),
          ∫ x in Metric.ball (0 : ℂ) (30 * H n),
            |diskAvg (r n) (f n) (x + y) - diskAvg (r n) (f n) x|) atTop (𝓝 0) := by
  let L : ℕ → ℝ := fun n => 1000 * H n
  let fp : ℕ → T2 → ℝ := fun n => Graham.Periodization.periodize (L n) (50 * H n) (f n)
  have hL2 := torusDiskAvg_shift_L2_tendsto_zero_of_gap hr_pos
    (fun n => Graham.Periodization.periodize_measurable (hf_meas n))
    (fun n x => Graham.Periodization.periodize_mem_Icc (hf01 n) x) hgap
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / 2) ^ 2 * (Real.pi * 900) / (1000 ^ 2)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hall : ∀ᶠ n in atTop,
      dist ((1 / (Real.pi * (30 * H n) ^ 2)) * (1 / (Real.pi * (r n) ^ 2)) *
        ∫ y in Metric.ball (0 : ℂ) (r n),
          ∫ x in Metric.ball (0 : ℂ) (30 * H n),
            |diskAvg (r n) (f n) (x + y) - diskAvg (r n) (f n) x|) 0 < ε := by
    filter_upwards [hr_le, hL2 δ hδ] with n hrh hn_L2
    have hH : 0 < H n := by linarith [hH2 n]
    have hLpos : 0 < L n := by dsimp only [L]; positivity
    have hR50_L : 50 * H n < L n / 2 := by dsimp only [L]; linarith
    let p : ℂ → ℝ := diskAvg (r n) (f n)
    have hp_m : Measurable p := diskAvg_measurable (hf_meas n)
    have hp_01 : ∀ z, p z ∈ Icc (0 : ℝ) 1 := fun z => diskAvg_mem_Icc (hr_pos n) (hf_meas n) (hf01 n) z
    have hinner : ∀ y ∈ Metric.ball (0 : ℂ) (r n),
        ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x| ≤ (Real.pi * (30 * H n) ^ 2) * (ε / 2) := by
      intro y hy
      have hy_lt : ‖y‖ < r n := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hL2_ball : ∫ x in Metric.ball (0 : ℂ) (30 * H n), (p (x + y) - p x) ^ 2 ≤
          (L n) ^ 2 * ∫ t : T2, (torusDiskAvg (L n) (r n) (fp n) (shiftL (L n) y t) -
            torusDiskAvg (L n) (r n) (fp n) t) ^ 2 := by
        let G : T2 → ℝ := fun t =>
          (torusDiskAvg (L n) (r n) (fp n) (shiftL (L n) y t) - torusDiskAvg (L n) (r n) (fp n) t) ^ 2
        have hGm : Measurable G :=
          (((torusDiskAvg_measurable (Graham.Periodization.periodize_measurable (hf_meas n))).comp
            ((continuous_shiftL_uncurry (L n)).measurable.comp (measurable_const.prodMk measurable_id))).sub
           (torusDiskAvg_measurable (Graham.Periodization.periodize_measurable (hf_meas n)))).pow_const 2
        have hbox := Graham.Periodization.integral_T2_eq_integral_box_real hLpos G
        have hbox_eq : {w : ℂ | w.re ∈ Ioc (-L n / 2) (L n / 2) ∧ w.im ∈ Ioc (-L n / 2) (L n / 2)} =
            Graham.Periodization.box (L n) := by
          ext w; simp only [Graham.Periodization.box, Set.mem_ofPred_eq, Set.mem_Ioc, neg_div]
        rw [hbox_eq] at hbox
        have hmul_box : (L n) ^ 2 * ∫ t : T2, G t = ∫ z in Graham.Periodization.box (L n), G (Graham.Periodization.toTorus (L n) z) := by
          rw [hbox]; field_simp [hLpos.ne']
        rw [hmul_box]
        have hball_sub : Metric.ball (0 : ℂ) (30 * H n) ⊆ Graham.Periodization.box (L n) := fun z hz => by
          rw [Metric.mem_ball, dist_zero_right] at hz
          have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
          have h30 : 30 * H n < L n / 2 := by dsimp only [L]; linarith
          have hre' := abs_le.mp (le_trans hre hz.le)
          have him' := abs_le.mp (le_trans him hz.le)
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have hagree : ∀ x ∈ Metric.ball (0 : ℂ) (30 * H n),
            (p (x + y) - p x) ^ 2 = G (Graham.Periodization.toTorus (L n) x) := fun x hx => by
          rw [Metric.mem_ball, dist_zero_right] at hx
          have h1 : x ∈ Metric.ball (0 : ℂ) (50 * H n - r n) := by
            rw [Metric.mem_ball, dist_zero_right]; linarith
          have h2 : x + y ∈ Metric.ball (0 : ℂ) (50 * H n - r n) := by
            rw [Metric.mem_ball, dist_zero_right]
            calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
              _ < 30 * H n + r n := by linarith
              _ ≤ 50 * H n - r n := by linarith
          have heq1 : torusDiskAvg (L n) (r n) (fp n) (Graham.Periodization.toTorus (L n) x) = p x :=
            Graham.Periodization.torusDiskAvg_periodize_eq_diskAvg hLpos hR50_L (f n) h1
          have heq2 : torusDiskAvg (L n) (r n) (fp n) (Graham.Periodization.toTorus (L n) (x + y)) = p (x + y) :=
            Graham.Periodization.torusDiskAvg_periodize_eq_diskAvg hLpos hR50_L (f n) h2
          have hsh_eq : shiftL (L n) y (Graham.Periodization.toTorus (L n) x) =
              Graham.Periodization.toTorus (L n) (x + y) := by
            ext i; fin_cases i
            · simp [shiftL, Graham.Periodization.toTorus, add_div]
            · simp [shiftL, Graham.Periodization.toTorus, add_div]
          dsimp only [G]
          rw [hsh_eq, heq1, heq2]
        rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hagree]
        have hGbox_int : IntegrableOn (fun z => G (Graham.Periodization.toTorus (L n) z))
            (Graham.Periodization.box (L n)) MeasureTheory.volume := by
          have hbox_fin : MeasureTheory.volume (Graham.Periodization.box (L n)) ≠ ⊤ := by
            have hsub : Graham.Periodization.box (L n) ⊆ Metric.ball (0 : ℂ) (L n) := fun z ⟨hre, him⟩ => by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
              have hr2 : z.re * z.re ≤ (L n / 2) ^ 2 := by nlinarith [hre.1, hre.2]
              have hi2 : z.im * z.im ≤ (L n / 2) ^ 2 := by nlinarith [him.1, him.2]
              calc Real.sqrt (z.re * z.re + z.im * z.im) ≤ Real.sqrt ((L n / 2) ^ 2 + (L n / 2) ^ 2) :=
                    Real.sqrt_le_sqrt (by linarith)
                _ < Real.sqrt ((L n) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
                _ = L n := Real.sqrt_sq hLpos.le
            exact (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top).ne
          have : IsFiniteMeasure (MeasureTheory.volume.restrict (Graham.Periodization.box (L n))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact hbox_fin.lt_top⟩
          have hto_m : Measurable (Graham.Periodization.toTorus (L n)) := by
            refine Measurable.of_eval fun i => ?_
            fin_cases i
            · exact (QuotientAddGroup.continuous_mk.measurable).comp (Complex.continuous_re.measurable.div_const _)
            · exact (QuotientAddGroup.continuous_mk.measurable).comp (Complex.continuous_im.measurable.div_const _)
          exact ⟨(hGm.comp hto_m).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have hfp_m : Measurable (fp n) := Graham.Periodization.periodize_measurable (hf_meas n)
              have hfp_01 : ∀ w, fp n w ∈ Icc (0 : ℝ) 1 := Graham.Periodization.periodize_mem_Icc (hf01 n)
              have h1 := torusDiskAvg_mem_Icc (L := L n) (hr_pos n) hfp_m hfp_01
                (shiftL (L n) y (Graham.Periodization.toTorus (L n) z))
              have h2 := torusDiskAvg_mem_Icc (L := L n) (hr_pos n) hfp_m hfp_01
                (Graham.Periodization.toTorus (L n) z)
              have hd : |torusDiskAvg (L n) (r n) (fp n) (shiftL (L n) y (Graham.Periodization.toTorus (L n) z)) -
                  torusDiskAvg (L n) (r n) (fp n) (Graham.Periodization.toTorus (L n) z)| ≤ 1 :=
                abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
              dsimp only [G]
              rw [← sq_abs]; nlinarith [abs_nonneg (torusDiskAvg (L n) (r n) (fp n) (shiftL (L n) y (Graham.Periodization.toTorus (L n) z)) -
                  torusDiskAvg (L n) (r n) (fp n) (Graham.Periodization.toTorus (L n) z))])⟩
        exact setIntegral_mono_set hGbox_int (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun z hz => hball_sub hz)
      have hBvol : MeasureTheory.volume.real (Metric.ball (0 : ℂ) (30 * H n)) = Real.pi * (30 * H n) ^ 2 := by
        rw [Measure.real, volume_ball_complex_toReal 0 (by positivity)]
      have hm_abs : Measurable (fun x : ℂ => |p (x + y) - p x|) :=
        continuous_abs.measurable.comp ((hp_m.comp (measurable_id.add measurable_const)).sub hp_m)
      have hint1 : IntegrableOn (fun x => |p (x + y) - p x|) (Metric.ball (0 : ℂ) (30 * H n)) MeasureTheory.volume :=
        integrableOn_ball_of_bounded hm_abs
          (M := 1) (fun x => by
            rw [abs_abs]; exact abs_le.mpr ⟨by linarith [(hp_01 (x + y)).1, (hp_01 x).2],
                                            by linarith [(hp_01 (x + y)).2, (hp_01 x).1]⟩) 0 (30 * H n)
      have hm_sq : Measurable (fun x : ℂ => (p (x + y) - p x) ^ 2) :=
        ((hp_m.comp (measurable_id.add measurable_const)).sub hp_m).pow_const 2
      have hint2 : IntegrableOn (fun x => (p (x + y) - p x) ^ 2) (Metric.ball (0 : ℂ) (30 * H n)) MeasureTheory.volume :=
        integrableOn_ball_of_bounded hm_sq
          (M := 1) (fun x => by
            rw [abs_of_nonneg (sq_nonneg _)]
            have h1 := hp_01 (x + y); have h2 := hp_01 x
            have hd : |p (x + y) - p x| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
            rw [← sq_abs]; nlinarith [abs_nonneg (p (x + y) - p x)]) 0 (30 * H n)
      let avg1 : ℝ := (1 / (Real.pi * (30 * H n) ^ 2)) * ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x|
      have hcs : avg1 ^ 2 ≤ (1 / (Real.pi * (30 * H n) ^ 2)) *
          ∫ x in Metric.ball (0 : ℂ) (30 * H n), (p (x + y) - p x) ^ 2 := by
        have hnn : 0 ≤ ∫ x in Metric.ball (0 : ℂ) (30 * H n), (|p (x + y) - p x| - avg1) ^ 2 :=
          setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
        have hexp : ∀ x, (|p (x + y) - p x| - avg1) ^ 2 =
            (p (x + y) - p x) ^ 2 - 2 * avg1 * |p (x + y) - p x| + avg1 ^ 2 := fun x => by
          rw [sub_sq, sq_abs]; ring
        simp_rw [hexp] at hnn
        have hc_int : IntegrableOn (fun _x : ℂ => avg1 ^ 2) (Metric.ball (0 : ℂ) (30 * H n)) MeasureTheory.volume :=
          integrableOn_const (hs := measure_ball_lt_top.ne)
        have hsub_int : IntegrableOn (fun x : ℂ => (p (x + y) - p x) ^ 2 - 2 * avg1 * |p (x + y) - p x|)
            (Metric.ball (0 : ℂ) (30 * H n)) MeasureTheory.volume :=
          hint2.sub (hint1.const_mul (2 * avg1))
        rw [integral_add hsub_int hc_int,
          integral_sub hint2 (hint1.const_mul (2 * avg1)), integral_const_mul (2 * avg1),
          setIntegral_const, smul_eq_mul, hBvol] at hnn
        have hA_eq : ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x| =
            (Real.pi * (30 * H n) ^ 2) * avg1 := by
          dsimp only [avg1]; field_simp [Real.pi_ne_zero, hH.ne']
        rw [hA_eq] at hnn
        have hposB : 0 < Real.pi * (30 * H n) ^ 2 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hposB]
        nlinarith
      have hsq_lt : avg1 ^ 2 < (ε / 2) ^ 2 := by
        have hlt_T := hn_L2 y hy_lt.le
        have hratio : (1 / (Real.pi * (30 * H n) ^ 2)) * (L n) ^ 2 = 1000 ^ 2 / (Real.pi * 900) := by
          dsimp only [L]; field_simp [Real.pi_ne_zero, hH.ne']; ring
        calc avg1 ^ 2 ≤ (1 / (Real.pi * (30 * H n) ^ 2)) *
              ((L n) ^ 2 * ∫ t : T2, (torusDiskAvg (L n) (r n) (fp n) (shiftL (L n) y t) -
                torusDiskAvg (L n) (r n) (fp n) t) ^ 2) :=
              le_trans hcs (mul_le_mul_of_nonneg_left hL2_ball (by positivity))
          _ = (1000 ^ 2 / (Real.pi * 900)) *
              ∫ t : T2, (torusDiskAvg (L n) (r n) (fp n) (shiftL (L n) y t) -
                torusDiskAvg (L n) (r n) (fp n) t) ^ 2 := by rw [← mul_assoc, hratio]
          _ < (1000 ^ 2 / (Real.pi * 900)) * δ := mul_lt_mul_of_pos_left hlt_T (by positivity)
          _ = (ε / 2) ^ 2 := by dsimp only [δ]; field_simp [Real.pi_ne_zero]
      have havg_nn : 0 ≤ avg1 :=
        mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => abs_nonneg _))
      have havg_le : avg1 ≤ ε / 2 := by nlinarith
      have hposB : 0 < Real.pi * (30 * H n) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left havg_le hposB.le
      dsimp only [avg1] at hmul
      rwa [← mul_assoc, mul_one_div_cancel hposB.ne', one_mul] at hmul
    have hint_y : IntegrableOn (fun y : ℂ => ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x|)
        (Metric.ball (0 : ℂ) (r n)) MeasureTheory.volume := by
      have hj : Measurable (fun q : ℂ × ℂ => |p (q.2 + q.1) - p q.2|) :=
        continuous_abs.measurable.comp ((hp_m.comp (measurable_snd.add measurable_fst)).sub (hp_m.comp measurable_snd))
      have hm : Measurable (fun y : ℂ => ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x|) :=
        (hj.stronglyMeasurable.integral_prod_right' (ν := MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) (30 * H n)))).measurable
      refine integrableOn_ball_of_bounded hm (M := Real.pi * (30 * H n) ^ 2) (fun y => by
        rw [abs_of_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => abs_nonneg _))]
        have hm_abs_y : Measurable (fun x : ℂ => |p (x + y) - p x|) :=
          continuous_abs.measurable.comp ((hp_m.comp (measurable_id.add measurable_const)).sub hp_m)
        calc ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x|
            ≤ ∫ _x in Metric.ball (0 : ℂ) (30 * H n), (1 : ℝ) :=
              setIntegral_mono_on
                (integrableOn_ball_of_bounded hm_abs_y
                  (M := 1) (fun x => by
                    rw [abs_abs]; exact abs_le.mpr ⟨by linarith [(hp_01 (x + y)).1, (hp_01 x).2],
                                                    by linarith [(hp_01 (x + y)).2, (hp_01 x).1]⟩) 0 (30 * H n))
                (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                fun x _ => abs_le.mpr ⟨by linarith [(hp_01 (x + y)).1, (hp_01 x).2],
                                       by linarith [(hp_01 (x + y)).2, (hp_01 x).1]⟩
          _ = Real.pi * (30 * H n) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
                volume_ball_complex_toReal 0 (by positivity)]) 0 (r n)
    have hnn_all : 0 ≤ (1 / (Real.pi * (30 * H n) ^ 2)) * (1 / (Real.pi * (r n) ^ 2)) *
        ∫ y in Metric.ball (0 : ℂ) (r n), ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x| :=
      mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
        setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => abs_nonneg _)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_all]
    have hbound : (1 / (Real.pi * (30 * H n) ^ 2)) * (1 / (Real.pi * (r n) ^ 2)) *
        ∫ y in Metric.ball (0 : ℂ) (r n), ∫ x in Metric.ball (0 : ℂ) (30 * H n), |p (x + y) - p x| ≤ ε / 2 := by
      calc _ ≤ (1 / (Real.pi * (30 * H n) ^ 2)) * (1 / (Real.pi * (r n) ^ 2)) *
            ∫ _y in Metric.ball (0 : ℂ) (r n), ((Real.pi * (30 * H n) ^ 2) * (ε / 2)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on hint_y (integrableOn_const (hs := measure_ball_lt_top.ne))
                Metric.isOpen_ball.measurableSet hinner) (by positivity)
        _ = ε / 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 (hr_pos n)]
            field_simp [Real.pi_ne_zero, hH.ne', (hr_pos n).ne']
    linarith
  exact Filter.eventually_atTop.mp hall

#print axioms exists_torus_gap_exponent
#print axioms torusDiskAvg_L2_approx_of_gap
#print axioms annulusEnergy_comp_lipschitz_tendsto_zero
#print axioms periodize_comp_diskAvg_eq
#print axioms torusDiskAvg_shift_L2_tendsto_zero_of_gap
#print axioms diskAvg_shift_L1_tendsto_zero_of_gap

end Graham.TorusGapSelection

