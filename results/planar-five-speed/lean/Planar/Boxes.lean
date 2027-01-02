import Planar.Reduction
import Mathlib.Analysis.SpecificLimits.Normed

/-! Sum the wide section directly from the four factors of M in the flux.
The per-bin hypothesis includes the extra angular width F and the loss
to exceptional free lines, and has only three powers of the logarithm. -/
open Set Filter MeasureTheory
set_option autoImplicit false
noncomputable section
namespace Planar
variable (S : System) (D : Sections)

def weight (M : ℝ) : ℝ :=
  M ^ (-1 - 2 / S.α) * M ^ (1 - 2 / S.α) * M * M ^ 2

theorem weight_bound (n : ℕ) : weight S (2 ^ n) ≤ (1 / 2 : ℝ) ^ n := by
  let M := (2 : ℝ) ^ n
  have h : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hm : 0 < M := by linarith
  calc
    _ = M ^ ((-1 - 2 / S.α) + (1 - 2 / S.α) + 1 + (2 : ℝ)) := by
      rw [Real.rpow_add hm, Real.rpow_add hm, Real.rpow_add hm, Real.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rfl
    _ ≤ M ^ (-(1 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le h
      have a := S.pos
      have b := S.sub
      field_simp
      linarith
    _ = _ := by rw [Real.rpow_neg hm.le, Real.rpow_one, one_div, inv_pow]

theorem sum_bins (E : ℕ → Set Phase) {C : ℝ} (hc : 0 ≤ C)
    (charge : ∀ n : ℕ, volume (E n) ≤ ENNReal.ofReal (C * weight S (2 ^ n))) :
    volume (⋃ n, E n) ≤ ENNReal.ofReal (C * 2) := by
  have seq := (hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C
  apply le_trans (measure_iUnion_le E)
  have h (n : ℕ) := (charge n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (weight_bound S n) hc))
  refine (ENNReal.tsum_le_tsum h).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) seq.summable,
    seq.tsum_eq]
  norm_num

structure Grid where
  sizes : ℝ → Finset ℕ
  bins : ℝ → Box → ℕ → ℕ → Set Phase

def wideCost (V : ℝ) (B : Box) :=
  (D.c / 4) * B.h * B.j * V ^ (6 - 12 / S.α) * loss S V *
    (side S V ^ 2 * loss S V * Real.log (side S V) ^ 3)

variable (G : Grid)
structure WideInputs : Prop where
  cover : ∀ᶠ W : ℝ in atTop, ∀ B : Box,
    D.wide W B ⊆ ⋃ h ∈ G.sizes W, ⋃ n, G.bins W B h n
  count : ∀ᶠ W : ℝ in atTop,
    ((G.sizes W).card : ℝ) ≤ 2 * Real.log (side S (scale W))
  boxes : ∀ᶠ W : ℝ in atTop, ∀ (B : Box) h, h ∈ G.sizes W → ∀ n : ℕ,
    volume (G.bins W B h n) ≤
      ENNReal.ofReal (wideCost S D (scale W) B * weight S (2 ^ n))

theorem expansion_of_bins (i : WideInputs S D G) :
    Charge D D.wide (fun V => cost S V 2) := by
  filter_upwards [i.cover, i.count, i.boxes, eventually_ge_atTop (0 : ℝ)]
    with W hc hn hb hw B
  let V := scale W
  have v : 0 ≤ V := Real.rpow_nonneg hw _
  have hl : 0 ≤ Real.log (side S V) := by
    have : 0 ≤ ((G.sizes W).card : ℝ) := by positivity
    change _ ≤ 2 * Real.log (side S V) at hn
    linarith
  have w : 0 ≤ wideCost S D V B := by
    have := D.pos
    have := B.hp
    have := B.jp
    have hf : 0 ≤ loss S V := Real.rpow_nonneg (Real.rpow_nonneg v _) _
    unfold wideCost
    positivity
  apply le_trans (measure_mono (hc B))
  apply le_trans (measure_biUnion_finset_le (G.sizes W) (fun h => ⋃ n, G.bins W B h n))
  apply le_trans (Finset.sum_le_sum (fun h hh => sum_bins S _ w (hb B h hh)))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_right hn (mul_nonneg w (by norm_num)))
  unfold cost wideCost V
  exact le_of_eq (by ring)
end Planar
#print axioms Planar.expansion_of_bins
