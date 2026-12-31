import DiskAvg
import FourierDecay
import GapSelection
import PathLimit
import Spindle
import SpindleLimit
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Initial Polynomial-Scale Bound (Appendix B)

Purely finitary formalization of the initial polynomial-scale estimate in Part II:
1. Pointwise simplex/ramp/spindle inequalities (`lK_ge_one_sub_gK_sum`,
   `perturbed_spindle_weighted`, `phi_lower_bounds_alternation`, `spindle_four_step_ladder`).
2. Finitary Plancherel anti-alternation bound on `UnitAddTorus (Fin 2)` using
   `Graham.FourierDecay.antiAlternation_multiplier_lower_bound`.
3. Finitary edge rule on `B_25`, rotated `H`-spindle fullness on `B_15`,
   seven-step spindle induction to `B_1`, and scale comparison against `s ∈ [H⁻⁵, H⁻¹]`.
-/

noncomputable section

open scoped Real BigOperators ComplexConjugate Classical
open MeasureTheory Filter Topology Set UnitAddTorus
open Graham.PathLimit Graham.DiskAvg Graham.FourierDecay

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Graham.InitialScale

/-! ### 1. Pointwise ramp, alternation, and spindle inequalities -/

/-- The decreasing mask `g_k(z) = clamp(1 + k (z - 1/2))`. -/
def gK (k : ℕ) (z : ℝ) : ℝ := clamp (1 + (k : ℝ) * (z - 1 / 2))

/-- The increasing mask `l_k(z) = clamp(k z - 3)`. -/
def lK (k : ℕ) (z : ℝ) : ℝ := clamp ((k : ℝ) * z - 3)

lemma gK_mem_Icc (k : ℕ) (z : ℝ) : gK k z ∈ Icc (0 : ℝ) 1 := clamp_mem_Icc _

lemma lK_mem_Icc (k : ℕ) (z : ℝ) : lK k z ∈ Icc (0 : ℝ) 1 := clamp_mem_Icc _

lemma gK_continuous (k : ℕ) : Continuous (gK k) :=
  clamp_continuous.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))

lemma lK_continuous (k : ℕ) : Continuous (lK k) :=
  clamp_continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)

lemma lK_le_rampL {k : ℕ} {δ z : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ) (hδk : δ ≤ 1 / (k : ℝ)) :
    lK k z ≤ rampL δ z := by
  unfold lK rampL clamp
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hz : 0 ≤ z
  · have h1 : (k : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by
      have := (le_div_iff₀ hkpos).mp hδk; linarith)
    have h2 : (k : ℝ) * z ≤ z / δ := by
      calc (k : ℝ) * z ≤ (1 / δ) * z := mul_le_mul_of_nonneg_right h1 hz
        _ = z / δ := one_div_mul_eq_div _ _
    exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
  · push Not at hz
    have hneg : (k : ℝ) * z - 3 ≤ 0 := by nlinarith
    have hmin : min 1 ((k : ℝ) * z - 3) ≤ 0 := le_trans (min_le_right _ _) hneg
    rw [max_eq_left hmin]
    exact le_max_left 0 _

/-- Finitary pointwise simplex inequality:
for `z` in the 3-colour simplex, `0 < δ ≤ 1`, and `k' ≥ 2 * k / δ`,
`1 - δ - ∑_{d ≠ c} g_k(z_d) ≤ l_{k'}(z_c)`. -/
theorem lK_ge_one_sub_gK_sum {k k' : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hkk' : 2 * (k : ℝ) ≤ δ * (k' : ℝ)) {v : Fin 3 → ℝ}
    (_hv0 : ∀ c, 0 ≤ v c) (hvsum : ∑ c : Fin 3, v c = 1) (c : Fin 3) :
    1 - δ - ∑ d ∈ Finset.univ.erase c, gK k (v d) ≤ lK k' (v c) := by
  have hk'pos : 0 ≤ (k' : ℝ) := Nat.cast_nonneg k'
  by_cases hbig : 4 ≤ (k' : ℝ) * v c
  · have hl : lK k' (v c) = 1 := by
      unfold lK clamp
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [hl]
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.univ.erase c, gK k (v d) :=
      Finset.sum_nonneg fun d _ => (gK_mem_Icc k (v d)).1
    linarith
  · push Not at hbig
    have hsum3 : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_three] using hvsum
    have hex : ∃ d ∈ Finset.univ.erase c, (1 - v c) / 2 ≤ v d := by
      fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rcases le_total (v 1) (v 2) with h | h
        · exact ⟨2, by decide, by linarith⟩
        · exact ⟨1, by decide, by linarith⟩
      · rcases le_total (v 0) (v 2) with h | h
        · exact ⟨2, by decide, by linarith⟩
        · exact ⟨0, by decide, by linarith⟩
      · rcases le_total (v 0) (v 1) with h | h
        · exact ⟨1, by decide, by linarith⟩
        · exact ⟨0, by decide, by linarith⟩
    obtain ⟨d₀, hd₀_mem, hd₀_ge⟩ := hex
    have hkv : (k : ℝ) * v c ≤ 2 * δ := by
      by_cases hk0 : k = 0
      · subst hk0; simp; linarith
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hk'p : (0 : ℝ) < (k' : ℝ) := by nlinarith
        have hvc : v c < 4 / (k' : ℝ) := (lt_div_iff₀ hk'p).mpr (by linarith)
        have hmul : (k : ℝ) * v c ≤ (k : ℝ) * (4 / (k' : ℝ)) :=
          mul_le_mul_of_nonneg_left hvc.le hkpos.le
        have h4 : (k : ℝ) * (4 / (k' : ℝ)) ≤ 2 * δ := by
          rw [mul_div_assoc', div_le_iff₀ hk'p]; linarith
        linarith
    have hg_ge : 1 - δ ≤ gK k (v d₀) := by
      unfold gK clamp
      have harg : 1 - δ ≤ 1 + (k : ℝ) * (v d₀ - 1 / 2) := by
        have h1 : (1 - v c) / 2 - 1 / 2 = -(v c / 2) := by ring
        have h2 : -(v c / 2) ≤ v d₀ - 1 / 2 := by linarith
        have h3 : (k : ℝ) * (-(v c / 2)) ≤ (k : ℝ) * (v d₀ - 1 / 2) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
        linarith
      exact le_max_of_le_right (le_min (by linarith) harg)
    have hsum_ge : 1 - δ ≤ ∑ d ∈ Finset.univ.erase c, gK k (v d) := by
      calc 1 - δ ≤ gK k (v d₀) := hg_ge
        _ ≤ ∑ d ∈ Finset.univ.erase c, gK k (v d) :=
            Finset.single_le_sum (fun d _ => (gK_mem_Icc k (v d)).1) hd₀_mem
    linarith [(lK_mem_Icc k' (v c)).1]

/-- Pointwise `Phi` compatibility of `(g_k, g_k, l_k)`:
if `a, b, c ∈ [0, 1]` satisfy `Phi a b c = 0`, then `Phi (g_k a) (g_k b) (l_k c) = 0`. -/
theorem Phi_gK_gK_lK_eq_zero {k : ℕ} (hk : 10 ≤ k) {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hPhi : Phi a b c = 0) :
    Phi (gK k a) (gK k b) (lK k c) = 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Phi_eq_zero_iff (gK_mem_Icc k a).1 (gK_mem_Icc k b).1 (lK_mem_Icc k c).1]
  by_cases hga : gK k a = 0
  · exact Or.inl hga
  by_cases hgb : gK k b = 0
  · exact Or.inr (Or.inl hgb)
  by_cases hlc : lK k c = 0
  · exact Or.inr (Or.inr (Or.inl hlc))
  -- All three masked entries are strictly positive, so `a > 1/2 - 1/k`, `b > 1/2 - 1/k`, `c > 3/k`.
  have ha_gt : 1 / 2 - 1 / (k : ℝ) < a := by
    by_contra hle; push Not at hle
    apply hga; unfold gK clamp
    have h1 : 1 + (k : ℝ) * (a - 1 / 2) ≤ 0 := by
      have : (k : ℝ) * (a - 1 / 2) ≤ (k : ℝ) * (-(1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hkpos.le
      rw [mul_neg, mul_one_div_cancel hkpos.ne'] at this; linarith
    exact max_eq_left (le_trans (min_le_right _ _) h1)
  have hb_gt : 1 / 2 - 1 / (k : ℝ) < b := by
    by_contra hle; push Not at hle
    apply hgb; unfold gK clamp
    have h1 : 1 + (k : ℝ) * (b - 1 / 2) ≤ 0 := by
      have : (k : ℝ) * (b - 1 / 2) ≤ (k : ℝ) * (-(1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hkpos.le
      rw [mul_neg, mul_one_div_cancel hkpos.ne'] at this; linarith
    exact max_eq_left (le_trans (min_le_right _ _) h1)
  have hc_gt : 3 / (k : ℝ) < c := by
    by_contra hle; push Not at hle
    apply hlc; unfold lK clamp
    have h1 : (k : ℝ) * c - 3 ≤ 0 := by
      have : (k : ℝ) * c ≤ (k : ℝ) * (3 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hle hkpos.le
      rw [mul_div_cancel₀ _ hkpos.ne'] at this; linarith
    exact max_eq_left (le_trans (min_le_right _ _) h1)
  have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha_pos : 0 < a := by
    have : 1 / (k : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hk10
    linarith
  have hb_pos : 0 < b := by
    have : 1 / (k : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hk10
    linarith
  have hc_pos : 0 < c := by
    have : 0 < 3 / (k : ℝ) := by positivity
    linarith
  have hsum_gt : 1 < a + b + c := by
    have h1 : 3 / (k : ℝ) = 3 * (1 / (k : ℝ)) := by ring
    have h2 : 0 < 1 / (k : ℝ) := by positivity
    linarith
  rw [Phi_eq_zero_iff ha.1 hb.1 hc.1] at hPhi
  rcases hPhi with h | h | h | h <;> linarith

/-- Perturbed weighted Moser spindle bound (`TriangleSpindle.spindle` applied at `t = 4/7 + ε + γ`):
if `w : Fin 7 → [0, 1]` and `q : Fin 7 × Fin 7 → [0, 1]` satisfy `q e ≥ 3/7 - ε` and
`Phi (w e.1) (w e.2) (q e) ≤ γ²` on every spindle edge (with `0 < γ ≤ 1/100`, `0 ≤ ε ≤ 1/100`),
then `∑ i, w i ≤ 2 + (7 / 2) * ε + (21 / 2) * γ`. -/
theorem perturbed_spindle_weighted {ε γ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 100)
    (w : Fin 7 → ℝ) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    (q : Fin 7 × Fin 7 → ℝ) (hq : ∀ e ∈ Graham.Spindle.edges, (3 / 7 : ℝ) - ε ≤ q e)
    (hPhi : ∀ e ∈ Graham.Spindle.edges, Phi (w e.1) (w e.2) (q e) ≤ γ ^ 2) :
    (∑ i : Fin 7, w i) ≤ 2 + (7 / 2) * ε + (21 / 2) * γ := by
  let w' : Fin 7 → ℝ := fun i => if w i ≤ γ then 0 else w i
  have hw'_mem : ∀ i, w' i ∈ Icc (0 : ℝ) 1 := fun i => by
    dsimp only [w']; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hw i
  have hw_le : ∀ i, w i ≤ w' i + γ := fun i => by
    dsimp only [w']; split_ifs with h <;> linarith
  let t : ℝ := 4 / 7 + ε + γ
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht_top : 3 * t ≤ 2 := by dsimp only [t]; linarith
  have hedge : ∀ e ∈ Graham.Spindle.edges, TriangleSpindle.Edge t (w' e.1) (w' e.2) := by
    intro e he
    dsimp only [w']
    by_cases h1 : w e.1 ≤ γ
    · simp only [h1, ↓reduceIte]; exact Or.inl rfl
    by_cases h2 : w e.2 ≤ γ
    · simp only [h2, ↓reduceIte]; exact Or.inr (Or.inl rfl)
    simp only [h1, h2, ↓reduceIte]
    right; right
    push Not at h1 h2
    have hqe := hq e he
    have hPe := hPhi e he
    have hmin_ge : γ ≤ min (w e.1) (min (w e.2) (q e)) :=
      le_min h1.le (le_min h2.le (by linarith))
    have hprod : γ * max 0 (w e.1 + w e.2 + q e - 1) ≤ γ ^ 2 := by
      calc γ * max 0 (w e.1 + w e.2 + q e - 1)
          ≤ min (w e.1) (min (w e.2) (q e)) * max 0 (w e.1 + w e.2 + q e - 1) :=
            mul_le_mul_of_nonneg_right hmin_ge (le_max_left _ _)
        _ = Phi (w e.1) (w e.2) (q e) := rfl
        _ ≤ γ ^ 2 := hPe
    have hmax_le : max 0 (w e.1 + w e.2 + q e - 1) ≤ γ := by nlinarith
    have hsum_le : w e.1 + w e.2 + q e - 1 ≤ γ := le_trans (le_max_right _ _) hmax_le
    dsimp only [t]; linarith
  simp only [Graham.Spindle.edges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff] at hedge
  obtain ⟨ab, ac, bc, bd, cd, ae, af, ef, eg, fg, dg, _⟩ := hedge
  have hsum_w' : ∑ i : Fin 7, w' i ≤ 7 * t / 2 := by
    rw [show ∑ i : Fin 7, w' i = w' 0 + w' 1 + w' 2 + w' 3 + w' 4 + w' 5 + w' 6 by
      simp only [Fin.sum_univ_succ]; norm_num; ring]
    rcases le_or_gt (w' 0 + w' 1 + w' 2 + w' 3 + w' 4 + w' 5 + w' 6) 2 with hsmall | hbig
    · dsimp only [t]; linarith
    · have hsp := (TriangleSpindle.spindle ht0 ht_top (hw'_mem 0).2 (hw'_mem 1).2 (hw'_mem 2).2
        (hw'_mem 3).2 (hw'_mem 4).2 (hw'_mem 5).2 (hw'_mem 6).2
        ab ac bc bd cd ae af ef eg fg dg hbig).1
      linarith
  have hsum_w : ∑ i : Fin 7, w i ≤ (∑ i : Fin 7, w' i) + 7 * γ := by
    calc ∑ i : Fin 7, w i ≤ ∑ i : Fin 7, (w' i + γ) := Finset.sum_le_sum fun i _ => hw_le i
      _ = (∑ i : Fin 7, w' i) + 7 * γ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
  dsimp only [t] at hsum_w'
  linarith

/-- Pointwise quantitative alternation bounds from `Phi`. -/
theorem phi_lower_bounds_alternation {u v p η : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hp1 : p ≤ 1)
    (hη : 0 < η) (hηp : η ≤ p) :
    max 0 (u + v - 1) ^ 2 ≤ Phi u v p / η ∧
    min u v ≤ (2 / η ^ 2) * Phi u v p + (2 / η) * max 0 (1 - u - v) := by
  have hη1 : η ≤ 1 := le_trans hηp hp1
  constructor
  · rw [le_div_iff₀ hη]
    by_cases huv : u + v - 1 ≤ 0
    · rw [max_eq_left huv]; norm_num
      exact Phi_nonneg hu.1 hv.1 (le_trans hη.le hηp)
    · push Not at huv
      rw [max_eq_right huv.le]
      have hu_ge : u + v - 1 ≤ u := by linarith [hv.2]
      have hv_ge : u + v - 1 ≤ v := by linarith [hu.2]
      have huv_le1 : u + v - 1 ≤ 1 := by linarith [hu.2, hv.2]
      have hmin : min (u + v - 1) η ≤ min u (min v p) :=
        le_min (le_trans (min_le_left _ _) hu_ge)
          (le_min (le_trans (min_le_left _ _) hv_ge) (le_trans (min_le_right _ _) hηp))
      have hpos : u + v - 1 + η ≤ max 0 (u + v + p - 1) :=
        le_trans (by linarith) (le_max_right 0 _)
      have hPhi_ge : min (u + v - 1) η * (u + v - 1 + η) ≤ Phi u v p := by
        unfold Phi
        exact mul_le_mul hmin hpos (by linarith) (le_min hu.1 (le_min hv.1 (by linarith)))
      rcases le_total (u + v - 1) η with hle | hge
      · rw [min_eq_left hle] at hPhi_ge
        nlinarith
      · rw [min_eq_right hge] at hPhi_ge
        have hsq : (u + v - 1) ^ 2 ≤ u + v - 1 := by nlinarith
        nlinarith
  · by_cases hgap : η / 2 ≤ 1 - u - v
    · have h1 : 1 ≤ (2 / η) * max 0 (1 - u - v) := by
        have h2 : (2 / η) * (η / 2) = 1 := by field_simp
        calc (1 : ℝ) = (2 / η) * (η / 2) := h2.symm
          _ ≤ (2 / η) * max 0 (1 - u - v) :=
              mul_le_mul_of_nonneg_left (le_trans hgap (le_max_right 0 _)) (by positivity)
      have hmin1 : min u v ≤ 1 := le_trans (min_le_left _ _) hu.2
      have hPhi_nn : 0 ≤ (2 / η ^ 2) * Phi u v p :=
        mul_nonneg (by positivity) (Phi_nonneg hu.1 hv.1 (le_trans hη.le hηp))
      linarith
    · push Not at hgap
      have hsum_ge : η / 2 ≤ max 0 (u + v + p - 1) :=
        le_trans (by linarith) (le_max_right 0 _)
      have hPhi_ge : min (min u v) p * (η / 2) ≤ Phi u v p := by
        have heq : min (min u v) p = min u (min v p) := min_assoc u v p
        rw [heq]; unfold Phi
        exact mul_le_mul_of_nonneg_left hsum_ge (le_min hu.1 (le_min hv.1 (by linarith)))
      have hRHS_nn : 0 ≤ (2 / η) * max 0 (1 - u - v) := mul_nonneg (by positivity) (le_max_left _ _)
      rcases le_total (min u v) p with hle | hge
      · rw [min_eq_left hle] at hPhi_ge
        have h1 : (2 / η ^ 2) * Phi u v p ≥ (min u v) / η := by
          have : (2 / η ^ 2) * (min u v * (η / 2)) = min u v / η := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left hPhi_ge (show (0 : ℝ) ≤ 2 / η ^ 2 by positivity)]
        have h2 : min u v ≤ min u v / η := by
          rw [le_div_iff₀ hη]
          nlinarith [le_min hu.1 hv.1]
        linarith
      · rw [min_eq_right hge] at hPhi_ge
        have h1 : 1 ≤ (2 / η ^ 2) * Phi u v p := by
          have : (2 / η ^ 2) * (η * (η / 2)) = 1 := by field_simp
          have h2 : η * (η / 2) ≤ p * (η / 2) := mul_le_mul_of_nonneg_right hηp (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (le_trans h2 hPhi_ge) (show (0 : ℝ) ≤ 2 / η ^ 2 by positivity)]
        have hmin1 : min u v ≤ 1 := le_trans (min_le_left _ _) hu.2
        linarith

/-- Finitary 4-step Moser spindle fullness ladder:
if every vertex `i : Fin 7` carries a 3-colour probability vector `p i`, and along every
directed spindle edge `(u, v)` the approximate exclusion `p u c ≥ 1/2 - τ_j → p v c < η_j`
holds at three nested thresholds `η₀ ≤ 2 τ₁`, `η₁ ≤ 2 τ₂`, `η₂ ≤ 2 τ₃`, `η₃ = 1/100`,
then vertex `0` has `η₀ ≤ p 0 c` for all colours `c : Fin 3`. -/
theorem spindle_four_step_ladder
    {τ₁ τ₂ τ₃ η₀ η₁ η₂ η₃ : ℝ}
    (hτ12 : τ₁ ≤ τ₂) (hτ23 : τ₂ ≤ τ₃)
    (hη01 : η₀ ≤ 2 * τ₁) (hη12 : η₁ ≤ 2 * τ₂) (hη23 : η₂ ≤ 2 * τ₃)
    (hη3 : η₃ < 1 / 3)
    (p : Fin 7 → Fin 3 → ℝ)
    (_hp0 : ∀ i c, 0 ≤ p i c) (hpsum : ∀ i, ∑ c : Fin 3, p i c = 1)
    (hrule1 : ∀ e ∈ Graham.Spindle.edges, ∀ c : Fin 3,
      (1 / 2 - τ₁ ≤ p e.1 c → p e.2 c < η₁) ∧ (1 / 2 - τ₁ ≤ p e.2 c → p e.1 c < η₁))
    (hrule2 : ∀ e ∈ Graham.Spindle.edges, ∀ c : Fin 3,
      (1 / 2 - τ₂ ≤ p e.1 c → p e.2 c < η₂) ∧ (1 / 2 - τ₂ ≤ p e.2 c → p e.1 c < η₂))
    (hrule3 : ∀ e ∈ Graham.Spindle.edges, ∀ c : Fin 3,
      (1 / 2 - τ₃ ≤ p e.1 c → p e.2 c < η₃) ∧ (1 / 2 - τ₃ ≤ p e.2 c → p e.1 c < η₃)) :
    ∀ c : Fin 3, η₀ ≤ p 0 c := by
  -- Helper: pick a maximizing colour at vertex `i`; it always has weight ≥ 1/3,
  -- and if some colour has weight < 2 * τ then the maximizer has weight ≥ 1/2 - τ.
  have hmax_ex : ∀ i : Fin 7, ∃ c : Fin 3, ∀ d : Fin 3, p i d ≤ p i c := fun i =>
    Finset.exists_max_image Finset.univ (p i) Finset.univ_nonempty |> fun ⟨c, _, hc⟩ => ⟨c, fun d => hc d (Finset.mem_univ d)⟩
  choose pick hpick using hmax_ex
  have hpick_third : ∀ i : Fin 7, 1 / 3 ≤ p i (pick i) := fun i => by
    have hsum := hpsum i
    rw [Fin.sum_univ_three] at hsum
    linarith [hpick i 0, hpick i 1, hpick i 2]
  have hpick_of_small : ∀ (i : Fin 7) (τ : ℝ), (∃ c : Fin 3, p i c < 2 * τ) →
      1 / 2 - τ ≤ p i (pick i) := by
    intro i τ ⟨c, hc⟩
    have hsum := hpsum i
    rw [Fin.sum_univ_three] at hsum
    fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc <;>
      linarith [hpick i 0, hpick i 1, hpick i 2]
  by_contra hnot
  push Not at hnot
  obtain ⟨c₀, hc₀⟩ := hnot
  have h0_big : 1 / 2 - τ₁ ≤ p 0 (pick 0) :=
    hpick_of_small 0 τ₁ ⟨c₀, lt_of_lt_of_le hc₀ hη01⟩
  -- Extract the relevant edges of the Moser spindle
  have he01 : ((0 : Fin 7), (1 : Fin 7)) ∈ Graham.Spindle.edges := by decide
  have he02 : ((0 : Fin 7), (2 : Fin 7)) ∈ Graham.Spindle.edges := by decide
  have he13 : ((1 : Fin 7), (3 : Fin 7)) ∈ Graham.Spindle.edges := by decide
  have he04 : ((0 : Fin 7), (4 : Fin 7)) ∈ Graham.Spindle.edges := by decide
  have he05 : ((0 : Fin 7), (5 : Fin 7)) ∈ Graham.Spindle.edges := by decide
  have he46 : ((4 : Fin 7), (6 : Fin 7)) ∈ Graham.Spindle.edges := by decide
  -- Distance-1 vertices (1, 2, 4, 5) have `pick 0` < η₁ ≤ 2 τ₂, so their maximizer is ≥ 1/2 - τ₂.
  have h1_big : 1 / 2 - τ₂ ≤ p 1 (pick 1) :=
    hpick_of_small 1 τ₂ ⟨pick 0, lt_of_lt_of_le ((hrule1 _ he01 (pick 0)).1 h0_big) hη12⟩
  have h2_big : 1 / 2 - τ₂ ≤ p 2 (pick 2) :=
    hpick_of_small 2 τ₂ ⟨pick 0, lt_of_lt_of_le ((hrule1 _ he02 (pick 0)).1 h0_big) hη12⟩
  have h4_big : 1 / 2 - τ₂ ≤ p 4 (pick 4) :=
    hpick_of_small 4 τ₂ ⟨pick 0, lt_of_lt_of_le ((hrule1 _ he04 (pick 0)).1 h0_big) hη12⟩
  have h5_big : 1 / 2 - τ₂ ≤ p 5 (pick 5) :=
    hpick_of_small 5 τ₂ ⟨pick 0, lt_of_lt_of_le ((hrule1 _ he05 (pick 0)).1 h0_big) hη12⟩
  -- Distance-2 vertices (3, 6) have `pick 1` / `pick 4` < η₂ ≤ 2 τ₃, so their maximizer is ≥ 1/2 - τ₃.
  have h3_big : 1 / 2 - τ₃ ≤ p 3 (pick 3) :=
    hpick_of_small 3 τ₃ ⟨pick 1, lt_of_lt_of_le ((hrule2 _ he13 (pick 1)).1 h1_big) hη23⟩
  have h6_big : 1 / 2 - τ₃ ≤ p 6 (pick 6) :=
    hpick_of_small 6 τ₃ ⟨pick 4, lt_of_lt_of_le ((hrule2 _ he46 (pick 4)).1 h4_big) hη23⟩
  -- Every vertex `i` has `1/2 - τ₃ ≤ p i (pick i)`.
  have hall_big : ∀ i : Fin 7, 1 / 2 - τ₃ ≤ p i (pick i) := fun i => by
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  -- Hence `pick` is a proper 3-colouring of the Moser spindle, contradicting `Spindle.forced`!
  obtain ⟨e, he, hcol⟩ := Graham.Spindle.forced pick
  have hlt : p e.2 (pick e.1) < η₃ := (hrule3 e he (pick e.1)).1 (hall_big e.1)
  rw [hcol] at hlt
  linarith [hpick_third e.2]

/-! ### 2. Finitary Plancherel anti-alternation bound on `UnitAddTorus (Fin 2)` -/

/-- The flat unit 2-torus `(ℝ/ℤ)²`. -/
abbrev T2 : Type := UnitAddTorus (Fin 2)

/-- Shift on `T2` by planar vector `v : ℂ` at period `L`. -/
def shiftT2 (L : ℝ) (v : ℂ) (x : T2) : T2 :=
  fun i => x i + (if i = 0 then (v.re / L : ℝ) else (v.im / L : ℝ) : AddCircle (1 : ℝ))

/-- Extract the representative in `(-L/2, L/2]²` of a point on `T2`. -/
def fromT2 (L : ℝ) (x : T2) : ℂ :=
  let e := UnitAddTorus.measurableEquivPiIoc (ι := Fin 2) (b := fun _ => -(1 : ℝ) / 2)
  ((L * (e x).1 0 : ℝ) : ℂ) + ((L * (e x).1 1 : ℝ) : ℂ) * Complex.I

lemma measurable_fromT2 (L : ℝ) : Measurable (fromT2 L) := by
  unfold fromT2
  have he := (UnitAddTorus.measurableEquivPiIoc (ι := Fin 2) (b := fun _ => -(1 : ℝ) / 2)).measurable
  have h0 : Measurable (fun x : T2 => L * ((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2)
      (b := fun _ => -(1 : ℝ) / 2)) x).1 0) :=
    measurable_const.mul ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp he))
  have h1 : Measurable (fun x : T2 => L * ((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2)
      (b := fun _ => -(1 : ℝ) / 2)) x).1 1) :=
    measurable_const.mul ((measurable_pi_apply 1).comp (measurable_subtype_coe.comp he))
  exact (Complex.measurable_ofReal.comp h0).add ((Complex.measurable_ofReal.comp h1).mul measurable_const)

/-- Map `z : ℂ` into `T2` modulo `L`. -/
def toT2 (L : ℝ) (z : ℂ) : T2 :=
  fun i => if i = 0 then ((z.re / L : ℝ) : AddCircle (1 : ℝ))
           else ((z.im / L : ℝ) : AddCircle (1 : ℝ))

lemma fromT2_toT2 {L : ℝ} (hL : 0 < L) {z : ℂ}
    (hre : z.re ∈ Ioc (-L / 2) (L / 2)) (him : z.im ∈ Ioc (-L / 2) (L / 2)) :
    fromT2 L (toT2 L z) = z := by
  unfold fromT2
  let y : {w : Fin 2 → ℝ // ∀ i, w i ∈ Ioc (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 1)} :=
    ⟨fun i => if i = 0 then z.re / L else z.im / L, fun i => by
      fin_cases i
      · change z.re / L ∈ Ioc (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 1)
        rw [mem_Ioc]
        exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hL]; linarith [hre.1],
               by rw [show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, div_le_div_iff₀ hL (by norm_num)]; linarith [hre.2]⟩
      · change z.im / L ∈ Ioc (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 1)
        rw [mem_Ioc]
        exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hL]; linarith [him.1],
               by rw [show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, div_le_div_iff₀ hL (by norm_num)]; linarith [him.2]⟩⟩
  have hcoe : (UnitAddTorus.measurableEquivPiIoc (ι := Fin 2) (b := fun _ => -(1 : ℝ) / 2)).symm y = toT2 L z := by
    ext i
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
    fin_cases i <;> simp [y, toT2]
  dsimp only
  rw [← hcoe, MeasurableEquiv.apply_symm_apply]
  apply Complex.ext
  · simp [y, mul_div_cancel₀ _ hL.ne']
  · simp [y, mul_div_cancel₀ _ hL.ne']

lemma toT2_add (L : ℝ) (z w : ℂ) : toT2 L (z + w) = shiftT2 L w (toT2 L z) := by
  ext i
  fin_cases i <;> simp [toT2, shiftT2, add_div]

/-- Real phase `ξ_k · v` for frequency `k : Fin 2 → ℤ`, period `L`, and vector `v : ℂ`. -/
def phaseT2 (L : ℝ) (k : Fin 2 → ℤ) (v : ℂ) : ℝ :=
  (2 * Real.pi / L) * ((k 0 : ℝ) * v.re + (k 1 : ℝ) * v.im)

lemma norm_mFourier (k : Fin 2 → ℤ) (x : T2) : ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  induction x i using QuotientAddGroup.induction_on with
  | H r =>
    rw [fourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ↑(k i) * ↑r / ↑(1 : ℝ)) =
        Complex.I * ((2 * Real.pi * (k i : ℝ) * r : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]

/-- `mFourier` on a shifted point multiplies by a pure phase `exp(i (ξ · v))`. -/
lemma mFourier_shiftT2 {L : ℝ} (k : Fin 2 → ℤ) (v : ℂ) (x : T2) :
    mFourier k (shiftT2 L v x) =
      Complex.exp (Complex.I * (phaseT2 L k v : ℂ)) * mFourier k x := by
  have hadd : shiftT2 L v x = x + toT2 L v := by
    ext i; fin_cases i <;> simp [shiftT2, toT2]
  rw [hadd]
  have hsplit : ∀ i : Fin 2, fourier (k i) (x i + toT2 L v i) =
      fourier (k i) (toT2 L v i) * fourier (k i) (x i) := fun i => by
    induction x i using QuotientAddGroup.induction_on with
    | H r =>
      induction toT2 L v i using QuotientAddGroup.induction_on with
      | H s =>
        rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
          ← Complex.exp_add]
        congr 1; push_cast; ring
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, hsplit, Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_two]
  simp only [toT2, ↓reduceIte, Fin.reduceEq, fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  unfold phaseT2
  push_cast
  ring

/-- `mFourierCoeff` of a shifted function on `T2`. -/
lemma mFourierCoeff_shiftT2 {L : ℝ} (f : T2 → ℂ) (v : ℂ) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun x => f (shiftT2 L v x)) k =
      Complex.exp (Complex.I * (phaseT2 L k v : ℂ)) * mFourierCoeff f k := by
  unfold mFourierCoeff
  have hneg : phaseT2 L (-k) v = -phaseT2 L k v := by
    unfold phaseT2; simp; ring
  have hsub : ∀ x : T2, mFourier (-k) x • f (shiftT2 L v x) =
      Complex.exp (Complex.I * (phaseT2 L k v : ℂ)) *
        (mFourier (-k) (shiftT2 L v x) • f (shiftT2 L v x)) := by
    intro x
    rw [mFourier_shiftT2 (-k) v x, hneg]
    simp only [smul_eq_mul, Complex.ofReal_neg]
    have hprod : Complex.exp (Complex.I * (phaseT2 L k v : ℂ)) *
        Complex.exp (Complex.I * -(phaseT2 L k v : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    calc mFourier (-k) x * f (shiftT2 L v x)
        = 1 * (mFourier (-k) x * f (shiftT2 L v x)) := (one_mul _).symm
      _ = _ := by rw [← hprod]; ring
  simp_rw [hsub, integral_const_mul]
  congr 1
  have hadd : (fun x : T2 => mFourier (-k) (shiftT2 L v x) • f (shiftT2 L v x)) =
      fun x : T2 => (fun y => mFourier (-k) y • f y) (x + toT2 L v) := by
    ext x
    have : shiftT2 L v x = x + toT2 L v := by ext i; fin_cases i <;> simp [shiftT2, toT2]
    rw [this]
  rw [hadd]
  exact MeasureTheory.integral_add_right_eq_self (fun y : T2 => mFourier (-k) y • f y) (toT2 L v)

/-- Parseval identity on `T2` for `‖g + g(· + v)‖₂²`. -/
lemma integral_sq_add_shiftT2 {L : ℝ} {g : T2 → ℝ} (hg_m : Measurable g)
    (hg_bd : ∀ x, |g x| ≤ 1) (v : ℂ) :
    HasSum (fun k : Fin 2 → ℤ =>
        ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k v : ℂ))‖ ^ 2 *
          ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2)
      (∫ x : T2, (g x + g (shiftT2 L v x)) ^ 2) := by
  let h : T2 → ℂ := fun x => ((g x + g (shiftT2 L v x) : ℝ) : ℂ)
  have hshift_m : Measurable (shiftT2 L v) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const
  have hh_m : Measurable h := Complex.measurable_ofReal.comp (hg_m.add (hg_m.comp hshift_m))
  have hh_mem : MemLp h 2 (volume : Measure T2) :=
    MemLp.of_bound hh_m.aestronglyMeasurable 2 (Eventually.of_forall fun x => by
      dsimp only [h]
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |g x + g (shiftT2 L v x)| ≤ |g x| + |g (shiftT2 L v x)| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (hg_bd x) (hg_bd _)
        _ = 2 := by norm_num)
  have hpars := hasSum_sq_mFourierCoeff (hh_mem.toLp h)
  have hrhs : ∫ x : T2, ‖(hh_mem.toLp h) x‖ ^ 2 = ∫ x : T2, (g x + g (shiftT2 L v x)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hh_mem.coeFn_toLp] with x hx
    rw [hx]
    dsimp only [h]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrhs] at hpars
  refine hpars.congr_fun fun k => ?_
  have hcoeff_eq : mFourierCoeff (hh_mem.toLp h) k = mFourierCoeff h k := by
    unfold mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hh_mem.coeFn_toLp] with x hx
    rw [hx]
  rw [hcoeff_eq]
  have hlin : mFourierCoeff h k =
      mFourierCoeff (fun x => (g x : ℂ)) k + mFourierCoeff (fun x => (g (shiftT2 L v x) : ℂ)) k := by
    unfold mFourierCoeff
    have hint1 : Integrable (fun x : T2 => mFourier (-k) x • (g x : ℂ)) volume := by
      refine ⟨((mFourier (-k)).continuous.measurable.smul (Complex.measurable_ofReal.comp hg_m)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x => ?_)⟩
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_mFourier, one_mul]; exact hg_bd x
    have hint2 : Integrable (fun x : T2 => mFourier (-k) x • (g (shiftT2 L v x) : ℂ)) volume := by
      refine ⟨((mFourier (-k)).continuous.measurable.smul
        (Complex.measurable_ofReal.comp (hg_m.comp hshift_m))).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x => ?_)⟩
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_mFourier, one_mul]; exact hg_bd _
    have hfun : (fun x : T2 => mFourier (-k) x • h x) =
        fun x => mFourier (-k) x • (g x : ℂ) + mFourier (-k) x • (g (shiftT2 L v x) : ℂ) := by
      ext x; simp only [h, Complex.ofReal_add, smul_eq_mul]; ring
    rw [hfun, integral_add hint1 hint2]
  rw [hlin, mFourierCoeff_shiftT2 (fun x => (g x : ℂ)) v k]
  rw [show mFourierCoeff (fun x => (g x : ℂ)) k +
      Complex.exp (Complex.I * (phaseT2 L k v : ℂ)) * mFourierCoeff (fun x => (g x : ℂ)) k =
      ((1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k v : ℂ))) *
        mFourierCoeff (fun x => (g x : ℂ)) k by ring]
  rw [norm_mul, mul_pow]

/-- `‖1 + exp(i α)‖² = 2 + 2 cos α` for real `α`. -/
lemma norm_sq_one_add_exp_I_mul (α : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 = 2 + 2 * Real.cos α := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) + Complex.exp (Complex.I * α)).re = 1 + Real.cos α := by
    rw [Complex.add_re, Complex.one_re, mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re]
  have him : ((1 : ℂ) + Complex.exp (Complex.I * α)).im = Real.sin α := by
    rw [Complex.add_im, Complex.one_im, mul_comm, Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re]
  rw [hre, him]
  have hsc := Real.sin_sq_add_cos_sq α
  nlinarith

/-- Finitary Plancherel anti-alternation lower bound on `T2`:
for any `L > 0`, measurable `g : T2 → ℝ` with `|g| ≤ 1`, and any measurable `E ⊆ (0, 2π)`
with `δ ≤ (volume E).toReal` (`0 < δ`),
`(δ⁵ / 32000000) * ∫ x : T2, (g x)² ≤ ∫ θ in E, ∫ x : T2, (g x + g (shiftT2 L (e^{iθ}) x))²`. -/
theorem plancherel_anti_alternation_T2 {L δ : ℝ} (_hL : 0 < L) (hδ : 0 < δ)
    {g : T2 → ℝ} (hg_m : Measurable g) (hg_bd : ∀ x, |g x| ≤ 1)
    {E : Set ℝ} (hEm : MeasurableSet E) (hEsub : E ⊆ Ioo 0 (2 * Real.pi))
    (hE : δ ≤ (volume E).toReal) :
    (δ ^ 5 / 32000000) * (∫ x : T2, (g x) ^ 2) ≤
      ∫ θ in E, (∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2) := by
  have hg_mem : MemLp (fun x : T2 => (g x : ℂ)) 2 (volume : Measure T2) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hg_m).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hg_bd x)
  have hpars_g := hasSum_sq_mFourierCoeff (hg_mem.toLp (fun x => (g x : ℂ)))
  have hg_sq : HasSum (fun k : Fin 2 → ℤ => ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2)
      (∫ x : T2, (g x) ^ 2) := by
    have hrhs : ∫ x : T2, ‖(hg_mem.toLp (fun x => (g x : ℂ))) x‖ ^ 2 = ∫ x : T2, (g x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hrhs] at hpars_g
    exact hpars_g.congr_fun fun k => by
      congr 2
      unfold mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [hx]
  -- Bound the integral over `E` from below by every finite sum of Fourier modes, then pass to `HasSum`.
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hEsub)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simp [hE_fin.lt_top]⟩
  have hfin_le : ∀ F : Finset (Fin 2 → ℤ),
      (δ ^ 5 / 32000000) * (∑ k ∈ F, ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2) ≤
        ∫ θ in E, (∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2) := by
    intro F
    have hmode : ∀ k : Fin 2 → ℤ,
        δ ^ 5 / 32000000 ≤ ∫ θ in E,
          ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 := by
      intro k
      let ξ : ℂ := ⟨(2 * Real.pi / L) * (k 0 : ℝ), (2 * Real.pi / L) * (k 1 : ℝ)⟩
      let r : ℝ := ‖ξ‖
      let φ : ℝ := Complex.arg ξ
      have hre_ξ : (2 * Real.pi / L) * (k 0 : ℝ) = r * Real.cos φ := (Complex.norm_mul_cos_arg ξ).symm
      have him_ξ : (2 * Real.pi / L) * (k 1 : ℝ) = r * Real.sin φ := (Complex.norm_mul_sin_arg ξ).symm
      have hphase : ∀ θ : ℝ,
          phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) = r * Real.cos (θ - φ) := fun θ => by
        unfold phaseT2
        have hce : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
          rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
        have hse : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
          rw [mul_comm, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re]
        rw [hce, hse, Real.cos_sub]
        calc (2 * Real.pi / L) * ((k 0 : ℝ) * Real.cos θ + (k 1 : ℝ) * Real.sin θ)
            = ((2 * Real.pi / L) * (k 0 : ℝ)) * Real.cos θ +
              ((2 * Real.pi / L) * (k 1 : ℝ)) * Real.sin θ := by ring
          _ = (r * Real.cos φ) * Real.cos θ + (r * Real.sin φ) * Real.sin θ := by
              rw [hre_ξ, him_ξ]
          _ = r * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
      have hfun_eq : (fun θ : ℝ =>
          ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2) =
          fun θ : ℝ => 2 + 2 * Real.cos (r * Real.cos (θ - φ)) := by
        ext θ
        rw [hphase θ, norm_sq_one_add_exp_I_mul]
      rw [hfun_eq]
      exact antiAlternation_multiplier_lower_bound hEm hEsub hδ hE r φ
    have hterm_int : ∀ k : Fin 2 → ℤ, Integrable (fun θ : ℝ =>
        ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
          ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2) (volume.restrict E) := fun k => by
      have hcont : Continuous (fun θ : ℝ =>
          ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
            ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2) := by
        unfold phaseT2; fun_prop
      exact ⟨hcont.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 4 * ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2)
          (Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            gcongr
            rw [norm_sq_one_add_exp_I_mul]
            linarith [Real.cos_le_one (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))))])⟩
    have hsum_int :
        ∑ k ∈ F, (∫ θ in E,
          ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
            ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2) =
        ∫ θ in E, ∑ k ∈ F,
          ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
            ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2 :=
      (integral_finsetSum F fun k _ => hterm_int k).symm
    have hpt_le : ∀ θ : ℝ,
        ∑ k ∈ F, ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
          ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2 ≤
        ∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2 := fun θ =>
      sum_le_hasSum F (fun k _ => by positivity)
        (integral_sq_add_shiftT2 hg_m hg_bd (Complex.exp (Complex.I * (θ : ℂ))))
    have hrhs_int : Integrable (fun θ : ℝ =>
        ∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2)
        (volume.restrict E) := by
      have hmeas_joint : Measurable (fun p : ℝ × T2 =>
          (g p.2 + g (shiftT2 L (Complex.exp (Complex.I * (p.1 : ℂ))) p.2)) ^ 2) := by
        have hmap : Measurable (fun p : ℝ × T2 =>
            shiftT2 L (Complex.exp (Complex.I * (p.1 : ℂ))) p.2) := by
          refine Measurable.of_eval fun i => ?_
          have h1 : Measurable (fun p : ℝ × T2 => p.2 i) := (measurable_pi_apply i).comp measurable_snd
          have h2 : Measurable (fun p : ℝ × T2 =>
              (if i = 0 then ((Complex.exp (Complex.I * (p.1 : ℂ))).re / L : ℝ)
               else ((Complex.exp (Complex.I * (p.1 : ℂ))).im / L : ℝ) : AddCircle (1 : ℝ))) := by
            fin_cases i
            · exact (QuotientAddGroup.continuous_mk.measurable).comp
                ((Complex.measurable_re.comp (Complex.continuous_exp.measurable.comp
                  (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))).div_const L)
            · exact (QuotientAddGroup.continuous_mk.measurable).comp
                ((Complex.measurable_im.comp (Complex.continuous_exp.measurable.comp
                  (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))).div_const L)
          exact h1.add h2
        exact ((hg_m.comp measurable_snd).add (hg_m.comp hmap)).pow_const 2
      have hm : Measurable (fun θ : ℝ =>
          ∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2) :=
        hmeas_joint.stronglyMeasurable.integral_prod_right'.measurable
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 4) (Eventually.of_forall fun θ => ?_)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
      calc ∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2
          ≤ ∫ _ : T2, (4 : ℝ) := by
            refine integral_mono ?_ (integrable_const 4) (fun x => ?_)
            · have hshift_m : Measurable (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ)))) :=
                Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const
              exact ⟨((hg_m.add (hg_m.comp hshift_m)).pow_const 2).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 4) (Eventually.of_forall fun x => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  have h1 : |g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)| ≤ 2 :=
                    (abs_add_le _ _).trans (by linarith [hg_bd x, hg_bd (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)])
                  nlinarith [sq_abs (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)),
                    abs_nonneg (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x))])⟩
            · have h1 : |g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)| ≤ 2 :=
                (abs_add_le _ _).trans (by linarith [hg_bd x, hg_bd (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)])
              nlinarith [sq_abs (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)),
                abs_nonneg (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x))]
        _ = 4 := by simp
    have hI : Integrable (fun θ : ℝ => ∑ k ∈ F,
        ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
          ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2) (volume.restrict E) :=
      integrable_finsetSum F fun k _ => hterm_int k
    calc (δ ^ 5 / 32000000) * (∑ k ∈ F, ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2)
        = ∑ k ∈ F, (δ ^ 5 / 32000000) * ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ F, (∫ θ in E,
            ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2) *
            ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmode k) (sq_nonneg _)
      _ = ∑ k ∈ F, ∫ θ in E,
            ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
            ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2 := by
          congr 1; ext k; rw [integral_mul_const]
      _ = ∫ θ in E, ∑ k ∈ F,
            ‖(1 : ℂ) + Complex.exp (Complex.I * (phaseT2 L k (Complex.exp (Complex.I * (θ : ℂ))) : ℂ))‖ ^ 2 *
            ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2 := hsum_int
      _ ≤ ∫ θ in E, (∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2) :=
          integral_mono hI hrhs_int hpt_le
  -- Pass from finite subsets `F` to the full `HasSum`.
  have hmul_hasSum : HasSum (fun k : Fin 2 → ℤ =>
      (δ ^ 5 / 32000000) * ‖mFourierCoeff (fun x => (g x : ℂ)) k‖ ^ 2)
      ((δ ^ 5 / 32000000) * ∫ x : T2, (g x) ^ 2) :=
    hg_sq.mul_left _
  exact le_of_tendsto hmul_hasSum (Eventually.of_forall fun F => by
    rw [← Finset.mul_sum]; exact hfin_le F)

/-- Integral over `T2` equals `(1 / L²)` times the integral over the centered box `(-L/2, L/2]²` in `ℂ`. -/
lemma integral_T2_eq_box {L : ℝ} (hL : 0 < L) (f : T2 → ℝ) :
    ∫ x : T2, f x =
      (1 / L ^ 2) * ∫ z in {w : ℂ | w.re ∈ Ioc (-L / 2) (L / 2) ∧ w.im ∈ Ioc (-L / 2) (L / 2)},
        f (toT2 L z) := by
  let b : Fin 2 → ℝ := fun _ => -(1 : ℝ) / 2
  rw [UnitAddTorus.integral_preimage (d := Fin 2) f b]
  let e : (Fin 2 → ℝ) ≃ᵐ ℂ := Complex.measurableEquivPi.symm
  have he_mp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_pi.symm
  let B1 : Set ℂ := {w : ℂ | w.re ∈ Ioc (-(1 : ℝ) / 2) (1 / 2) ∧ w.im ∈ Ioc (-(1 : ℝ) / 2) (1 / 2)}
  let BL : Set ℂ := {w : ℂ | w.re ∈ Ioc (-L / 2) (L / 2) ∧ w.im ∈ Ioc (-L / 2) (L / 2)}
  have he_re : ∀ y : Fin 2 → ℝ, (e y).re = y 0 := fun y => by
    have h := congrFun (Complex.measurableEquivPi.apply_symm_apply y) 0
    simp [e, Complex.measurableEquivPi] at h ⊢
  have he_im : ∀ y : Fin 2 → ℝ, (e y).im = y 1 := fun y => by
    have h := congrFun (Complex.measurableEquivPi.apply_symm_apply y) 1
    simp [e, Complex.measurableEquivPi] at h ⊢
  have hpi_eq : e ⁻¹' B1 = {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Ioc (b i) (b i + 1)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B1, b, he_re, he_im,
      show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1⟩
  have hstep1' : ∫ y in {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Ioc (b i) (b i + 1)},
      f (fun i => (y i : AddCircle (1 : ℝ))) =
      ∫ w in B1, f (toT2 1 w) := by
    have hfun : (fun y : Fin 2 → ℝ => f (fun i => (y i : AddCircle (1 : ℝ)))) =
        fun y => f (toT2 1 (e y)) := by
      ext y; congr 1; ext i; fin_cases i <;>
        simp [toT2, he_re, he_im, div_one]
    rw [hfun, ← hpi_eq]
    exact he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun w => f (toT2 1 w)) B1
  rw [hstep1']
  -- Now rescale `w ↦ L • w` on `ℂ`: `∫ w in B1, f (toT2 1 w) = (1 / L²) * ∫ z in BL, f (toT2 L z)`.
  have hscale : ∫ z in BL, f (toT2 L z) =
      (L ^ 2) * ∫ w in B1, f (toT2 1 w) := by
    have himg : (fun w : ℂ => (L : ℝ) • w) '' B1 = BL := by
      ext z
      simp only [Set.mem_image, B1, BL, Set.mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨w, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        refine ⟨(L⁻¹ : ℝ) • z, ?_, by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]⟩
        simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        have hinv : 0 < L⁻¹ := inv_pos.mpr hL
        exact ⟨⟨by rw [show -(1 : ℝ) / 2 = L⁻¹ * (-L / 2) by field_simp]; nlinarith,
                by rw [show (1 : ℝ) / 2 = L⁻¹ * (L / 2) by field_simp]; nlinarith⟩,
               ⟨by rw [show -(1 : ℝ) / 2 = L⁻¹ * (-L / 2) by field_simp]; nlinarith,
                by rw [show (1 : ℝ) / 2 = L⁻¹ * (L / 2) by field_simp]; nlinarith⟩⟩
    rw [← himg]
    have hcv := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := B1) (f := fun w : ℂ => L • w)
      (f' := fun _ => L • ContinuousLinearMap.id ℝ ℂ)
      ((measurableSet_Ioc.preimage Complex.measurable_re).inter
        (measurableSet_Ioc.preimage Complex.measurable_im))
      (fun w _ => (hasFDerivAt_id w).const_smul L |>.hasFDerivWithinAt)
      (fun x _ y _ hxy => smul_right_injective ℂ hL.ne' hxy)
      (fun z => f (toT2 L z))
    rw [hcv]
    have hdet : |(L • ContinuousLinearMap.id ℝ ℂ).det| = L ^ 2 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one, Complex.finrank_real_complex,
        abs_of_nonneg (sq_nonneg L)]
    simp_rw [hdet, smul_eq_mul, integral_const_mul]
    congr 1
    refine setIntegral_congr_fun
      ((measurableSet_Ioc.preimage Complex.measurable_re).inter
        (measurableSet_Ioc.preimage Complex.measurable_im)) fun w _ => ?_
    congr 1; ext i; fin_cases i
    · change ((((L : ℝ) • w).re / L : ℝ) : AddCircle (1 : ℝ)) = ((w.re / 1 : ℝ) : AddCircle (1 : ℝ))
      rw [Complex.real_smul, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hL.ne', div_one]
    · change ((((L : ℝ) • w).im / L : ℝ) : AddCircle (1 : ℝ)) = ((w.im / 1 : ℝ) : AddCircle (1 : ℝ))
      rw [Complex.real_smul, Complex.im_ofReal_mul, mul_div_cancel_left₀ _ hL.ne', div_one]
  rw [hscale]
  field_simp [hL.ne']

/-- Finitary planar ball Plancherel anti-alternation bound:
for any measurable `f : ℂ → [0, 1]`, radius `r₀ ≥ 4`, centre `x₀ : ℂ`, and measurable
`E ⊆ (0, 2π)` of measure `≥ δ > 0`, letting
`e = (1 / (π r₀²)) ∫_{y ∈ ball 0 r₀} (2 f(x₀ + y) - 1)²` and
`d θ = (1 / (π r₀²)) ∫_{y ∈ ball 0 r₀} (f(x₀ + y) + f(x₀ + y + e^{iθ}) - 1)²`,
we have `(δ⁵ / 32000000) * e ≤ ∫ θ in E, (4 * d θ + 16 / r₀)`. -/
theorem plancherel_anti_alternation_ball {r₀ δ : ℝ} (hr₀ : 4 ≤ r₀) (hδ : 0 < δ)
    {f : ℂ → ℝ} (hf_m : Measurable f) (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) (x₀ : ℂ)
    {E : Set ℝ} (hEm : MeasurableSet E) (hEsub : E ⊆ Ioo 0 (2 * Real.pi))
    (hE : δ ≤ (volume E).toReal) :
    (δ ^ 5 / 32000000) *
      ((1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, (2 * f (x₀ + y) - 1) ^ 2) ≤
    ∫ θ in E, (4 * ((1 / (Real.pi * r₀ ^ 2)) *
      ∫ y in Metric.ball (0 : ℂ) r₀,
        (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2) + 16 / r₀) := by
  have hr₀_pos : 0 < r₀ := by linarith
  let L : ℝ := 10 * r₀
  have hL : 0 < L := by dsimp only [L]; linarith
  let BL : Set ℂ := {w : ℂ | w.re ∈ Ioc (-L / 2) (L / 2) ∧ w.im ∈ Ioc (-L / 2) (L / 2)}
  have hBL_meas : MeasurableSet BL :=
    (measurableSet_Ioc.preimage Complex.measurable_re).inter
      (measurableSet_Ioc.preimage Complex.measurable_im)
  let g : T2 → ℝ := fun x =>
    if fromT2 L x ∈ Metric.ball (0 : ℂ) r₀ then 2 * f (x₀ + fromT2 L x) - 1 else 0
  have hg_m : Measurable g := by
    refine Measurable.ite (Metric.isOpen_ball.measurableSet.preimage (measurable_fromT2 L)) ?_ measurable_const
    exact (measurable_const.mul (hf_m.comp (measurable_const.add (measurable_fromT2 L)))).sub measurable_const
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp only [g]; split_ifs
    · exact abs_le.mpr ⟨by linarith [(hf01 (x₀ + fromT2 L x)).1], by linarith [(hf01 (x₀ + fromT2 L x)).2]⟩
    · simp
  have hball_sub_BL : Metric.ball (0 : ℂ) (r₀ + 1) ⊆ BL := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hre' := abs_le.mp (le_trans hre hz.le)
    have him' := abs_le.mp (le_trans him hz.le)
    exact ⟨⟨by dsimp only [L]; linarith, by dsimp only [L]; linarith⟩,
           ⟨by dsimp only [L]; linarith, by dsimp only [L]; linarith⟩⟩
  have hball0_sub_BL : Metric.ball (0 : ℂ) r₀ ⊆ BL :=
    (Metric.ball_subset_ball (by linarith : r₀ ≤ r₀ + 1)).trans hball_sub_BL
  -- Identify `∫ x : T2, (g x)² = (1 / L²) * ∫ y in ball 0 r₀, (2 f(x₀ + y) - 1)²`.
  have hg_norm_sq : ∫ x : T2, (g x) ^ 2 =
      (1 / L ^ 2) * ∫ y in Metric.ball (0 : ℂ) r₀, (2 * f (x₀ + y) - 1) ^ 2 := by
    rw [integral_T2_eq_box hL (fun x => (g x) ^ 2)]
    congr 1
    have hcongr : ∫ z in BL, (g (toT2 L z)) ^ 2 =
        ∫ z in BL, (Metric.ball (0 : ℂ) r₀).indicator (fun y => (2 * f (x₀ + y) - 1) ^ 2) z := by
      refine setIntegral_congr_fun hBL_meas fun z hz => ?_
      dsimp only [g]
      rw [fromT2_toT2 hL hz.1 hz.2]
      by_cases hzb : z ∈ Metric.ball (0 : ℂ) r₀
      · simp [hzb]
      · simp [hzb]
    rw [hcongr, setIntegral_indicator Metric.isOpen_ball.measurableSet,
      Set.inter_eq_right.mpr hball0_sub_BL]
  -- Bound `∫ x : T2, (g x + g (shiftT2 L e^{iθ} x))²` for each `θ : ℝ`.
  have hshift_bd : ∀ θ : ℝ,
      ∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2 ≤
      (Real.pi * r₀ ^ 2 / L ^ 2) *
        (4 * ((1 / (Real.pi * r₀ ^ 2)) *
          ∫ y in Metric.ball (0 : ℂ) r₀,
            (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2) + 16 / r₀) := by
    intro θ
    let t : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have ht_norm : ‖t‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
    rw [integral_T2_eq_box hL (fun x => (g x + g (shiftT2 L t x)) ^ 2)]
    have hB1 : Metric.ball (-t) r₀ ⊆ BL := fun z hz => by
      apply hball_sub_BL
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
      calc ‖z‖ = ‖(z + t) - t‖ := by ring_nf
        _ ≤ ‖z + t‖ + ‖t‖ := norm_sub_le _ _
        _ < r₀ + 1 := by linarith [ht_norm]
    let S_both : Set ℂ := Metric.ball (0 : ℂ) r₀ ∩ Metric.ball (-t) r₀
    let S_symm : Set ℂ := (Metric.ball (0 : ℂ) r₀ \ Metric.ball (-t) r₀) ∪
      (Metric.ball (-t) r₀ \ Metric.ball (0 : ℂ) r₀)
    have hpt : ∀ z ∈ BL, (g (toT2 L z) + g (shiftT2 L t (toT2 L z))) ^ 2 ≤
        S_both.indicator (fun y => 4 * (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2) z +
        S_symm.indicator (fun _ => (4 : ℝ)) z := by
      intro z hz
      rw [← toT2_add L z t]
      have hgz : g (toT2 L z) = if z ∈ Metric.ball (0 : ℂ) r₀ then 2 * f (x₀ + z) - 1 else 0 := by
        dsimp only [g]; rw [fromT2_toT2 hL hz.1 hz.2]
      by_cases h1 : z ∈ Metric.ball (0 : ℂ) r₀
      · by_cases h2 : z ∈ Metric.ball (-t) r₀
        · have hmem : z + t ∈ Metric.ball (0 : ℂ) r₀ := by
            rw [Metric.mem_ball, dist_zero_right]
            rwa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at h2
          have hzt_BL : z + t ∈ BL := hball0_sub_BL hmem
          have hgzt : g (toT2 L (z + t)) = 2 * f (x₀ + (z + t)) - 1 := by
            dsimp only [g]
            rw [fromT2_toT2 hL hzt_BL.1 hzt_BL.2]
            simp [hmem]
          have hmem_both : z ∈ S_both := ⟨h1, h2⟩
          have hnot_symm : z ∉ S_symm := by simp [S_symm, h1, h2]
          rw [hgz, ite_eq_left_iff.mpr (fun h => absurd h1 h), hgzt, Set.indicator_of_mem hmem_both,
            Set.indicator_of_notMem hnot_symm, add_zero]
          rw [show x₀ + (z + t) = x₀ + z + t by ring]
          linarith [show (2 * f (x₀ + z) - 1 + (2 * f (x₀ + z + t) - 1)) ^ 2 =
            4 * (f (x₀ + z) + f (x₀ + z + t) - 1) ^ 2 by ring]
        · have hmem_symm : z ∈ S_symm := Or.inl ⟨h1, h2⟩
          have hnot_both : z ∉ S_both := fun h => h2 h.2
          rw [Set.indicator_of_notMem hnot_both, Set.indicator_of_mem hmem_symm, zero_add]
          have hbd2 : |g (toT2 L z) + g (toT2 L (z + t))| ≤ 2 :=
            (abs_add_le _ _).trans (by linarith [hg_bd (toT2 L z), hg_bd (toT2 L (z + t))])
          nlinarith [sq_abs (g (toT2 L z) + g (toT2 L (z + t))),
            abs_nonneg (g (toT2 L z) + g (toT2 L (z + t)))]
      · by_cases h2 : z ∈ Metric.ball (-t) r₀
        · have hmem_symm : z ∈ S_symm := Or.inr ⟨h2, h1⟩
          have hnot_both : z ∉ S_both := fun h => h1 h.1
          rw [Set.indicator_of_notMem hnot_both, Set.indicator_of_mem hmem_symm, zero_add]
          have hbd2 : |g (toT2 L z) + g (toT2 L (z + t))| ≤ 2 :=
            (abs_add_le _ _).trans (by linarith [hg_bd (toT2 L z), hg_bd (toT2 L (z + t))])
          nlinarith [sq_abs (g (toT2 L z) + g (toT2 L (z + t))),
            abs_nonneg (g (toT2 L z) + g (toT2 L (z + t)))]
        · -- Neither `z ∈ ball 0 r₀` nor `z + t ∈ ball 0 r₀` (and check wrapping!):
          -- Wait: could `toT2 L (z + t)` wrap into `ball 0 r₀`?
          -- If `fromT2 L (toT2 L (z + t)) ∈ ball 0 r₀`, then `(z + t).re = y.re + k*L` with `|y.re| < r₀`,
          -- while `|(z + t).re| ≤ L/2 + 1`. Since `L/2 + 1 < L - r₀` (as `5 r₀ + 1 < 9 r₀`), `k` MUST be `0`!
          have hgz_zero : g (toT2 L z) = 0 := by rw [hgz]; simp [h1]
          have hgzt_zero : g (toT2 L (z + t)) = 0 := by
            dsimp only [g]
            suffices hnotwrap : fromT2 L (toT2 L (z + t)) ∉ Metric.ball (0 : ℂ) r₀ by
              simp [hnotwrap]
            intro hwrap
            rw [Metric.mem_ball, dist_zero_right] at hwrap
            -- Prove `z + t ∈ ball 0 r₀` from `fromT2 L (toT2 L (z + t)) ∈ ball 0 r₀`!
            have hdiff_int : ∀ i : Fin 2, ∃ m : ℤ,
                (if i = 0 then (z + t).re else (z + t).im) -
                (if i = 0 then (fromT2 L (toT2 L (z + t))).re else (fromT2 L (toT2 L (z + t))).im) =
                (m : ℝ) * L := by
              intro i
              have hq : ((if i = 0 then (z + t).re / L else (z + t).im / L : ℝ) : AddCircle (1 : ℝ)) =
                  (((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2) (b := fun _ => -(1 : ℝ) / 2))
                    (toT2 L (z + t))).1 i : AddCircle (1 : ℝ)) := by
                have hsym := (UnitAddTorus.measurableEquivPiIoc (ι := Fin 2)
                  (b := fun _ => -(1 : ℝ) / 2)).symm_apply_apply (toT2 L (z + t))
                have hi := congrFun hsym i
                rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at hi
                fin_cases i <;> simp [toT2] at hi ⊢
              rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
              obtain ⟨m, hm⟩ := hq
              refine ⟨-m, ?_⟩
              have hval : (if i = 0 then (fromT2 L (toT2 L (z + t))).re else (fromT2 L (toT2 L (z + t))).im) =
                  L * ((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2) (b := fun _ => -(1 : ℝ) / 2))
                    (toT2 L (z + t))).1 i := by
                fin_cases i <;> simp [fromT2]
              rw [hval]
              simp only [zsmul_eq_mul, mul_one] at hm
              fin_cases i
              · change (z + t).re - L * ((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2)
                  (b := fun _ => -(1 : ℝ) / 2)) (toT2 L (z + t))).1 0 = ↑(-m) * L
                change (m : ℝ) = -((z + t).re / L) + ((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2)
                  (b := fun _ => -(1 : ℝ) / 2)) (toT2 L (z + t))).1 0 at hm
                push_cast; field_simp [hL.ne'] at hm ⊢; linarith
              · change (z + t).im - L * ((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2)
                  (b := fun _ => -(1 : ℝ) / 2)) (toT2 L (z + t))).1 1 = ↑(-m) * L
                change (m : ℝ) = -((z + t).im / L) + ((UnitAddTorus.measurableEquivPiIoc (ι := Fin 2)
                  (b := fun _ => -(1 : ℝ) / 2)) (toT2 L (z + t))).1 1 at hm
                push_cast; field_simp [hL.ne'] at hm ⊢; linarith
            obtain ⟨m0, hm0⟩ := hdiff_int 0
            obtain ⟨m1, hm1⟩ := hdiff_int 1
            simp only [↓reduceIte, Fin.reduceEq] at hm0 hm1
            have ht_re : |t.re| ≤ 1 := (Complex.abs_re_le_norm t).trans ht_norm.le
            have ht_im : |t.im| ≤ 1 := (Complex.abs_im_le_norm t).trans ht_norm.le
            have hw_re : |(fromT2 L (toT2 L (z + t))).re| < r₀ :=
              lt_of_le_of_lt (Complex.abs_re_le_norm _) hwrap
            have hw_im : |(fromT2 L (toT2 L (z + t))).im| < r₀ :=
              lt_of_le_of_lt (Complex.abs_im_le_norm _) hwrap
            have hm0_zero : m0 = 0 := by
              have h1' : |(m0 : ℝ) * L| < L := by
                rw [← hm0, Complex.add_re]
                have hre_z : |z.re| ≤ L / 2 := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
                have htri : |z.re + t.re - (fromT2 L (toT2 L (z + t))).re| ≤
                    |z.re| + |t.re| + |(fromT2 L (toT2 L (z + t))).re| := by
                  calc _ ≤ |z.re + t.re| + |(fromT2 L (toT2 L (z + t))).re| := abs_sub _ _
                    _ ≤ |z.re| + |t.re| + |(fromT2 L (toT2 L (z + t))).re| := by gcongr; exact abs_add_le _ _
                dsimp only [L] at hre_z ⊢; linarith
              rw [abs_mul, abs_of_pos hL] at h1'
              have hlt1 : |(m0 : ℝ)| < 1 := by nlinarith
              have hlt1' : |m0| < 1 := by exact_mod_cast hlt1
              have ⟨ha, hb⟩ := abs_lt.mp hlt1'
              omega
            have hm1_zero : m1 = 0 := by
              have h1' : |(m1 : ℝ) * L| < L := by
                rw [← hm1, Complex.add_im]
                have him_z : |z.im| ≤ L / 2 := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
                have htri : |z.im + t.im - (fromT2 L (toT2 L (z + t))).im| ≤
                    |z.im| + |t.im| + |(fromT2 L (toT2 L (z + t))).im| := by
                  calc _ ≤ |z.im + t.im| + |(fromT2 L (toT2 L (z + t))).im| := abs_sub _ _
                    _ ≤ |z.im| + |t.im| + |(fromT2 L (toT2 L (z + t))).im| := by gcongr; exact abs_add_le _ _
                dsimp only [L] at him_z ⊢; linarith
              rw [abs_mul, abs_of_pos hL] at h1'
              have hlt1 : |(m1 : ℝ)| < 1 := by nlinarith
              have hlt1' : |m1| < 1 := by exact_mod_cast hlt1
              have ⟨ha, hb⟩ := abs_lt.mp hlt1'
              omega
            have heq_zt : z + t = fromT2 L (toT2 L (z + t)) := by
              apply Complex.ext
              · rw [hm0_zero] at hm0; simp only [Int.cast_zero, zero_mul] at hm0; linarith
              · rw [hm1_zero] at hm1; simp only [Int.cast_zero, zero_mul] at hm1; linarith
            apply h2
            rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, heq_zt]
            exact hwrap
          rw [hgz_zero, hgzt_zero, add_zero, zero_pow (by norm_num)]
          exact add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
            (Set.indicator_nonneg (fun _ _ => by norm_num) _)
    -- Integrate `hpt` over `BL`.
    have hBL_fin : volume BL ≠ ⊤ := by
      have hsub : BL ⊆ Metric.ball (0 : ℂ) (L) := fun z hz => by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
        have hre : z.re ^ 2 ≤ (L / 2) ^ 2 := by nlinarith [hz.1.1, hz.1.2]
        have him : z.im ^ 2 ≤ (L / 2) ^ 2 := by nlinarith [hz.2.1, hz.2.2]
        have hsq : z.re * z.re + z.im * z.im < L ^ 2 := by nlinarith
        calc Real.sqrt (z.re * z.re + z.im * z.im) < Real.sqrt (L ^ 2) :=
              Real.sqrt_lt_sqrt (by nlinarith) hsq
          _ = L := Real.sqrt_sq hL.le
      exact ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono hsub)
    have : IsFiniteMeasure (volume.restrict BL) := ⟨by simp [hBL_fin.lt_top]⟩
    have hSboth_m : MeasurableSet S_both := Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hSsymm_m : MeasurableSet S_symm :=
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet).union
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
    have hLHS_int : Integrable (fun z => (g (toT2 L z) + g (shiftT2 L t (toT2 L z))) ^ 2)
        (volume.restrict BL) := by
      have hto_m : Measurable (toT2 L) := Measurable.of_eval fun i => by
        fin_cases i
        · exact QuotientAddGroup.continuous_mk.measurable.comp (Complex.measurable_re.div_const L)
        · exact QuotientAddGroup.continuous_mk.measurable.comp (Complex.measurable_im.div_const L)
      have hsh_m : Measurable (shiftT2 L t) :=
        Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const
      refine ⟨(((hg_m.comp hto_m).add (hg_m.comp (hsh_m.comp hto_m))).pow_const 2).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 4) (Eventually.of_forall fun z => ?_)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |g (toT2 L z) + g (shiftT2 L t (toT2 L z))| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [hg_bd (toT2 L z), hg_bd (shiftT2 L t (toT2 L z))])
      nlinarith [sq_abs (g (toT2 L z) + g (shiftT2 L t (toT2 L z))),
        abs_nonneg (g (toT2 L z) + g (shiftT2 L t (toT2 L z)))]
    have hRHS1_int : Integrable
        (S_both.indicator fun y => 4 * (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2)
        (volume.restrict BL) := by
      have hm : Measurable (S_both.indicator fun y => 4 * (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2) :=
        (measurable_const.mul ((((hf_m.comp (measurable_const.add measurable_id)).add
          (hf_m.comp ((measurable_const.add measurable_id).add measurable_const))).sub
          measurable_const).pow_const 2)).indicator hSboth_m
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 4) (Eventually.of_forall fun z => ?_)⟩
      by_cases hz : z ∈ S_both
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : |f (x₀ + z) + f (x₀ + z + t) - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hf01 (x₀ + z)).1, (hf01 (x₀ + z + t)).1],
                      by linarith [(hf01 (x₀ + z)).2, (hf01 (x₀ + z + t)).2]⟩
        nlinarith [sq_abs (f (x₀ + z) + f (x₀ + z + t) - 1), abs_nonneg (f (x₀ + z) + f (x₀ + z + t) - 1)]
      · rw [Set.indicator_of_notMem hz]; simp
    have hRHS2_int : Integrable (S_symm.indicator fun _ => (4 : ℝ)) (volume.restrict BL) :=
      (integrable_const 4).indicator hSsymm_m
    have hint_le : ∫ z in BL, (g (toT2 L z) + g (shiftT2 L t (toT2 L z))) ^ 2 ≤
        (∫ z in BL, S_both.indicator (fun y => 4 * (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2) z) +
        (∫ z in BL, S_symm.indicator (fun _ => (4 : ℝ)) z) := by
      rw [← integral_add hRHS1_int hRHS2_int]
      exact setIntegral_mono_on hLHS_int (hRHS1_int.add hRHS2_int) hBL_meas hpt
    -- Evaluate both RHS integrals!
    have h1_le : ∫ z in BL, S_both.indicator (fun y => 4 * (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2) z ≤
        4 * ∫ y in Metric.ball (0 : ℂ) r₀, (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2 := by
      rw [setIntegral_indicator hSboth_m, Set.inter_eq_right.mpr (Set.inter_subset_left.trans hball0_sub_BL),
        integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => (sq_nonneg _ : 0 ≤ (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2))
        (Eventually.of_forall Set.inter_subset_left)
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      refine ⟨((((hf_m.comp (measurable_const.add measurable_id)).add
        (hf_m.comp ((measurable_const.add measurable_id).add measurable_const))).sub
        measurable_const).pow_const 2).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun z => ?_)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |f (x₀ + z) + f (x₀ + z + t) - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hf01 (x₀ + z)).1, (hf01 (x₀ + z + t)).1],
                    by linarith [(hf01 (x₀ + z)).2, (hf01 (x₀ + z + t)).2]⟩
      nlinarith [sq_abs (f (x₀ + z) + f (x₀ + z + t) - 1), abs_nonneg (f (x₀ + z) + f (x₀ + z + t) - 1)]
    -- Measure of `S_symm ≤ 4 * π * r₀`!
    have hsymm_vol : volume.real S_symm ≤ 4 * Real.pi * r₀ := by
      have hsub1 : Metric.ball (0 : ℂ) r₀ \ Metric.ball (-t) r₀ ⊆
          Metric.ball (0 : ℂ) r₀ \ Metric.ball (0 : ℂ) (r₀ - 1) := fun z ⟨hz1, hz2⟩ => by
        refine ⟨hz1, fun hsmall => hz2 ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
        rw [Metric.mem_ball, dist_zero_right] at hsmall
        calc ‖z + t‖ ≤ ‖z‖ + ‖t‖ := norm_add_le _ _
          _ < (r₀ - 1) + 1 := by linarith [ht_norm]
          _ = r₀ := by ring
      have hsub2 : Metric.ball (-t) r₀ \ Metric.ball (0 : ℂ) r₀ ⊆
          Metric.ball (-t) r₀ \ Metric.ball (-t) (r₀ - 1) := fun z ⟨hz1, hz2⟩ => by
        refine ⟨hz1, fun hsmall => hz2 ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hsmall
        calc ‖z‖ = ‖(z + t) - t‖ := by ring_nf
          _ ≤ ‖z + t‖ + ‖t‖ := norm_sub_le _ _
          _ < (r₀ - 1) + 1 := by linarith [ht_norm]
          _ = r₀ := by ring
      have hann_vol : ∀ a : ℂ,
          volume.real (Metric.ball a r₀ \ Metric.ball a (r₀ - 1)) ≤ 2 * Real.pi * r₀ := fun a => by
        rw [Measure.real, measure_sdiff (Metric.ball_subset_ball (by linarith))
          Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
          ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball (by linarith)))
            measure_ball_lt_top.ne,
          volume_ball_complex_toReal a hr₀_pos,
          volume_ball_complex_toReal a (by linarith : 0 < r₀ - 1)]
        nlinarith [Real.pi_pos]
      have hsub_u : S_symm ⊆ (Metric.ball (0 : ℂ) r₀ \ Metric.ball (0 : ℂ) (r₀ - 1)) ∪
          (Metric.ball (-t) r₀ \ Metric.ball (-t) (r₀ - 1)) :=
        Set.union_subset_union hsub1 hsub2
      calc volume.real S_symm
          ≤ volume.real ((Metric.ball (0 : ℂ) r₀ \ Metric.ball (0 : ℂ) (r₀ - 1)) ∪
              (Metric.ball (-t) r₀ \ Metric.ball (-t) (r₀ - 1))) :=
            measureReal_mono hsub_u (measure_union_lt_top
              (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)
              (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top)).ne
        _ ≤ volume.real (Metric.ball (0 : ℂ) r₀ \ Metric.ball (0 : ℂ) (r₀ - 1)) +
              volume.real (Metric.ball (-t) r₀ \ Metric.ball (-t) (r₀ - 1)) :=
            measureReal_union_le _ _
        _ ≤ 2 * Real.pi * r₀ + 2 * Real.pi * r₀ := add_le_add (hann_vol 0) (hann_vol (-t))
        _ = 4 * Real.pi * r₀ := by ring
    have h2_le : ∫ z in BL, S_symm.indicator (fun _ => (4 : ℝ)) z ≤ 16 * Real.pi * r₀ := by
      rw [setIntegral_indicator hSsymm_m,
        Set.inter_eq_right.mpr (Set.union_subset (Set.sdiff_subset.trans hball0_sub_BL)
          (Set.sdiff_subset.trans hB1)),
        setIntegral_const, smul_eq_mul]
      linarith
    have hcomb : (1 / L ^ 2) * ∫ z in BL, (g (toT2 L z) + g (shiftT2 L t (toT2 L z))) ^ 2 ≤
        (1 / L ^ 2) * (4 * (∫ y in Metric.ball (0 : ℂ) r₀, (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2) +
          16 * Real.pi * r₀) :=
      mul_le_mul_of_nonneg_left (le_trans hint_le (add_le_add h1_le h2_le)) (by positivity)
    calc (1 / L ^ 2) * ∫ z in BL, (g (toT2 L z) + g (shiftT2 L t (toT2 L z))) ^ 2
        ≤ (1 / L ^ 2) * (4 * (∫ y in Metric.ball (0 : ℂ) r₀, (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2) +
            16 * Real.pi * r₀) := hcomb
      _ = (Real.pi * r₀ ^ 2 / L ^ 2) *
            (4 * ((1 / (Real.pi * r₀ ^ 2)) *
              ∫ y in Metric.ball (0 : ℂ) r₀, (f (x₀ + y) + f (x₀ + y + t) - 1) ^ 2) + 16 / r₀) := by
          field_simp [Real.pi_ne_zero, hr₀_pos.ne', hL.ne']
  -- Combine `plancherel_anti_alternation_T2` with `hg_norm_sq` and `hshift_bd`!
  have hT2 := plancherel_anti_alternation_T2 hL hδ hg_m hg_bd hEm hEsub hE
  rw [hg_norm_sq] at hT2
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hEsub)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simp [hE_fin.lt_top]⟩
  have hLHS_intE : Integrable (fun θ : ℝ =>
      ∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2)
      (volume.restrict E) := by
    have hmeas_joint : Measurable (fun p : ℝ × T2 =>
        (g p.2 + g (shiftT2 L (Complex.exp (Complex.I * (p.1 : ℂ))) p.2)) ^ 2) := by
      have hmap : Measurable (fun p : ℝ × T2 =>
          shiftT2 L (Complex.exp (Complex.I * (p.1 : ℂ))) p.2) := by
        refine Measurable.of_eval fun i => ?_
        have h1 : Measurable (fun p : ℝ × T2 => p.2 i) := (measurable_pi_apply i).comp measurable_snd
        have h2 : Measurable (fun p : ℝ × T2 =>
            (if i = 0 then ((Complex.exp (Complex.I * (p.1 : ℂ))).re / L : ℝ)
             else ((Complex.exp (Complex.I * (p.1 : ℂ))).im / L : ℝ) : AddCircle (1 : ℝ))) := by
          fin_cases i
          · exact QuotientAddGroup.continuous_mk.measurable.comp
              ((Complex.measurable_re.comp (Complex.continuous_exp.measurable.comp
                (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))).div_const L)
          · exact QuotientAddGroup.continuous_mk.measurable.comp
              ((Complex.measurable_im.comp (Complex.continuous_exp.measurable.comp
                (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst)))).div_const L)
        exact h1.add h2
      exact ((hg_m.comp measurable_snd).add (hg_m.comp hmap)).pow_const 2
    refine ⟨hmeas_joint.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 4) (Eventually.of_forall fun θ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    calc ∫ x : T2, (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)) ^ 2
        ≤ ∫ _ : T2, (4 : ℝ) := by
          refine integral_mono ?_ (integrable_const 4) (fun x => ?_)
          · have hsh : Measurable (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ)))) :=
              Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const
            exact ⟨((hg_m.add (hg_m.comp hsh)).pow_const 2).aestronglyMeasurable,
              HasFiniteIntegral.of_bounded (C := 4) (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have h1 : |g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)| ≤ 2 :=
                  (abs_add_le _ _).trans (by linarith [hg_bd x, hg_bd (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)])
                nlinarith [sq_abs (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)),
                  abs_nonneg (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x))])⟩
          · have h1 : |g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)| ≤ 2 :=
              (abs_add_le _ _).trans (by linarith [hg_bd x, hg_bd (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)])
            nlinarith [sq_abs (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x)),
              abs_nonneg (g x + g (shiftT2 L (Complex.exp (Complex.I * (θ : ℂ))) x))]
      _ = 4 := by simp
  have hRHS_intE : Integrable (fun θ : ℝ =>
      (Real.pi * r₀ ^ 2 / L ^ 2) *
        (4 * ((1 / (Real.pi * r₀ ^ 2)) *
          ∫ y in Metric.ball (0 : ℂ) r₀,
            (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2) + 16 / r₀))
      (volume.restrict E) := by
    have hjoint : Measurable (fun p : ℝ × ℂ =>
        (f (x₀ + p.2) + f (x₀ + p.2 + Complex.exp (Complex.I * (p.1 : ℂ))) - 1) ^ 2) := by
      have h1 : Measurable (fun p : ℝ × ℂ => f (x₀ + p.2)) :=
        hf_m.comp (measurable_const.add measurable_snd)
      have h2 : Measurable (fun p : ℝ × ℂ => f (x₀ + p.2 + Complex.exp (Complex.I * (p.1 : ℂ)))) :=
        hf_m.comp ((measurable_const.add measurable_snd).add
          (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))))
      exact ((h1.add h2).sub measurable_const).pow_const 2
    have hm : Measurable (fun θ : ℝ => ∫ y in Metric.ball (0 : ℂ) r₀,
        (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2) :=
      (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Metric.ball (0 : ℂ) r₀))).measurable
    refine (((hm.const_mul _).const_mul 4).add measurable_const).const_mul _ |>.aestronglyMeasurable
      |> fun ham => ⟨ham, HasFiniteIntegral.of_bounded
          (C := (Real.pi * r₀ ^ 2 / L ^ 2) * (4 + 16 / r₀)) (Eventually.of_forall fun θ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    have hle1 : (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀,
        (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2 ≤ 1 := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      calc (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀,
            (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2
          ≤ (1 / (Real.pi * r₀ ^ 2)) * ∫ _ in Metric.ball (0 : ℂ) r₀, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine integral_mono ?_ (integrable_const (1 : ℝ)) (fun y => ?_)
            · exact ⟨((((hf_m.comp (measurable_const.add measurable_id)).add
                (hf_m.comp ((measurable_const.add measurable_id).add measurable_const))).sub
                measurable_const).pow_const 2).aestronglyMeasurable,
                HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun y => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  have h1 : |f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1| ≤ 1 :=
                    abs_le.mpr ⟨by linarith [(hf01 (x₀ + y)).1, (hf01 (x₀ + y + Complex.exp (Complex.I * (θ : ℂ)))).1],
                                by linarith [(hf01 (x₀ + y)).2, (hf01 (x₀ + y + Complex.exp (Complex.I * (θ : ℂ)))).2]⟩
                  nlinarith [sq_abs (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1),
                    abs_nonneg (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1)])⟩
            · have h1 : |f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1| ≤ 1 :=
                abs_le.mpr ⟨by linarith [(hf01 (x₀ + y)).1, (hf01 (x₀ + y + Complex.exp (Complex.I * (θ : ℂ)))).1],
                            by linarith [(hf01 (x₀ + y)).2, (hf01 (x₀ + y + Complex.exp (Complex.I * (θ : ℂ)))).2]⟩
              nlinarith [sq_abs (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1),
                abs_nonneg (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1)]
        _ = 1 := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
              volume_ball_complex_toReal 0 hr₀_pos]
            field_simp [Real.pi_ne_zero, hr₀_pos.ne']
    linarith
  have hcomb := le_trans hT2 (integral_mono hLHS_intE hRHS_intE hshift_bd)
  rw [integral_const_mul] at hcomb
  have hfac_pos : 0 < Real.pi * r₀ ^ 2 / L ^ 2 := by positivity
  have hlhs_eq : (δ ^ 5 / 32000000) * ((1 / L ^ 2) * ∫ y in Metric.ball (0 : ℂ) r₀, (2 * f (x₀ + y) - 1) ^ 2) =
      (Real.pi * r₀ ^ 2 / L ^ 2) *
        ((δ ^ 5 / 32000000) * ((1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, (2 * f (x₀ + y) - 1) ^ 2)) := by
    field_simp [Real.pi_ne_zero, hr₀_pos.ne', hL.ne']
  rw [hlhs_eq] at hcomb
  exact le_of_mul_le_mul_left hcomb hfac_pos

/-- Direction-measure corollary of `plancherel_anti_alternation_ball`:
if `e(x₀) ≥ 1/2` and `r₀ ≥ 10 ^ 12 / δ ^ 5`, then the set of directions `θ ∈ (0, 2π)` where
`d(x₀, θ) < δ ^ 5 / 10 ^ 10` has Lebesgue measure strictly less than `δ`. -/
theorem anti_alternation_dir_measure_lt {r₀ δ : ℝ} (hr₀ : 4 ≤ r₀) (hδ : 0 < δ)
    (hr₀_big : 10 ^ 12 / δ ^ 5 ≤ r₀)
    {f : ℂ → ℝ} (hf_m : Measurable f) (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) (x₀ : ℂ)
    (he : 1 / 2 ≤ (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, (2 * f (x₀ + y) - 1) ^ 2) :
    (volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) |
      (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀,
        (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2 <
        δ ^ 5 / 10 ^ 10}).toReal < δ := by
  let d : ℝ → ℝ := fun θ => (1 / (Real.pi * r₀ ^ 2)) *
    ∫ y in Metric.ball (0 : ℂ) r₀,
      (f (x₀ + y) + f (x₀ + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2
  let E : Set ℝ := {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | d θ < δ ^ 5 / 10 ^ 10}
  have hr₀_pos : 0 < r₀ := by linarith
  have hd_m : Measurable d := by
    have hjoint : Measurable (fun p : ℝ × ℂ =>
        (f (x₀ + p.2) + f (x₀ + p.2 + Complex.exp (Complex.I * (p.1 : ℂ))) - 1) ^ 2) := by
      have h1 : Measurable (fun p : ℝ × ℂ => f (x₀ + p.2)) :=
        hf_m.comp (measurable_const.add measurable_snd)
      have h2 : Measurable (fun p : ℝ × ℂ => f (x₀ + p.2 + Complex.exp (Complex.I * (p.1 : ℂ)))) :=
        hf_m.comp ((measurable_const.add measurable_snd).add
          (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))))
      exact ((h1.add h2).sub measurable_const).pow_const 2
    exact (hjoint.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball (0 : ℂ) r₀))).measurable.const_mul _
  have hEm : MeasurableSet E := measurableSet_Ioo.inter (measurableSet_lt hd_m measurable_const)
  have hEsub : E ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun _ h => h.1
  by_contra hge
  push Not at hge
  have hpl := plancherel_anti_alternation_ball hr₀ hδ hf_m hf01 x₀ hEm hEsub hge
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hEsub)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simp [hE_fin.lt_top]⟩
  have hE_vol_le : (volume E).toReal ≤ 2 * Real.pi := by
    have hle := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hEsub)
    rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle
  have hr₀_err : 16 / r₀ ≤ 4 * (δ ^ 5 / 10 ^ 10) := by
    rw [div_le_iff₀ hr₀_pos]
    have h1 : 10 ^ 12 ≤ r₀ * δ ^ 5 := (div_le_iff₀ (by positivity)).mp hr₀_big
    nlinarith
  have hd_int : Integrable (fun θ => 4 * d θ + 16 / r₀) (volume.restrict E) := by
    refine ⟨((hd_m.const_mul 4).add measurable_const).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 4 * (δ ^ 5 / 10 ^ 10) + 16 / r₀) ?_⟩
    filter_upwards [ae_restrict_mem hEm] with θ hθ
    have hd_nn : 0 ≤ d θ := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [hθ.2]
  have hupper : ∫ θ in E, (4 * d θ + 16 / r₀) ≤ (8 * (δ ^ 5 / 10 ^ 10)) * (2 * Real.pi) := by
    calc ∫ θ in E, (4 * d θ + 16 / r₀)
        ≤ ∫ _ in E, (8 * (δ ^ 5 / 10 ^ 10)) := by
          refine setIntegral_mono_on hd_int (integrable_const _) hEm fun θ hθ => ?_
          linarith [hθ.2, hr₀_err]
      _ = (volume E).toReal * (8 * (δ ^ 5 / 10 ^ 10)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (2 * Real.pi) * (8 * (δ ^ 5 / 10 ^ 10)) :=
          mul_le_mul_of_nonneg_right hE_vol_le (by positivity)
      _ = (8 * (δ ^ 5 / 10 ^ 10)) * (2 * Real.pi) := by ring
  have hlower : δ ^ 5 / 64000000 ≤ ∫ θ in E, (4 * d θ + 16 / r₀) := by
    calc δ ^ 5 / 64000000 = (δ ^ 5 / 32000000) * (1 / 2) := by ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left he (by positivity)) hpl
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hδ5 : 0 < δ ^ 5 := by positivity
  nlinarith

#print axioms lK_ge_one_sub_gK_sum
#print axioms Phi_gK_gK_lK_eq_zero
#print axioms perturbed_spindle_weighted
#print axioms phi_lower_bounds_alternation
#print axioms spindle_four_step_ladder
#print axioms plancherel_anti_alternation_T2
#print axioms plancherel_anti_alternation_ball
#print axioms anti_alternation_dir_measure_lt

/-! ### 3. Finitary edge rule on `B_25`, rotated `H`-spindle fullness on `B_15`, and `q₀` lower bound -/

/-- Radius `r_i = H^(1 - α - i)` for the seven-step induction. -/
def indRadius (H α : ℝ) (i : ℕ) : ℝ := H ^ (1 - α - (i : ℝ))

/-- Outer averaging radius `A_i`: `r_0` for `i ≤ 6`, `H^(1/10)` for `i = 7`. -/
def outerRadius (H α : ℝ) (i : ℕ) : ℝ :=
  if i ≤ 6 then indRadius H α 0 else H ^ ((1 : ℝ) / 10)

/-- The colour-`col` disk average `p_i = P_{r_i}(1_{c = col})`. -/
def pAvg (H α : ℝ) (c : ℂ → Fin 3) (i : ℕ) (col : Fin 3) (z : ℂ) : ℝ :=
  diskAvg (indRadius H α i) (colorInd c col) z

/-- `b_{i, k} = P_{A_i} g_k(p_i)`. -/
def bAvg (H α : ℝ) (c : ℂ → Fin 3) (i k : ℕ) (col : Fin 3) (z : ℂ) : ℝ :=
  diskAvg (outerRadius H α i) (fun w => gK k (pAvg H α c i col w)) z

/-- `q_{i, k} = P_{A_i} l_k(p_i)`. -/
def qAvg (H α : ℝ) (c : ℂ → Fin 3) (i k : ℕ) (col : Fin 3) (z : ℂ) : ℝ :=
  diskAvg (outerRadius H α i) (fun w => lK k (pAvg H α c i col w)) z

/-- `h_{i, k} = P_{r_1} g_k(p_i)`. -/
def hAvg (H α : ℝ) (c : ℂ → Fin 3) (i k : ℕ) (col : Fin 3) (z : ℂ) : ℝ :=
  diskAvg (indRadius H α 1) (fun w => gK k (pAvg H α c i col w)) z

lemma Phi_le_two {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    Phi a b c ≤ 2 := by
  unfold Phi
  have h1 : min a (min b c) ≤ 1 := le_trans (min_le_left _ _) ha.2
  have h2 : max 0 (a + b + c - 1) ≤ 2 := max_le (by norm_num) (by linarith [ha.2, hb.2, hc.2])
  nlinarith [le_min ha.1 (le_min hb.1 hc.1), le_max_left (0 : ℝ) (a + b + c - 1)]

lemma Phi_lip3 {a b c₁ c₂ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc₁ : c₁ ∈ Icc (0 : ℝ) 1) (hc₂ : c₂ ∈ Icc (0 : ℝ) 1) :
    Phi a b c₁ ≤ Phi a b c₂ + 3 * |c₁ - c₂| := by
  unfold Phi
  have hle : c₁ ≤ c₂ + |c₁ - c₂| := by linarith [(abs_le.mp (le_rfl : |c₁ - c₂| ≤ |c₁ - c₂|)).2]
  have hnn : 0 ≤ |c₁ - c₂| := abs_nonneg _
  have hm1 : min a (min b c₁) ≤ min a (min b c₂) + |c₁ - c₂| := by
    rcases le_total a (min b c₂) with h | h
    · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by linarith)
    · rw [min_eq_right h]
      rcases le_total b c₂ with h' | h'
      · rw [min_eq_left h']; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
      · rw [min_eq_right h']; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hle)
  have hm2 : max 0 (a + b + c₁ - 1) ≤ max 0 (a + b + c₂ - 1) + |c₁ - c₂| :=
    max_le (by linarith [le_max_left (0 : ℝ) (a + b + c₂ - 1)])
      (by linarith [le_max_right (0 : ℝ) (a + b + c₂ - 1)])
  have hbd1 : min a (min b c₁) ≤ 1 := le_trans (min_le_left _ _) ha.2
  have hbd2 : max 0 (a + b + c₂ - 1) ≤ 2 := max_le (by norm_num) (by linarith [ha.2, hb.2, hc₂.2])
  have hnn1 : 0 ≤ min a (min b c₂) := le_min ha.1 (le_min hb.1 hc₂.1)
  have hnn1' : 0 ≤ min a (min b c₁) := le_min ha.1 (le_min hb.1 hc₁.1)
  have hnn2 : 0 ≤ max 0 (a + b + c₂ - 1) := le_max_left _ _
  have hnn2' : 0 ≤ max 0 (a + b + c₁ - 1) := le_max_left _ _
  nlinarith

lemma integrableOn_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hSfin : μ S ≠ ⊤) {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hbd : ∀ x, |f x| ≤ C) : IntegrableOn f S μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
  exact ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbd x)⟩

lemma pAvg_mem_Icc {H α : ℝ} (hH : 1 ≤ H) {c : ℂ → Fin 3} (hc : Measurable c) (i : ℕ) (col : Fin 3) (z : ℂ) :
    pAvg H α c i col z ∈ Icc (0 : ℝ) 1 :=
  diskAvg_mem_Icc (Real.rpow_pos_of_pos (by linarith) _)
    (Graham.DiskAvg.colorInd_measurable hc col) (Graham.DiskAvg.colorInd_mem_Icc c col) z

lemma pAvg_measurable {H α : ℝ} {c : ℂ → Fin 3} (hc : Measurable c) (i : ℕ) (col : Fin 3) :
    Measurable (pAvg H α c i col) :=
  diskAvg_measurable (Graham.DiskAvg.colorInd_measurable hc col)

lemma sum_pAvg {H α : ℝ} (hH : 1 ≤ H) {c : ℂ → Fin 3} (hc : Measurable c) (i : ℕ) (z : ℂ) :
    ∑ col : Fin 3, pAvg H α c i col z = 1 := by
  have hr : 0 < indRadius H α i := Real.rpow_pos_of_pos (by linarith) _
  unfold pAvg
  rw [← diskAvg_finsetSum Finset.univ (M := 1)
    (fun col _ => Graham.DiskAvg.colorInd_measurable hc col)
    (fun col _ w => by
      rw [abs_of_nonneg (Graham.DiskAvg.colorInd_mem_Icc c col w).1]
      exact (Graham.DiskAvg.colorInd_mem_Icc c col w).2)]
  have h1 : (fun w => ∑ col : Fin 3, colorInd c col w) = fun _ => (1 : ℝ) := by
    ext w; exact Graham.DiskAvg.colorInd_sum c w
  rw [h1, diskAvg_const hr]

/-- Clean sequential hypothesis bundle for the initial polynomial-scale contradiction. Discharged from Part I smoothing (`TorusSmoothing`) +
`Periodization` + `GapSelection`. -/
structure InitialScaleSeq where
  H : ℕ → ℝ
  c : ℕ → ℂ → Fin 3
  α : ℝ
  hH_tendsto : Tendsto H atTop atTop
  hH_ge : ∀ n, 10 ≤ H n
  hc_meas : ∀ n, Measurable (c n)
  hα_mem : α ∈ Ioo ((1 : ℝ) / 3) (1 / 2)
  /-- Eq. (6) on `B_40` for `i = 1, ..., 7`. -/
  eq6_tendsto : ∀ (i : ℕ), 1 ≤ i → i ≤ 7 → ∀ col : Fin 3,
    Tendsto (fun n =>
      (1 / (Real.pi * (40 * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ x in Metric.ball (0 : ℂ) (40 * H n),
            Phi (pAvg (H n) α (c n) i col x)
                (pAvg (H n) α (c n) i col (x + Complex.exp (Complex.I * (θ : ℂ))))
                (pAvg (H n) α (c n) (i - 1) col (x + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      atTop (𝓝 0)
  /-- Shift invariance of `p₀` at scale `r₀` on `B_30`. -/
  p0_shift_tendsto : ∀ col : Fin 3,
    Tendsto (fun n =>
      (1 / (Real.pi * (30 * H n) ^ 2)) * (1 / (Real.pi * (indRadius (H n) α 0) ^ 2)) *
        ∫ y in Metric.ball (0 : ℂ) (indRadius (H n) α 0),
          ∫ x in Metric.ball (0 : ℂ) (30 * H n),
            |pAvg (H n) α (c n) 0 col (x + y) - pAvg (H n) α (c n) 0 col x|)
      atTop (𝓝 0)
  /-- Eq. (7) on `B_30` for `i = 1, ..., 7` and `k ≥ 10`. -/
  eq7_tendsto : ∀ (i : ℕ), 1 ≤ i → i ≤ 7 → ∀ (k : ℕ), 10 ≤ k → ∀ col : Fin 3,
    Tendsto (fun n =>
      (1 / (Real.pi * (30 * H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ x in Metric.ball (0 : ℂ) (30 * H n),
            Phi (hAvg (H n) α (c n) i k col x)
                (hAvg (H n) α (c n) i k col (x + Complex.exp (Complex.I * (θ : ℂ))))
                (qAvg (H n) α (c n) (i - 1) k col (x + Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      atTop (𝓝 0)

/-- `indRadius H α 0 = H^(1 - α) → ∞` as `H → ∞` when `α < 1/2`. -/
lemma InitialScaleSeq.r0_tendsto (S : InitialScaleSeq) :
    Tendsto (fun n => indRadius (S.H n) S.α 0) atTop atTop := by
  have hexp : 0 < 1 - S.α - ((0 : ℕ) : ℝ) := by simp; linarith [S.hα_mem.2]
  exact (tendsto_rpow_atTop hexp).comp S.hH_tendsto

/-- `indRadius H α 0 / H = H^(-α) → 0` as `H → ∞`. -/
lemma InitialScaleSeq.r0_div_H_tendsto (S : InitialScaleSeq) :
    Tendsto (fun n => indRadius (S.H n) S.α 0 / S.H n) atTop (𝓝 0) := by
  have heq : ∀ n, indRadius (S.H n) S.α 0 / S.H n = (S.H n) ^ (-S.α) := fun n => by
    have hH : 0 < S.H n := by linarith [S.hH_ge n]
    unfold indRadius
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (S.H n), ← Real.rpow_add hH]
    congr 1; simp; ring
  simp_rw [heq]
  exact (tendsto_rpow_neg_atTop (by linarith [S.hα_mem.1] : 0 < S.α)).comp S.hH_tendsto

/-- `indRadius H α 1 / indRadius H α 0 = H^(-1) → 0`. -/
lemma InitialScaleSeq.r1_div_r0_tendsto (S : InitialScaleSeq) :
    Tendsto (fun n => indRadius (S.H n) S.α 1 / indRadius (S.H n) S.α 0) atTop (𝓝 0) := by
  have heq : ∀ n, indRadius (S.H n) S.α 1 / indRadius (S.H n) S.α 0 = (S.H n) ^ (-(1 : ℝ)) := fun n => by
    have hH : 0 < S.H n := by linarith [S.hH_ge n]
    unfold indRadius
    rw [← Real.rpow_sub hH]
    congr 1; push_cast; ring
  simp_rw [heq]
  exact (tendsto_rpow_neg_atTop zero_lt_one).comp S.hH_tendsto

/-- `indRadius H α 1 = H^(-α) → 0`. -/
lemma InitialScaleSeq.r1_tendsto (S : InitialScaleSeq) :
    Tendsto (fun n => indRadius (S.H n) S.α 1) atTop (𝓝 0) := by
  have heq : ∀ n, indRadius (S.H n) S.α 1 = (S.H n) ^ (-S.α) := fun n => by
    unfold indRadius; congr 1; simp
  simp_rw [heq]
  exact (tendsto_rpow_neg_atTop (by linarith [S.hα_mem.1] : 0 < S.α)).comp S.hH_tendsto

/-- `outerRadius H α i → ∞` for every `i : ℕ`. -/
lemma InitialScaleSeq.outerRadius_tendsto (S : InitialScaleSeq) (i : ℕ) :
    Tendsto (fun n => outerRadius (S.H n) S.α i) atTop atTop := by
  unfold outerRadius
  split_ifs
  · exact S.r0_tendsto
  · exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp S.hH_tendsto

/-- `outerRadius H α i / H → 0` for every `i : ℕ`. -/
lemma InitialScaleSeq.outerRadius_div_H_tendsto (S : InitialScaleSeq) (i : ℕ) :
    Tendsto (fun n => outerRadius (S.H n) S.α i / S.H n) atTop (𝓝 0) := by
  unfold outerRadius
  split_ifs
  · exact S.r0_div_H_tendsto
  · have heq : ∀ n, (S.H n) ^ ((1 : ℝ) / 10) / S.H n = (S.H n) ^ (-((9 : ℝ) / 10)) := fun n => by
      have hH : 0 < S.H n := by linarith [S.hH_ge n]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (S.H n), ← Real.rpow_add hH]
      congr 1; norm_num
    simp_rw [heq]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp S.hH_tendsto

/-- Every vertex of the unit Moser spindle has norm `≤ 2`. -/
lemma spindle_vertex_norm_le (i : Fin 7) : ‖Graham.Spindle.vertices i‖ ≤ 2 := by
  have h3sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h11sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  let a : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩
  let b : ℂ := ⟨Real.sqrt 3 / 2, -1 / 2⟩
  let u : ℂ := ⟨5 / 6, Real.sqrt 11 / 6⟩
  have na : ‖a‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2; dsimp [a]; nlinarith
  have nb : ‖b‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2; dsimp [b]; nlinarith
  have nu : ‖u‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2; dsimp [u]; nlinarith
  have nab : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by rw [na, nb]; norm_num)
  fin_cases i
  · change ‖(0 : ℂ)‖ ≤ 2; simp
  · change ‖a‖ ≤ 2; linarith
  · change ‖b‖ ≤ 2; linarith
  · change ‖a + b‖ ≤ 2; exact nab
  · change ‖u * a‖ ≤ 2; rw [norm_mul, nu, na]; norm_num
  · change ‖u * b‖ ≤ 2; rw [norm_mul, nu, nb]; norm_num
  · change ‖u * (a + b)‖ ≤ 2; rw [norm_mul, nu, one_mul]; exact nab

/-- Markov inequality on a finite-measure set `S` for a nonnegative measurable function `f`:
`ε * μ.real {x ∈ S | ε ≤ f x} ≤ ∫ x in S, f x ∂μ`. -/
lemma markov_setIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hSm : MeasurableSet S) (hSfin : μ S ≠ ⊤)
    {f : α → ℝ} (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : IntegrableOn f S μ) {ε : ℝ} (_hε : 0 ≤ ε) :
    ε * μ.real {x ∈ S | ε ≤ f x} ≤ ∫ x in S, f x ∂μ := by
  let A : Set α := {x ∈ S | ε ≤ f x}
  have hAm : MeasurableSet A := hSm.inter (measurableSet_le measurable_const hf_m)
  have hAsub : A ⊆ S := fun _ h => h.1
  have hAfin : μ A ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono hAsub)
  have : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin.lt_top⟩
  calc ε * μ.real A = ∫ _ in A, ε ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in A, f x ∂μ :=
        setIntegral_mono_on (integrable_const ε) (hf_int.mono_set hAsub) hAm (fun x hx => hx.2)
    _ ≤ ∫ x in S, f x ∂μ :=
        setIntegral_mono_set hf_int (Eventually.of_forall hf_nn) (Eventually.of_forall hAsub)

/-- `Phi (p_1(x + y), p_1(x + y + e^{iθ}), p_0(x + i H e^{iθ}))` averages to `0` on `B_25 × (0, 2π) × B(0, r_0)`. -/
theorem InitialScaleSeq.shifted_eq6_tendsto (S : InitialScaleSeq) (col : Fin 3) :
    Tendsto (fun n =>
      (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
            ((1 / (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)) *
              ∫ y in Metric.ball (0 : ℂ) (indRadius (S.H n) S.α 0),
                Phi (pAvg (S.H n) S.α (S.c n) 1 col (x + y))
                    (pAvg (S.H n) S.α (S.c n) 1 col (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                    (pAvg (S.H n) S.α (S.c n) 0 col (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, indRadius (S.H n) S.α 0 ≤ S.H n := by
    filter_upwards [(S.r0_div_H_tendsto).eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hH : 0 < S.H n := by linarith [S.hH_ge n]
    exact ((div_lt_one hH).mp hn).le
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_
    (((S.eq6_tendsto 1 le_rfl (by omega) col).const_mul ((40 / 25 : ℝ) ^ 2)).add
      ((S.p0_shift_tendsto col).const_mul (3 * (30 / 25 : ℝ) ^ 2))
      |>.trans (by simp))
  · have hH : 0 < S.H n := by linarith [S.hH_ge n]
    have hr0 : 0 < indRadius (S.H n) S.α 0 := Real.rpow_pos_of_pos hH _
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ _ =>
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ =>
        mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
          Phi_nonneg (pAvg_mem_Icc (by linarith [S.hH_ge n]) (S.hc_meas n) _ _ _).1
            (pAvg_mem_Icc (by linarith [S.hH_ge n]) (S.hc_meas n) _ _ _).1
            (pAvg_mem_Icc (by linarith [S.hH_ge n]) (S.hc_meas n) _ _ _).1))
  · filter_upwards [hev] with n hr0H
    have hH : 0 < S.H n := by linarith [S.hH_ge n]
    have hH1 : 1 ≤ S.H n := by linarith [S.hH_ge n]
    have hr0 : 0 < indRadius (S.H n) S.α 0 := Real.rpow_pos_of_pos hH _
    let r0 := indRadius (S.H n) S.α 0
    let p1 := pAvg (S.H n) S.α (S.c n) 1 col
    let p0 := pAvg (S.H n) S.α (S.c n) 0 col
    have hp1_m : Measurable p1 := pAvg_measurable (S.hc_meas n) 1 col
    have hp0_m : Measurable p0 := pAvg_measurable (S.hc_meas n) 0 col
    have hp1_01 : ∀ z, p1 z ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 1 col
    have hp0_01 : ∀ z, p0 z ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 0 col
    have hstep_θ : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
          ((1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
            Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) ≤
        (∫ z in Metric.ball (0 : ℂ) (40 * S.H n),
          Phi (p1 z) (p1 (z + Complex.exp (Complex.I * (θ : ℂ))))
              (p0 (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) +
        3 * ((1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
          ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z|) := by
      intro θ _
      let t : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      let Zt : ℂ := Complex.I * (S.H n : ℂ) * t
      have ht_norm : ‖t‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
      have hZt_norm : ‖Zt‖ = S.H n := by
        dsimp only [Zt]
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hH, ht_norm]; ring
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (25 * S.H n))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r0)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hF_m : Measurable (fun q : ℂ × ℂ => Phi (p1 (q.1 + q.2)) (p1 (q.1 + q.2 + t)) (p0 (q.1 + Zt))) :=
        Phi_continuous.measurable.comp
          ((hp1_m.comp (measurable_fst.add measurable_snd)).prodMk
            ((hp1_m.comp ((measurable_fst.add measurable_snd).add measurable_const)).prodMk
              (hp0_m.comp (measurable_fst.add measurable_const))))
      have hF_int : Integrable (fun q : ℂ × ℂ => Phi (p1 (q.1 + q.2)) (p1 (q.1 + q.2 + t)) (p0 (q.1 + Zt)))
          ((volume.restrict (Metric.ball (0 : ℂ) (25 * S.H n))).prod (volume.restrict (Metric.ball (0 : ℂ) r0))) :=
        ⟨hF_m.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)]
          exact Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _))⟩
      rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_int]
      have hinner : ∀ y ∈ Metric.ball (0 : ℂ) r0,
          ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
            Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + Zt)) ≤
          (∫ z in Metric.ball (0 : ℂ) (40 * S.H n), Phi (p1 z) (p1 (z + t)) (p0 (z + Zt))) +
          3 * ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z| := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hsub1 : ∀ x ∈ Metric.ball (0 : ℂ) (25 * S.H n), x + y ∈ Metric.ball (0 : ℂ) (40 * S.H n) := by
          intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx ⊢
          calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
            _ < 25 * S.H n + r0 := add_lt_add hx hy
            _ ≤ 40 * S.H n := by linarith
        have hsub2 : ∀ x ∈ Metric.ball (0 : ℂ) (25 * S.H n), x + Zt ∈ Metric.ball (0 : ℂ) (30 * S.H n) := by
          intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx ⊢
          calc ‖x + Zt‖ ≤ ‖x‖ + ‖Zt‖ := norm_add_le _ _
            _ < 25 * S.H n + S.H n := by linarith [hZt_norm]
            _ ≤ 30 * S.H n := by linarith
        have hint_a := integrableOn_of_bdd (μ := (volume : Measure ℂ)) (S := Metric.ball (0 : ℂ) (25 * S.H n))
          measure_ball_lt_top.ne
          (f := fun x => Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + Zt)))
          (Phi_continuous.measurable.comp
            ((hp1_m.comp (measurable_id.add measurable_const)).prodMk
              ((hp1_m.comp ((measurable_id.add measurable_const).add measurable_const)).prodMk
                (hp0_m.comp (measurable_id.add measurable_const)))))
          (C := 2) (fun x => by
            rw [abs_of_nonneg (Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)]
            exact Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _))
        have hint_b := integrableOn_of_bdd (μ := (volume : Measure ℂ)) (S := Metric.ball (0 : ℂ) (25 * S.H n))
          measure_ball_lt_top.ne
          (f := fun x => Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + y + Zt)))
          (Phi_continuous.measurable.comp
            ((hp1_m.comp (measurable_id.add measurable_const)).prodMk
              ((hp1_m.comp ((measurable_id.add measurable_const).add measurable_const)).prodMk
                (hp0_m.comp ((measurable_id.add measurable_const).add measurable_const)))))
          (C := 2) (fun x => by
            rw [abs_of_nonneg (Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)]
            exact Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _))
        have hint_c := integrableOn_of_bdd (μ := (volume : Measure ℂ)) (S := Metric.ball (0 : ℂ) (25 * S.H n))
          measure_ball_lt_top.ne
          (f := fun x => 3 * |p0 (x + Zt) - p0 (x + y + Zt)|)
          (measurable_const.mul (continuous_abs.measurable.comp
            ((hp0_m.comp (measurable_id.add measurable_const)).sub
              (hp0_m.comp ((measurable_id.add measurable_const).add measurable_const)))))
          (C := 3) (fun x => by
            rw [abs_of_nonneg (by positivity)]
            have h1 : |p0 (x + Zt) - p0 (x + y + Zt)| ≤ 1 :=
              abs_le.mpr ⟨by linarith [(hp0_01 (x + Zt)).1, (hp0_01 (x + y + Zt)).2],
                          by linarith [(hp0_01 (x + Zt)).2, (hp0_01 (x + y + Zt)).1]⟩
            linarith)
        have hsplit : ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
              Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + Zt)) ≤
            (∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
              Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + y + Zt))) +
            3 * ∫ x in Metric.ball (0 : ℂ) (25 * S.H n), |p0 (x + Zt + y) - p0 (x + Zt)| := by
          have h1 : ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
                Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + Zt)) ≤
              (∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
                Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + y + Zt))) +
              ∫ x in Metric.ball (0 : ℂ) (25 * S.H n), 3 * |p0 (x + Zt) - p0 (x + y + Zt)| := by
            rw [← integral_add hint_b hint_c]
            exact setIntegral_mono_on hint_a (hint_b.add hint_c) Metric.isOpen_ball.measurableSet
              fun x _ => Phi_lip3 (hp1_01 _) (hp1_01 _) (hp0_01 _) (hp0_01 _)
          have h2 : ∫ x in Metric.ball (0 : ℂ) (25 * S.H n), 3 * |p0 (x + Zt) - p0 (x + y + Zt)| =
              3 * ∫ x in Metric.ball (0 : ℂ) (25 * S.H n), |p0 (x + Zt + y) - p0 (x + Zt)| := by
            rw [integral_const_mul]
            congr 1; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
            rw [show x + y + Zt = x + Zt + y by ring, abs_sub_comm]
          linarith
        have hshift1 : ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
              Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + y + Zt)) ≤
            ∫ z in Metric.ball (0 : ℂ) (40 * S.H n), Phi (p1 z) (p1 (z + t)) (p0 (z + Zt)) := by
          have hcv : ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
                (fun z => Phi (p1 z) (p1 (z + t)) (p0 (z + Zt))) (x + y) =
              ∫ z in (fun x => x + y) '' Metric.ball (0 : ℂ) (25 * S.H n),
                Phi (p1 z) (p1 (z + t)) (p0 (z + Zt)) := by
            have h := (measurePreserving_add_right volume y).setIntegral_preimage_emb
              (measurableEmbedding_addRight y) (fun z => Phi (p1 z) (p1 (z + t)) (p0 (z + Zt)))
              ((fun x => x + y) '' Metric.ball (0 : ℂ) (25 * S.H n))
            rwa [Set.preimage_image_eq _ (add_left_injective y)] at h
          rw [hcv]
          refine setIntegral_mono_set
            (integrableOn_of_bdd measure_ball_lt_top.ne
              (f := fun z => Phi (p1 z) (p1 (z + t)) (p0 (z + Zt)))
              (Phi_continuous.measurable.comp
                (hp1_m.prodMk ((hp1_m.comp (measurable_id.add measurable_const)).prodMk
                  (hp0_m.comp (measurable_id.add measurable_const)))))
              (C := 2) (fun z => by
                rw [abs_of_nonneg (Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)]
                exact Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _)))
            (Eventually.of_forall fun z => Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)
            (Eventually.of_forall fun z ⟨x, hx, hxz⟩ => hxz ▸ hsub1 x hx)
        have hshift2 : ∫ x in Metric.ball (0 : ℂ) (25 * S.H n), |p0 (x + Zt + y) - p0 (x + Zt)| ≤
            ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z| := by
          have hcv : ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
                (fun z => |p0 (z + y) - p0 z|) (x + Zt) =
              ∫ z in (fun x => x + Zt) '' Metric.ball (0 : ℂ) (25 * S.H n),
                |p0 (z + y) - p0 z| := by
            have h := (measurePreserving_add_right volume Zt).setIntegral_preimage_emb
              (measurableEmbedding_addRight Zt) (fun z => |p0 (z + y) - p0 z|)
              ((fun x => x + Zt) '' Metric.ball (0 : ℂ) (25 * S.H n))
            rwa [Set.preimage_image_eq _ (add_left_injective Zt)] at h
          rw [hcv]
          refine setIntegral_mono_set
            (integrableOn_of_bdd measure_ball_lt_top.ne
              (f := fun z => |p0 (z + y) - p0 z|)
              (continuous_abs.measurable.comp ((hp0_m.comp (measurable_id.add measurable_const)).sub hp0_m))
              (C := 1) (fun z => by
                rw [abs_abs]
                exact abs_le.mpr ⟨by linarith [(hp0_01 (z + y)).1, (hp0_01 z).2],
                                  by linarith [(hp0_01 (z + y)).2, (hp0_01 z).1]⟩))
            (Eventually.of_forall fun z => abs_nonneg _)
            (Eventually.of_forall fun z ⟨x, hx, hxz⟩ => hxz ▸ hsub2 x hx)
        linarith
      have hIy_lhs : IntegrableOn (fun y => ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
            Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + Zt)))
          (Metric.ball (0 : ℂ) r0) volume := hF_int.integral_prod_right
      have hIy_rhs2 : IntegrableOn (fun y => 3 * ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z|)
          (Metric.ball (0 : ℂ) r0) volume := by
        have hjm : Measurable (fun q : ℂ × ℂ => |p0 (q.2 + q.1) - p0 q.2|) :=
          continuous_abs.measurable.comp ((hp0_m.comp (measurable_snd.add measurable_fst)).sub (hp0_m.comp measurable_snd))
        refine integrableOn_of_bdd measure_ball_lt_top.ne
          (f := fun y => 3 * ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z|)
          ((hjm.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Metric.ball (0 : ℂ) (30 * S.H n)))).measurable.const_mul 3)
          (C := 3 * (Real.pi * (30 * S.H n) ^ 2)) fun y => by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => abs_nonneg _))]
          have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (30 * S.H n))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          have hle : ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z| ≤
              Real.pi * (30 * S.H n) ^ 2 := by
            calc ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z|
                ≤ ∫ _ in Metric.ball (0 : ℂ) (30 * S.H n), (1 : ℝ) :=
                  setIntegral_mono_on
                    (integrableOn_of_bdd measure_ball_lt_top.ne
                      (f := fun z => |p0 (z + y) - p0 z|)
                      (continuous_abs.measurable.comp ((hp0_m.comp (measurable_id.add measurable_const)).sub hp0_m))
                      (C := 1) (fun z => by
                        rw [abs_abs]
                        exact abs_le.mpr ⟨by linarith [(hp0_01 (z + y)).1, (hp0_01 z).2],
                                          by linarith [(hp0_01 (z + y)).2, (hp0_01 z).1]⟩))
                    (integrable_const 1) Metric.isOpen_ball.measurableSet fun z _ =>
                      abs_le.mpr ⟨by linarith [(hp0_01 (z + y)).1, (hp0_01 z).2],
                                  by linarith [(hp0_01 (z + y)).2, (hp0_01 z).1]⟩
              _ = Real.pi * (30 * S.H n) ^ 2 := by
                  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
                    volume_ball_complex_toReal 0 (by positivity)]
          linarith
      have hIy_le : ∫ y in Metric.ball (0 : ℂ) r0,
            ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
              Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + Zt)) ≤
          (∫ _ in Metric.ball (0 : ℂ) r0,
            ∫ z in Metric.ball (0 : ℂ) (40 * S.H n), Phi (p1 z) (p1 (z + t)) (p0 (z + Zt))) +
          ∫ y in Metric.ball (0 : ℂ) r0,
            3 * ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z| := by
        rw [← integral_add (integrable_const _) hIy_rhs2]
        exact setIntegral_mono_on hIy_lhs ((integrable_const _).add hIy_rhs2)
          Metric.isOpen_ball.measurableSet hinner
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 hr0,
        integral_const_mul] at hIy_le
      have hmul := mul_le_mul_of_nonneg_left hIy_le (show (0 : ℝ) ≤ 1 / (Real.pi * r0 ^ 2) by positivity)
      set J1 : ℝ := ∫ z in Metric.ball (0 : ℂ) (40 * S.H n), Phi (p1 z) (p1 (z + t)) (p0 (z + Zt))
      set J2 : ℝ := ∫ y in Metric.ball (0 : ℂ) r0, ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z|
      have hr0_ne : r0 ≠ 0 := hr0.ne'
      calc (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
              ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
                Phi (p1 (x + y)) (p1 (x + y + t)) (p0 (x + Zt))
          ≤ (1 / (Real.pi * r0 ^ 2)) * ((Real.pi * r0 ^ 2) * J1 + 3 * J2) := hmul
        _ = J1 + 3 * ((1 / (Real.pi * r0 ^ 2)) * J2) := by
            field_simp [Real.pi_ne_zero, hr0_ne]
    have hIoo_fin : volume (Ioo (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hIoo_fin.lt_top⟩
    have hIθ_lhs : IntegrableOn (fun θ : ℝ =>
        ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
          ((1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
            Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))))
        (Ioo (0 : ℝ) (2 * Real.pi)) volume := by
      have hm_inner : Measurable (fun q : (ℝ × ℂ) × ℂ =>
          Phi (p1 (q.1.2 + q.2)) (p1 (q.1.2 + q.2 + Complex.exp (Complex.I * (q.1.1 : ℂ))))
              (p0 (q.1.2 + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (q.1.1 : ℂ))))) := by
        have hexp : Measurable (fun q : (ℝ × ℂ) × ℂ => Complex.exp (Complex.I * (q.1.1 : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)))
        have hx : Measurable (fun q : (ℝ × ℂ) × ℂ => q.1.2) := measurable_snd.comp measurable_fst
        have hy : Measurable (fun q : (ℝ × ℂ) × ℂ => q.2) := measurable_snd
        exact Phi_continuous.measurable.comp
          ((hp1_m.comp (hx.add hy)).prodMk
            ((hp1_m.comp ((hx.add hy).add hexp)).prodMk
              (hp0_m.comp (hx.add (measurable_const.mul hexp)))))
      have hm_y := (hm_inner.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Metric.ball (0 : ℂ) r0))).measurable.const_mul (1 / (Real.pi * r0 ^ 2))
      have hm_x := (hm_y.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Metric.ball (0 : ℂ) (25 * S.H n)))).measurable
      refine integrableOn_of_bdd hIoo_fin hm_x (C := 2 * (Real.pi * (25 * S.H n) ^ 2)) fun θ => ?_
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (25 * S.H n))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r0)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hinner_bd : ∀ x : ℂ, (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
          Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
              (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ≤ 2 := fun x => by
        have hle2 : ∫ y in Metric.ball (0 : ℂ) r0,
            Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ≤
            2 * (Real.pi * r0 ^ 2) := by
          calc _ ≤ ∫ _ in Metric.ball (0 : ℂ) r0, (2 : ℝ) :=
                setIntegral_mono_on
                  (integrableOn_of_bdd measure_ball_lt_top.ne
                    (f := fun y => Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                      (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
                    (Phi_continuous.measurable.comp
                      ((hp1_m.comp (measurable_const.add measurable_id)).prodMk
                        ((hp1_m.comp ((measurable_const.add measurable_id).add measurable_const)).prodMk
                          measurable_const)))
                    (C := 2) (fun y => by
                      rw [abs_of_nonneg (Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)]
                      exact Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _)))
                  (integrable_const 2) Metric.isOpen_ball.measurableSet fun y _ =>
                    Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _)
            _ = 2 * (Real.pi * r0 ^ 2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real,
                  volume_ball_complex_toReal 0 hr0]; ring
        calc (1 / (Real.pi * r0 ^ 2)) * _ ≤ (1 / (Real.pi * r0 ^ 2)) * (2 * (Real.pi * r0 ^ 2)) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
          _ = 2 := by have hr0_ne : r0 ≠ 0 := hr0.ne'; field_simp [Real.pi_ne_zero, hr0_ne]
      rw [abs_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ =>
        mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
          Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1))]
      calc _ ≤ ∫ _ in Metric.ball (0 : ℂ) (25 * S.H n), (2 : ℝ) :=
            setIntegral_mono_on
              (integrableOn_of_bdd measure_ball_lt_top.ne
                (f := fun x => (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
                  Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                      (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
                (hm_y.comp (measurable_const.prodMk measurable_id)) (C := 2) fun x => by
                rw [abs_of_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
                  Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1))]
                exact hinner_bd x)
              (integrable_const 2) Metric.isOpen_ball.measurableSet fun x _ => hinner_bd x
        _ = 2 * (Real.pi * (25 * S.H n) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              volume_ball_complex_toReal 0 (by positivity)]; ring
    have hIθ_rhs1 : IntegrableOn (fun θ : ℝ =>
        ∫ z in Metric.ball (0 : ℂ) (40 * S.H n),
          Phi (p1 z) (p1 (z + Complex.exp (Complex.I * (θ : ℂ))))
              (p0 (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        (Ioo (0 : ℝ) (2 * Real.pi)) volume := by
      have hm_j : Measurable (fun q : ℝ × ℂ =>
          Phi (p1 q.2) (p1 (q.2 + Complex.exp (Complex.I * (q.1 : ℂ))))
              (p0 (q.2 + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ))))) := by
        have hexp : Measurable (fun q : ℝ × ℂ => Complex.exp (Complex.I * (q.1 : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))
        exact Phi_continuous.measurable.comp
          ((hp1_m.comp measurable_snd).prodMk
            ((hp1_m.comp (measurable_snd.add hexp)).prodMk
              (hp0_m.comp (measurable_snd.add (measurable_const.mul hexp)))))
      refine integrableOn_of_bdd hIoo_fin
        ((hm_j.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Metric.ball (0 : ℂ) (40 * S.H n)))).measurable)
        (C := 2 * (Real.pi * (40 * S.H n) ^ 2)) fun θ => ?_
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (40 * S.H n))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      rw [abs_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun z _ =>
        Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)]
      calc _ ≤ ∫ _ in Metric.ball (0 : ℂ) (40 * S.H n), (2 : ℝ) :=
            setIntegral_mono_on
              (integrableOn_of_bdd measure_ball_lt_top.ne
                (f := fun z => Phi (p1 z) (p1 (z + Complex.exp (Complex.I * (θ : ℂ))))
                  (p0 (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
                (hm_j.comp (measurable_const.prodMk measurable_id)) (C := 2) fun z => by
                rw [abs_of_nonneg (Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)]
                exact Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _))
              (integrable_const 2) Metric.isOpen_ball.measurableSet fun z _ =>
                Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _)
        _ = 2 * (Real.pi * (40 * S.H n) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              volume_ball_complex_toReal 0 (by positivity)]; ring
    have hIθ_le : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
            ((1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
              Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                  (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) ≤
        (∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (40 * S.H n),
            Phi (p1 z) (p1 (z + Complex.exp (Complex.I * (θ : ℂ))))
                (p0 (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) +
        ∫ _ in Ioo (0 : ℝ) (2 * Real.pi),
          3 * ((1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
            ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z|) := by
      rw [← integral_add hIθ_rhs1 (integrable_const _)]
      exact setIntegral_mono_on hIθ_lhs (hIθ_rhs1.add (integrable_const _))
        measurableSet_Ioo hstep_θ
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by positivity)] at hIθ_le
    have hmul := mul_le_mul_of_nonneg_left hIθ_le
      (show (0 : ℝ) ≤ (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) by positivity)
    set I1 : ℝ := ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z in Metric.ball (0 : ℂ) (40 * S.H n),
      Phi (p1 z) (p1 (z + Complex.exp (Complex.I * (θ : ℂ))))
          (p0 (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    set I2 : ℝ := ∫ y in Metric.ball (0 : ℂ) r0, ∫ z in Metric.ball (0 : ℂ) (30 * S.H n), |p0 (z + y) - p0 z|
    calc (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
            ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
              ((1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
                Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                    (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
        ≤ (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
            (I1 + (2 * Real.pi) * (3 * ((1 / (Real.pi * r0 ^ 2)) * I2))) := hmul
      _ = (40 / 25 : ℝ) ^ 2 * ((1 / (Real.pi * (40 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) * I1) +
          3 * (30 / 25 : ℝ) ^ 2 * ((1 / (Real.pi * (30 * S.H n) ^ 2)) * (1 / (Real.pi * r0 ^ 2)) * I2) := by
          field_simp [Real.pi_ne_zero, hH.ne', hr0.ne']

#print axioms InitialScaleSeq.shifted_eq6_tendsto

/-- Pointwise alternation lemma for fixed `(x, θ)`:
if `m_u = E_y[u]`, `m_v = E_y[v]` are within `τ` and `2τ` of `p0 x ≥ 1/2 - τ`, `p ≥ η`,
and `Φ_bar = E_y[Phi(u, v, p)] ≤ γ`, then `d = E_y[(u + v - 1)²]` is small and `e = E_y[(2u - 1)²]`
is close to `1`. -/
lemma ball_alternation_of_small_phi {r₀ p0x p η τ γ : ℝ} (hr₀ : 0 < r₀)
    (hη : 0 < η) (_hη1 : η ≤ 1) (hp : η ≤ p) (hp1 : p ≤ 1)
    (_hτ : 0 < τ) (hγ : 0 < γ)
    {u v : ℂ → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hu01 : ∀ y, u y ∈ Icc (0 : ℝ) 1) (hv01 : ∀ y, v y ∈ Icc (0 : ℝ) 1)
    (hp0_ge : 1 / 2 - τ ≤ p0x)
    (hmu : p0x - τ ≤ (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, u y)
    (hmv : p0x - 2 * τ ≤ (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, v y)
    (hPhi : (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, Phi (u y) (v y) p ≤ γ) :
    ((1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, (u y + v y - 1) ^ 2 ≤
      γ / η + 5 * τ + 2 * Real.sqrt (γ / η)) ∧
    (1 - 4 * ((2 / η ^ 2) * γ + (2 / η + 1) * (5 * τ + 2 * Real.sqrt (γ / η))) ≤
      (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, (2 * u y - 1) ^ 2) := by
  let B : Set ℂ := Metric.ball (0 : ℂ) r₀
  let avg : (ℂ → ℝ) → ℝ := fun f => (1 / (Real.pi * r₀ ^ 2)) * ∫ y in B, f y
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have havg_const : ∀ c : ℝ, avg (fun _ => c) = c := fun c => by
    dsimp only [avg, B]
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 hr₀]
    field_simp [Real.pi_ne_zero, hr₀.ne']
  have havg_mono : ∀ {f g : ℂ → ℝ}, IntegrableOn f B volume → IntegrableOn g B volume →
      (∀ y, f y ≤ g y) → avg f ≤ avg g := fun hf hg hle =>
    mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg hBm fun y _ => hle y) (by positivity)
  have havg_add : ∀ {f g : ℂ → ℝ}, IntegrableOn f B volume → IntegrableOn g B volume →
      avg (fun y => f y + g y) = avg f + avg g := fun hf hg => by
    dsimp only [avg]; rw [integral_add hf hg, mul_add]
  have havg_sub : ∀ {f g : ℂ → ℝ}, IntegrableOn f B volume → IntegrableOn g B volume →
      avg (fun y => f y - g y) = avg f - avg g := fun hf hg => by
    dsimp only [avg]; rw [integral_sub hf hg, mul_sub]
  have havg_mul : ∀ (c : ℝ) (f : ℂ → ℝ), avg (fun y => c * f y) = c * avg f := fun c f => by
    dsimp only [avg]; rw [integral_const_mul]; ring
  have hint_u : IntegrableOn u B volume := integrableOn_of_bdd hBfin hu_m (C := 1) fun y => by
    rw [abs_of_nonneg (hu01 y).1]; exact (hu01 y).2
  have hint_v : IntegrableOn v B volume := integrableOn_of_bdd hBfin hv_m (C := 1) fun y => by
    rw [abs_of_nonneg (hv01 y).1]; exact (hv01 y).2
  have hint_Phi : IntegrableOn (fun y => Phi (u y) (v y) p) B volume :=
    integrableOn_of_bdd hBfin
      (Phi_continuous.measurable.comp (hu_m.prodMk (hv_m.prodMk measurable_const)))
      (C := 2) fun y => by
        rw [abs_of_nonneg (Phi_nonneg (hu01 y).1 (hv01 y).1 (le_trans hη.le hp))]
        exact Phi_le_two (hu01 y) (hv01 y) ⟨le_trans hη.le hp, hp1⟩
  have hint_pos : IntegrableOn (fun y => max 0 (u y + v y - 1)) B volume :=
    integrableOn_of_bdd hBfin (measurable_const.max ((hu_m.add hv_m).sub measurable_const))
      (C := 1) fun y => by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [(hu01 y).2, (hv01 y).2])
  have hint_pos2 : IntegrableOn (fun y => max 0 (u y + v y - 1) ^ 2) B volume :=
    integrableOn_of_bdd hBfin ((measurable_const.max ((hu_m.add hv_m).sub measurable_const)).pow_const 2)
      (C := 1) fun y => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : max 0 (u y + v y - 1) ≤ 1 := max_le zero_le_one (by linarith [(hu01 y).2, (hv01 y).2])
        nlinarith [le_max_left (0 : ℝ) (u y + v y - 1)]
  have hint_neg : IntegrableOn (fun y => max 0 (1 - u y - v y)) B volume :=
    integrableOn_of_bdd hBfin (measurable_const.max ((measurable_const.sub hu_m).sub hv_m))
      (C := 1) fun y => by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [(hu01 y).1, (hv01 y).1])
  have hint_neg2 : IntegrableOn (fun y => max 0 (1 - u y - v y) ^ 2) B volume :=
    integrableOn_of_bdd hBfin ((measurable_const.max ((measurable_const.sub hu_m).sub hv_m)).pow_const 2)
      (C := 1) fun y => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : max 0 (1 - u y - v y) ≤ 1 := max_le zero_le_one (by linarith [(hu01 y).1, (hv01 y).1])
        nlinarith [le_max_left (0 : ℝ) (1 - u y - v y)]
  -- Step 1: `avg (max 0 (u + v - 1) ^ 2) ≤ γ / η`.
  have hpos2_le : avg (fun y => max 0 (u y + v y - 1) ^ 2) ≤ γ / η := by
    have h1 : avg (fun y => max 0 (u y + v y - 1) ^ 2) ≤ avg (fun y => (1 / η) * Phi (u y) (v y) p) :=
      havg_mono hint_pos2 (hint_Phi.const_mul (1 / η)) fun y => by
        rw [one_div_mul_eq_div]
        exact (phi_lower_bounds_alternation (hu01 y) (hv01 y) hp1 hη hp).1
    rw [havg_mul] at h1
    have h2 : (1 / η) * avg (fun y => Phi (u y) (v y) p) ≤ (1 / η) * γ :=
      mul_le_mul_of_nonneg_left hPhi (by positivity)
    have h3 : (1 / η) * γ = γ / η := one_div_mul_eq_div _ _
    linarith
  -- Step 2: `avg (max 0 (u + v - 1)) ≤ 2 * √(γ / η)` using `a ≤ a² / s + s` with `s = √(γ / η)`.
  let s : ℝ := Real.sqrt (γ / η)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hγ hη)
  have hpos_le : avg (fun y => max 0 (u y + v y - 1)) ≤ 2 * s := by
    have hpt : ∀ y, max 0 (u y + v y - 1) ≤ (1 / s) * max 0 (u y + v y - 1) ^ 2 + s := fun y => by
      have hsq : 0 ≤ (max 0 (u y + v y - 1) - s) ^ 2 := sq_nonneg _
      have h1 : 2 * s * max 0 (u y + v y - 1) ≤ max 0 (u y + v y - 1) ^ 2 + s ^ 2 := by linarith
      have h2 : s * ((1 / s) * max 0 (u y + v y - 1) ^ 2 + s) = max 0 (u y + v y - 1) ^ 2 + s ^ 2 := by
        field_simp [hs.ne']
      have h3 : s * max 0 (u y + v y - 1) ≤ s * ((1 / s) * max 0 (u y + v y - 1) ^ 2 + s) := by
        rw [h2]; nlinarith [le_max_left (0 : ℝ) (u y + v y - 1), hs]
      exact le_of_mul_le_mul_left h3 hs
    have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
    have h1 := havg_mono hint_pos
      (show IntegrableOn (fun y => (1 / s) * max 0 (u y + v y - 1) ^ 2 + s) B volume from
        (hint_pos2.const_mul (1 / s)).add (integrable_const s)) hpt
    rw [havg_add (hint_pos2.const_mul (1 / s)) (integrable_const s), havg_mul, havg_const] at h1
    have h2 : (1 / s) * avg (fun y => max 0 (u y + v y - 1) ^ 2) ≤ (1 / s) * (γ / η) :=
      mul_le_mul_of_nonneg_left hpos2_le (by positivity)
    have h3 : (1 / s) * (γ / η) = s := by
      have hsq : s ^ 2 = γ / η := Real.sq_sqrt (div_nonneg hγ.le hη.le)
      rw [← hsq]; field_simp [hs.ne']
    linarith
  -- Step 3: `avg (max 0 (1 - u - v)) ≤ 5 * τ + 2 * s`.
  have hneg_le : avg (fun y => max 0 (1 - u y - v y)) ≤ 5 * τ + 2 * s := by
    have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
    have heq : (fun y => max 0 (1 - u y - v y)) =
        fun y => (1 - (u y + v y)) + max 0 (u y + v y - 1) := by
      ext y
      rcases le_total (u y + v y) 1 with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have huv_int : IntegrableOn (fun y => u y + v y) B volume := hint_u.add hint_v
    have h1sub : IntegrableOn (fun y => 1 - (u y + v y)) B volume :=
      (integrable_const 1).sub huv_int
    rw [heq, havg_add h1sub hint_pos,
      havg_sub (integrable_const 1) huv_int, havg_const, havg_add hint_u hint_v]
    have hmu' : p0x - τ ≤ avg u := hmu
    have hmv' : p0x - 2 * τ ≤ avg v := hmv
    linarith
  -- Step 4: `avg ((u + v - 1) ^ 2) ≤ γ / η + 5 * τ + 2 * s`.
  have hd_le : avg (fun y => (u y + v y - 1) ^ 2) ≤ γ / η + 5 * τ + 2 * s := by
    have heq : (fun y => (u y + v y - 1) ^ 2) =
        fun y => max 0 (u y + v y - 1) ^ 2 + max 0 (1 - u y - v y) ^ 2 := by
      ext y
      rcases le_total (u y + v y) 1 with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [heq, havg_add hint_pos2 hint_neg2]
    have hneg2_le : avg (fun y => max 0 (1 - u y - v y) ^ 2) ≤ avg (fun y => max 0 (1 - u y - v y)) :=
      havg_mono hint_neg2 hint_neg fun y => by
        have h1 : max 0 (1 - u y - v y) ≤ 1 := max_le zero_le_one (by linarith [(hu01 y).1, (hv01 y).1])
        nlinarith [le_max_left (0 : ℝ) (1 - u y - v y)]
    linarith
  -- Step 5: `1 - avg ((2 u - 1) ^ 2) ≤ 4 * ((2 / η²) * γ + (2 / η + 1) * (5 * τ + 2 * s))`.
  have he_ge : 1 - 4 * ((2 / η ^ 2) * γ + (2 / η + 1) * (5 * τ + 2 * s)) ≤
      avg (fun y => (2 * u y - 1) ^ 2) := by
    have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
    have hint_e : IntegrableOn (fun y => (2 * u y - 1) ^ 2) B volume :=
      integrableOn_of_bdd hBfin (((measurable_const.mul hu_m).sub measurable_const).pow_const 2)
        (C := 1) fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have h1 : |2 * u y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hu01 y).1], by linarith [(hu01 y).2]⟩
          nlinarith [sq_abs (2 * u y - 1), abs_nonneg (2 * u y - 1)]
    have hpt : ∀ y, 1 - (2 * u y - 1) ^ 2 ≤
        (8 / η ^ 2) * Phi (u y) (v y) p + (4 * (2 / η + 1)) * max 0 (1 - u y - v y) := fun y => by
      have hmin_le := (phi_lower_bounds_alternation (hu01 y) (hv01 y) hp1 hη hp).2
      have hu1u : u y * (1 - u y) ≤ min (u y) (v y) + max 0 (1 - u y - v y) := by
        have hmul_min : u y * v y ≤ min (u y) (v y) := by
          rcases le_total (u y) (v y) with h | h
          · rw [min_eq_left h]; nlinarith [(hu01 y).1, (hv01 y).2]
          · rw [min_eq_right h]; nlinarith [(hu01 y).2, (hv01 y).1]
        have hrem : u y * (1 - u y - v y) ≤ max 0 (1 - u y - v y) := by
          rcases le_total 0 (1 - u y - v y) with h | h
          · rw [max_eq_right h]; nlinarith [(hu01 y).2]
          · rw [max_eq_left h]; nlinarith [(hu01 y).1]
        nlinarith
      have h4 : 1 - (2 * u y - 1) ^ 2 = 4 * (u y * (1 - u y)) := by ring
      have h5 : 4 * (2 / η ^ 2 * Phi (u y) (v y) p + 2 / η * max 0 (1 - u y - v y) + max 0 (1 - u y - v y)) =
          8 / η ^ 2 * Phi (u y) (v y) p + 4 * (2 / η + 1) * max 0 (1 - u y - v y) := by ring
      linarith
    have h1 : avg (fun y => 1 - (2 * u y - 1) ^ 2) ≤
        avg (fun y => (8 / η ^ 2) * Phi (u y) (v y) p + (4 * (2 / η + 1)) * max 0 (1 - u y - v y)) :=
      havg_mono (show IntegrableOn (fun y => 1 - (2 * u y - 1) ^ 2) B volume from
          (integrable_const 1).sub hint_e)
        (show IntegrableOn (fun y => (8 / η ^ 2) * Phi (u y) (v y) p + (4 * (2 / η + 1)) * max 0 (1 - u y - v y)) B volume from
          (hint_Phi.const_mul (8 / η ^ 2)).add (hint_neg.const_mul (4 * (2 / η + 1)))) hpt
    rw [havg_sub (integrable_const 1) hint_e, havg_const,
      havg_add (hint_Phi.const_mul (8 / η ^ 2)) (hint_neg.const_mul (4 * (2 / η + 1))),
      havg_mul, havg_mul] at h1
    have hPhi_b : (8 / η ^ 2) * avg (fun y => Phi (u y) (v y) p) ≤ (8 / η ^ 2) * γ :=
      mul_le_mul_of_nonneg_left hPhi (by positivity)
    have hneg_b : (4 * (2 / η + 1)) * avg (fun y => max 0 (1 - u y - v y)) ≤
        (4 * (2 / η + 1)) * (5 * τ + 2 * s) :=
      mul_le_mul_of_nonneg_left hneg_le (by positivity)
    have hring : 4 * ((2 / η ^ 2) * γ + (2 / η + 1) * (5 * τ + 2 * s)) =
        (8 / η ^ 2) * γ + (4 * (2 / η + 1)) * (5 * τ + 2 * s) := by ring
    linarith
  exact ⟨hd_le, he_ge⟩

lemma ball_avg_le_const {r₀ C : ℝ} (hr₀ : 0 < r₀) {f : ℂ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ C) :
    (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, f y ≤ C := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hle : ∫ y in Metric.ball (0 : ℂ) r₀, f y ≤ C * (Real.pi * r₀ ^ 2) := by
    calc _ ≤ ∫ _ in Metric.ball (0 : ℂ) r₀, C :=
          setIntegral_mono_on
            (integrableOn_of_bdd measure_ball_lt_top.ne hf_m (C := C) fun y => by
              rw [abs_of_nonneg (hf_nn y)]; exact hf_le y)
            (integrable_const C) Metric.isOpen_ball.measurableSet fun y _ => hf_le y
      _ = C * (Real.pi * r₀ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real,
            volume_ball_complex_toReal 0 hr₀]; ring
  calc (1 / (Real.pi * r₀ ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r₀, f y
      ≤ (1 / (Real.pi * r₀ ^ 2)) * (C * (Real.pi * r₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C := by field_simp [Real.pi_ne_zero, hr₀.ne']

set_option maxHeartbeats 600000 in
/-- Finitary edge exclusion on `B_25 × (0, 2π)`:
for every `δ > 0`, `η ∈ (0, 1]`, and colour `col : Fin 3`, there exists `τ > 0` such that
eventually the normalized `(x, θ)`-measure on `B_25 × (0, 2π)` of
`{p₀(x) ≥ 1/2 - τ ∧ p₀(x + i H e^{iθ}) ≥ η}` is at most `δ`. -/
theorem InitialScaleSeq.edge_rule_on_B25 (S : InitialScaleSeq) (col : Fin 3)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ τ > (0 : ℝ), ∀ᶠ n in atTop,
      (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          volume.real {x ∈ Metric.ball (0 : ℂ) (25 * S.H n) |
            1 / 2 - τ ≤ pAvg (S.H n) S.α (S.c n) 0 col x ∧
            η ≤ pAvg (S.H n) S.α (S.c n) 0 col
              (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ := by
  let δ₁ : ℝ := min (δ / 4) (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁_le : δ₁ ≤ δ / 4 := min_le_left _ _
  let δ_dir : ℝ := 2 * Real.pi * δ₁
  have hδ_dir : 0 < δ_dir := by dsimp only [δ_dir]; positivity
  let c_alt : ℝ := δ_dir ^ 5 / 10 ^ 10
  have hc_alt : 0 < c_alt := by dsimp only [c_alt]; positivity
  -- Choose `τ > 0` and `γ > 0` small enough for `ball_alternation_of_small_phi`.
  let Kη : ℝ := 4 * (2 / η + 1)
  have hKη : 0 < Kη := by dsimp only [Kη]; positivity
  let τ : ℝ := min (c_alt / 20) (1 / (40 * Kη))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : 5 * τ < c_alt / 2 := by
    have : τ ≤ c_alt / 20 := min_le_left _ _
    linarith
  have hτ2 : Kη * (5 * τ) ≤ 1 / 8 := by
    have h1 : τ ≤ 1 / (40 * Kη) := min_le_right _ _
    have h2 : Kη * (5 * τ) ≤ Kη * (5 * (1 / (40 * Kη))) :=
      mul_le_mul_of_nonneg_left (by linarith) hKη.le
    have h3 : Kη * (5 * (1 / (40 * Kη))) = 1 / 8 := by field_simp [hKη.ne']; norm_num
    linarith
  let s₀ : ℝ := min (c_alt / 10) (min (1 / (16 * Kη)) 1)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  let γ : ℝ := min (η * s₀ ^ 2) (η ^ 2 / 64)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_s : Real.sqrt (γ / η) ≤ s₀ := by
    rw [Real.sqrt_le_iff]
    refine ⟨hs₀.le, (div_le_iff₀ hη).mpr ?_⟩
    have := min_le_left (η * s₀ ^ 2) (η ^ 2 / 64)
    linarith
  have hγ_div : γ / η ≤ s₀ := by
    have h1 : γ / η ≤ s₀ ^ 2 := (div_le_iff₀ hη).mpr (by linarith [min_le_left (η * s₀ ^ 2) (η ^ 2 / 64)])
    have h2 : s₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith
  have hγ_d : γ / η + 5 * τ + 2 * Real.sqrt (γ / η) < c_alt := by
    have hs_c : s₀ ≤ c_alt / 10 := min_le_left _ _
    linarith
  have hγ_e : 4 * ((2 / η ^ 2) * γ + (2 / η + 1) * (5 * τ + 2 * Real.sqrt (γ / η))) ≤ 1 / 2 := by
    have h1 : 4 * ((2 / η ^ 2) * γ) ≤ 1 / 8 := by
      have hle : γ ≤ η ^ 2 / 64 := min_le_right _ _
      have hmul : 4 * ((2 / η ^ 2) * γ) ≤ 4 * ((2 / η ^ 2) * (η ^ 2 / 64)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)
      have heq : 4 * ((2 / η ^ 2) * (η ^ 2 / 64)) = 1 / 8 := by field_simp [hη.ne']; norm_num
      linarith
    have h2 : Kη * (2 * Real.sqrt (γ / η)) ≤ 1 / 8 := by
      have hs_k : s₀ ≤ 1 / (16 * Kη) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul : Kη * (2 * Real.sqrt (γ / η)) ≤ Kη * (2 * (1 / (16 * Kη))) :=
        mul_le_mul_of_nonneg_left (by linarith) hKη.le
      have heq : Kη * (2 * (1 / (16 * Kη))) = 1 / 8 := by field_simp [hKη.ne']; norm_num
      linarith
    have h3 : 4 * ((2 / η + 1) * (5 * τ + 2 * Real.sqrt (γ / η))) =
        Kη * (5 * τ) + Kη * (2 * Real.sqrt (γ / η)) := by dsimp only [Kη]; ring
    linarith
  refine ⟨τ, hτ, ?_⟩
  -- Wait until `r0 ≥ max 4 (10^12 / δ_dir^5)`, `4 / r0 ≤ τ`, `4 * (r1 / r0) ≤ τ`, and `E[Φ_bar] ≤ γ * (δ / 2)`.
  have hev1 : ∀ᶠ n in atTop, max 4 (max (10 ^ 12 / δ_dir ^ 5) (4 / τ)) ≤ indRadius (S.H n) S.α 0 :=
    S.r0_tendsto.eventually (Filter.eventually_ge_atTop _)
  have hev2 : ∀ᶠ n in atTop, indRadius (S.H n) S.α 1 / indRadius (S.H n) S.α 0 < τ / 4 :=
    S.r1_div_r0_tendsto.eventually (Iio_mem_nhds (by positivity))
  have hev3 : ∀ᶠ n in atTop,
      (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ x in Metric.ball (0 : ℂ) (25 * S.H n),
            ((1 / (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)) *
              ∫ y in Metric.ball (0 : ℂ) (indRadius (S.H n) S.α 0),
                Phi (pAvg (S.H n) S.α (S.c n) 1 col (x + y))
                    (pAvg (S.H n) S.α (S.c n) 1 col (x + y + Complex.exp (Complex.I * (θ : ℂ))))
                    (pAvg (S.H n) S.α (S.c n) 0 col (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
      < γ * (δ / 2) :=
    (S.shifted_eq6_tendsto col).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hev1, hev2, hev3] with n hr0_big hr1r0 hPhi_small
  have hH : 0 < S.H n := by linarith [S.hH_ge n]
  have hH1 : 1 ≤ S.H n := by linarith [S.hH_ge n]
  let r0 := indRadius (S.H n) S.α 0
  let r1 := indRadius (S.H n) S.α 1
  have hr0 : 0 < r0 := Real.rpow_pos_of_pos hH _
  have hr1 : 0 < r1 := Real.rpow_pos_of_pos hH _
  have hr0_ge4 : 4 ≤ r0 := le_trans (le_max_left _ _) hr0_big
  have hr0_alt : 10 ^ 12 / δ_dir ^ 5 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr0_big
  have hr0_inv : 4 / r0 ≤ τ := by
    have h1 : 4 / τ ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr0_big
    rw [div_le_iff₀ hr0]; rw [div_le_iff₀ hτ] at h1; linarith
  let p0 := pAvg (S.H n) S.α (S.c n) 0 col
  let p1 := pAvg (S.H n) S.α (S.c n) 1 col
  have hp0_m : Measurable p0 := pAvg_measurable (S.hc_meas n) 0 col
  have hp1_m : Measurable p1 := pAvg_measurable (S.hc_meas n) 1 col
  have hp0_01 : ∀ z, p0 z ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 0 col
  have hp1_01 : ∀ z, p1 z ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 1 col
  let B25 : Set ℂ := Metric.ball (0 : ℂ) (25 * S.H n)
  let I2pi : Set ℝ := Ioo (0 : ℝ) (2 * Real.pi)
  let Φbar : ℝ → ℂ → ℝ := fun θ x =>
    (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
      Phi (p1 (x + y)) (p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
          (p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
  let eFn : ℂ → ℝ := fun x =>
    (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0, (2 * p1 (x + y) - 1) ^ 2
  let dFn : ℝ → ℂ → ℝ := fun θ x =>
    (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0,
      (p1 (x + y) + p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))) - 1) ^ 2
  -- Key pointwise inclusion: for every `θ ∈ I2pi` and `x ∈ B25`,
  -- if `1/2 - τ ≤ p0 x ∧ η ≤ p0(x + i H e^{iθ})`, then EITHER `γ ≤ Φbar θ x` OR `(1/2 ≤ eFn x ∧ dFn θ x < c_alt)`!
  have hincl : ∀ (θ : ℝ) (x : ℂ),
      1 / 2 - τ ≤ p0 x → η ≤ p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) →
      γ ≤ Φbar θ x ∨ (1 / 2 ≤ eFn x ∧ dFn θ x < c_alt) := by
    intro θ x hpx hpx'
    by_cases hPhi_ge : γ ≤ Φbar θ x
    · exact Or.inl hPhi_ge
    · right
      push Not at hPhi_ge
      have hcol_m : Measurable (colorInd (S.c n) col) := Graham.DiskAvg.colorInd_measurable (S.hc_meas n) col
      have hcol_bd : ∀ z, |colorInd (S.c n) col z| ≤ 1 := fun z => by
        rw [abs_of_nonneg (Graham.DiskAvg.colorInd_mem_Icc (S.c n) col z).1]
        exact (Graham.DiskAvg.colorInd_mem_Icc (S.c n) col z).2
      have hp1_bd : ∀ z, |p1 z| ≤ 1 := fun z => by
        rw [abs_of_nonneg (hp1_01 z).1]; exact (hp1_01 z).2
      have hcomp := diskAvg_comp_sub_le hr1 hr0 hcol_m hcol_bd x
      rw [mul_one] at hcomp
      have hmu_eq : (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0, p1 (x + y) =
          diskAvg r0 p1 x := by
        unfold diskAvg; field_simp [Real.pi_ne_zero, hr0.ne']
      have hmu : p0 x - τ ≤ (1 / (Real.pi * r0 ^ 2)) * ∫ y in Metric.ball (0 : ℂ) r0, p1 (x + y) := by
        rw [hmu_eq]
        have hdiff : |diskAvg r0 p1 x - p0 x| ≤ τ := le_trans hcomp (by linarith)
        linarith [(abs_le.mp hdiff).1]
      have htr := diskAvg_translate_sub_le hr0 hp1_m hp1_bd x (Complex.exp (Complex.I * (θ : ℂ)))
      rw [Complex.norm_exp_I_mul_ofReal, mul_one] at htr
      have hmv_eq : (1 / (Real.pi * r0 ^ 2)) *
            ∫ y in Metric.ball (0 : ℂ) r0, p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))) =
          diskAvg r0 p1 (x + Complex.exp (Complex.I * (θ : ℂ))) := by
        unfold diskAvg
        have hfun : (fun y : ℂ => p1 (x + y + Complex.exp (Complex.I * (θ : ℂ)))) =
            fun y => p1 (x + Complex.exp (Complex.I * (θ : ℂ)) + y) := by ext y; ring_nf
        rw [hfun]; field_simp [Real.pi_ne_zero, hr0.ne']
      have hmv : p0 x - 2 * τ ≤ (1 / (Real.pi * r0 ^ 2)) *
          ∫ y in Metric.ball (0 : ℂ) r0, p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [hmv_eq]
        have hdiff1 : |diskAvg r0 p1 x - p0 x| ≤ τ := le_trans hcomp (by linarith)
        have hdiff2 : |diskAvg r0 p1 (x + Complex.exp (Complex.I * (θ : ℂ))) - diskAvg r0 p1 x| ≤ τ := by
          have hr0_inv' : 4 * (1 / r0) ≤ τ := by linarith [show 4 * (1 / r0) = 4 / r0 by ring]
          exact le_trans htr hr0_inv'
        linarith [(abs_le.mp hdiff1).1, (abs_le.mp hdiff2).1]
      have halt := ball_alternation_of_small_phi hr0 hη hη1 hpx' (hp0_01 _).2 hτ hγ
        (u := fun y => p1 (x + y)) (v := fun y => p1 (x + y + Complex.exp (Complex.I * (θ : ℂ))))
        (hp1_m.comp (measurable_const.add measurable_id))
        (hp1_m.comp ((measurable_const.add measurable_id).add measurable_const))
        (fun y => hp1_01 _) (fun y => hp1_01 _) hpx hmu hmv hPhi_ge.le
      exact ⟨by linarith [halt.2], by linarith [halt.1]⟩
  -- Define the product measure bound via Tonelli/Fubini on `I2pi × B25`!
  let A_bad : ℝ → Set ℂ := fun θ => {x ∈ B25 |
    1 / 2 - τ ≤ p0 x ∧ η ≤ p0 (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))}
  let A_phi : ℝ → Set ℂ := fun θ => {x ∈ B25 | γ ≤ Φbar θ x}
  let A_alt : ℝ → Set ℂ := fun θ => {x ∈ B25 | 1 / 2 ≤ eFn x ∧ dFn θ x < c_alt}
  have hsub_θ : ∀ θ : ℝ, volume.real (A_bad θ) ≤ volume.real (A_phi θ) + volume.real (A_alt θ) := fun θ => by
    have hsub : A_bad θ ⊆ A_phi θ ∪ A_alt θ := fun x ⟨hxB, hx1, hx2⟩ => by
      rcases hincl θ x hx1 hx2 with h | h
      · exact Or.inl ⟨hxB, h⟩
      · exact Or.inr ⟨hxB, h⟩
    calc volume.real (A_bad θ) ≤ volume.real (A_phi θ ∪ A_alt θ) :=
          measureReal_mono hsub (measure_union_lt_top
            (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top)
            (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top)).ne
      _ ≤ volume.real (A_phi θ) + volume.real (A_alt θ) := measureReal_union_le _ _
  -- Bound `∫ θ in I2pi, volume.real (A_phi θ)` by Markov + `hPhi_small`.
  have hPhi_joint_m : Measurable (fun q : ℝ × ℂ => Φbar q.1 q.2) := by
    have hm_inner : Measurable (fun q : (ℝ × ℂ) × ℂ =>
        Phi (p1 (q.1.2 + q.2)) (p1 (q.1.2 + q.2 + Complex.exp (Complex.I * (q.1.1 : ℂ))))
            (p0 (q.1.2 + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (q.1.1 : ℂ))))) := by
      have hexp : Measurable (fun q : (ℝ × ℂ) × ℂ => Complex.exp (Complex.I * (q.1.1 : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)))
      have hx : Measurable (fun q : (ℝ × ℂ) × ℂ => q.1.2) := measurable_snd.comp measurable_fst
      have hy : Measurable (fun q : (ℝ × ℂ) × ℂ => q.2) := measurable_snd
      exact Phi_continuous.measurable.comp
        ((hp1_m.comp (hx.add hy)).prodMk
          ((hp1_m.comp ((hx.add hy).add hexp)).prodMk
            (hp0_m.comp (hx.add (measurable_const.mul hexp)))))
    exact (hm_inner.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball (0 : ℂ) r0))).measurable.const_mul _
  have heFn_m : Measurable eFn := by
    have hm : Measurable (fun q : ℂ × ℂ => (2 * p1 (q.1 + q.2) - 1) ^ 2) :=
      ((measurable_const.mul (hp1_m.comp (measurable_fst.add measurable_snd))).sub measurable_const).pow_const 2
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball (0 : ℂ) r0))).measurable.const_mul _
  have hdFn_joint_m : Measurable (fun q : ℝ × ℂ => dFn q.1 q.2) := by
    have hm : Measurable (fun q : (ℝ × ℂ) × ℂ =>
        (p1 (q.1.2 + q.2) + p1 (q.1.2 + q.2 + Complex.exp (Complex.I * (q.1.1 : ℂ))) - 1) ^ 2) := by
      have hexp : Measurable (fun q : (ℝ × ℂ) × ℂ => Complex.exp (Complex.I * (q.1.1 : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)))
      have hx : Measurable (fun q : (ℝ × ℂ) × ℂ => q.1.2) := measurable_snd.comp measurable_fst
      have hy : Measurable (fun q : (ℝ × ℂ) × ℂ => q.2) := measurable_snd
      exact (((hp1_m.comp (hx.add hy)).add (hp1_m.comp ((hx.add hy).add hexp))).sub measurable_const).pow_const 2
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Metric.ball (0 : ℂ) r0))).measurable.const_mul _
  have hIoo_fin : volume I2pi ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hvol_le : ∀ (S_θ : ℝ → Set ℂ), (∀ θ, S_θ θ ⊆ B25) →
      ∀ θ, volume.real (S_θ θ) ≤ Real.pi * (25 * S.H n) ^ 2 := fun S_θ hsub θ => by
    calc volume.real (S_θ θ) ≤ volume.real B25 := measureReal_mono (hsub θ) measure_ball_lt_top.ne
      _ = Real.pi * (25 * S.H n) ^ 2 := by rw [Measure.real, volume_ball_complex_toReal 0 (by positivity)]
  -- Express `volume.real (A_bad θ)` etc. as integrals of `0/1` indicators so measurability & Fubini are automatic!
  have hind_vol : ∀ (T : Set ℂ), MeasurableSet T → T ⊆ B25 →
      volume.real T = ∫ x in B25, T.indicator (fun _ => (1 : ℝ)) x := fun T hTm hTsub => by
    rw [setIntegral_indicator hTm, Set.inter_eq_right.mpr hTsub, setIntegral_const, smul_eq_mul, mul_one]
  -- Measure of `A_bad θ` is measurable in `θ`!
  have hAbad_joint_m : MeasurableSet {q : ℝ × ℂ |
      q.2 ∈ B25 ∧ 1 / 2 - τ ≤ p0 q.2 ∧
      η ≤ p0 (q.2 + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)))} := by
    have hexp : Measurable (fun q : ℝ × ℂ => Complex.exp (Complex.I * (q.1 : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))
    exact (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
      ((measurableSet_le measurable_const (hp0_m.comp measurable_snd)).inter
        (measurableSet_le measurable_const (hp0_m.comp (measurable_snd.add (measurable_const.mul hexp)))))
  have hAphi_joint_m : MeasurableSet {q : ℝ × ℂ | q.2 ∈ B25 ∧ γ ≤ Φbar q.1 q.2} :=
    (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
      (measurableSet_le measurable_const hPhi_joint_m)
  have hAalt_joint_m : MeasurableSet {q : ℝ × ℂ | q.2 ∈ B25 ∧ 1 / 2 ≤ eFn q.2 ∧ dFn q.1 q.2 < c_alt} :=
    (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
      ((measurableSet_le measurable_const (heFn_m.comp measurable_snd)).inter
        (measurableSet_lt hdFn_joint_m measurable_const))
  have hmeas_vol_bad : Measurable (fun θ => volume.real (A_bad θ)) := by
    have heq : (fun θ => volume.real (A_bad θ)) = fun θ =>
        ∫ x in B25, ({q : ℝ × ℂ | q.2 ∈ B25 ∧ 1 / 2 - τ ≤ p0 q.2 ∧
          η ≤ p0 (q.2 + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)))}.indicator
            (fun _ => (1 : ℝ))) (θ, x) := by
      ext θ
      have hTm : MeasurableSet (A_bad θ) := hAbad_joint_m.preimage (measurable_const.prodMk measurable_id)
      rw [hind_vol (A_bad θ) hTm (fun _ h => h.1)]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
      by_cases hx : x ∈ A_bad θ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (θ, x) ∈ _ from hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (θ, x) ∉ _ from hx)]
    rw [heq]
    exact ((measurable_const.indicator hAbad_joint_m).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict B25)).measurable
  have hmeas_vol_phi : Measurable (fun θ => volume.real (A_phi θ)) := by
    have heq : (fun θ => volume.real (A_phi θ)) = fun θ =>
        ∫ x in B25, ({q : ℝ × ℂ | q.2 ∈ B25 ∧ γ ≤ Φbar q.1 q.2}.indicator (fun _ => (1 : ℝ))) (θ, x) := by
      ext θ
      have hTm : MeasurableSet (A_phi θ) := hAphi_joint_m.preimage (measurable_const.prodMk measurable_id)
      rw [hind_vol (A_phi θ) hTm (fun _ h => h.1)]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
      by_cases hx : x ∈ A_phi θ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (θ, x) ∈ _ from hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (θ, x) ∉ _ from hx)]
    rw [heq]
    exact ((measurable_const.indicator hAphi_joint_m).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict B25)).measurable
  have hmeas_vol_alt : Measurable (fun θ => volume.real (A_alt θ)) := by
    have heq : (fun θ => volume.real (A_alt θ)) = fun θ =>
        ∫ x in B25, ({q : ℝ × ℂ | q.2 ∈ B25 ∧ 1 / 2 ≤ eFn q.2 ∧ dFn q.1 q.2 < c_alt}.indicator
          (fun _ => (1 : ℝ))) (θ, x) := by
      ext θ
      have hTm : MeasurableSet (A_alt θ) := hAalt_joint_m.preimage (measurable_const.prodMk measurable_id)
      rw [hind_vol (A_alt θ) hTm (fun _ h => h.1)]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
      by_cases hx : x ∈ A_alt θ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (θ, x) ∈ _ from hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (θ, x) ∉ _ from hx)]
    rw [heq]
    exact ((measurable_const.indicator hAalt_joint_m).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict B25)).measurable
  have hint_bad := integrableOn_of_bdd (S := I2pi) hIoo_fin hmeas_vol_bad
    (C := Real.pi * (25 * S.H n) ^ 2) fun θ => by
      rw [abs_of_nonneg measureReal_nonneg]; exact hvol_le A_bad (fun _ _ h => h.1) θ
  have hint_phi := integrableOn_of_bdd (S := I2pi) hIoo_fin hmeas_vol_phi
    (C := Real.pi * (25 * S.H n) ^ 2) fun θ => by
      rw [abs_of_nonneg measureReal_nonneg]; exact hvol_le A_phi (fun _ _ h => h.1) θ
  have hint_alt := integrableOn_of_bdd (S := I2pi) hIoo_fin hmeas_vol_alt
    (C := Real.pi * (25 * S.H n) ^ 2) fun θ => by
      rw [abs_of_nonneg measureReal_nonneg]; exact hvol_le A_alt (fun _ _ h => h.1) θ
  -- Bound 1: `∫ θ in I2pi, volume.real (A_phi θ) ≤ (1 / γ) * ∫ θ in I2pi, ∫ x in B25, Φbar θ x`.
  have hΦ_nn : ∀ θ x, 0 ≤ Φbar θ x := fun θ x =>
    mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
      Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)
  have hΦ_le2 : ∀ θ x, Φbar θ x ≤ 2 := fun θ x =>
    ball_avg_le_const hr0
      (Phi_continuous.measurable.comp
        ((hp1_m.comp (measurable_const.add measurable_id)).prodMk
          ((hp1_m.comp ((measurable_const.add measurable_id).add measurable_const)).prodMk
            measurable_const)))
      (fun y => Phi_nonneg (hp1_01 _).1 (hp1_01 _).1 (hp0_01 _).1)
      (fun y => Phi_le_two (hp1_01 _) (hp1_01 _) (hp0_01 _))
  have hΦ_m : ∀ θ : ℝ, Measurable (Φbar θ) := fun θ => by
    have hcomp : Measurable (fun x : ℂ => (θ, x)) := measurable_const.prodMk measurable_id
    exact hPhi_joint_m.comp hcomp
  have hΦ_int_x : ∀ θ : ℝ, IntegrableOn (Φbar θ) B25 volume := fun θ =>
    integrableOn_of_bdd measure_ball_lt_top.ne (hΦ_m θ) (C := 2) fun x => by
      rw [abs_of_nonneg (hΦ_nn θ x)]; exact hΦ_le2 θ x
  have hpart1 : (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
      ∫ θ in I2pi, volume.real (A_phi θ) ≤ δ / 2 := by
    have hpt_mk : ∀ θ ∈ I2pi, γ * volume.real (A_phi θ) ≤ ∫ x in B25, Φbar θ x := fun θ _ =>
      markov_setIntegral Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne
        (hΦ_m θ) (hΦ_nn θ) (hΦ_int_x θ) hγ.le
    have hΦ_int_θ : IntegrableOn (fun θ => ∫ x in B25, Φbar θ x) I2pi volume := by
      have hm : Measurable (fun θ => ∫ x in B25, Φbar θ x) :=
        (hPhi_joint_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict B25)).measurable
      refine integrableOn_of_bdd hIoo_fin hm (C := 2 * (Real.pi * (25 * S.H n) ^ 2)) fun θ => ?_
      have : IsFiniteMeasure (volume.restrict B25) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      rw [abs_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ => hΦ_nn θ x)]
      calc _ ≤ ∫ _ in B25, (2 : ℝ) :=
            setIntegral_mono_on (hΦ_int_x θ) (integrable_const 2) Metric.isOpen_ball.measurableSet
              fun x _ => hΦ_le2 θ x
        _ = 2 * (Real.pi * (25 * S.H n) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              volume_ball_complex_toReal 0 (by positivity)]; ring
    have hI : γ * ∫ θ in I2pi, volume.real (A_phi θ) ≤ ∫ θ in I2pi, ∫ x in B25, Φbar θ x := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_phi.const_mul γ) hΦ_int_θ measurableSet_Ioo hpt_mk
    have hmul : γ * ((1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in I2pi, volume.real (A_phi θ)) ≤ γ * (δ / 2) := by
      calc γ * ((1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
              ∫ θ in I2pi, volume.real (A_phi θ))
          = (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
              (γ * ∫ θ in I2pi, volume.real (A_phi θ)) := by ring
        _ ≤ (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
              ∫ θ in I2pi, ∫ x in B25, Φbar θ x :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ ≤ γ * (δ / 2) := hPhi_small.le
    exact le_of_mul_le_mul_left hmul hγ
  -- Bound 2: `∫ θ in I2pi, volume.real (A_alt θ) ≤ δ_dir * volume.real B25` by Fubini + `anti_alternation_dir_measure_lt`!
  have hpart2 : (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
      ∫ θ in I2pi, volume.real (A_alt θ) ≤ δ₁ := by
    have : IsFiniteMeasure (volume.restrict I2pi) := ⟨by rw [Measure.restrict_apply_univ]; exact hIoo_fin.lt_top⟩
    have : IsFiniteMeasure (volume.restrict B25) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    let Q_alt : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ B25 ∧ 1 / 2 ≤ eFn q.2 ∧ dFn q.1 q.2 < c_alt}
    let indAlt : ℝ × ℂ → ℝ := Q_alt.indicator (fun _ => (1 : ℝ))
    have hindAlt_int : Integrable (Function.uncurry fun θ x => indAlt (θ, x))
        ((volume.restrict I2pi).prod (volume.restrict B25)) :=
      ⟨(measurable_const.indicator hAalt_joint_m).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun q => by
          change ‖indAlt q‖ ≤ 1
          dsimp only [indAlt]; by_cases hq : q ∈ Q_alt <;> simp [hq])⟩
    have heq1 : ∫ θ in I2pi, volume.real (A_alt θ) =
        ∫ θ in I2pi, ∫ x in B25, indAlt (θ, x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      have hTm : MeasurableSet (A_alt θ) := hAalt_joint_m.preimage (measurable_const.prodMk measurable_id)
      rw [hind_vol (A_alt θ) hTm (fun _ h => h.1)]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
      dsimp only [indAlt]
      by_cases hx : x ∈ A_alt θ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (θ, x) ∈ Q_alt from hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (θ, x) ∉ Q_alt from hx)]
    rw [heq1, MeasureTheory.integral_integral_swap hindAlt_int]
    have hx_le : ∀ x ∈ B25, ∫ θ in I2pi, indAlt (θ, x) ≤ δ_dir := fun x hx => by
      by_cases hex : 1 / 2 ≤ eFn x
      · let E_x : Set ℝ := {θ ∈ I2pi | dFn θ x < c_alt}
        have hEx_m : MeasurableSet E_x :=
          measurableSet_Ioo.inter (measurableSet_lt (hdFn_joint_m.comp (measurable_id.prodMk measurable_const)) measurable_const)
        have hcongr : ∫ θ in I2pi, indAlt (θ, x) = ∫ θ in I2pi, E_x.indicator (fun _ => (1 : ℝ)) θ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
          dsimp only [indAlt]
          by_cases hd : dFn θ x < c_alt
          · rw [Set.indicator_of_mem (show (θ, x) ∈ Q_alt from ⟨hx, hex, hd⟩),
                Set.indicator_of_mem (show θ ∈ E_x from ⟨hθ, hd⟩)]
          · rw [Set.indicator_of_notMem (show (θ, x) ∉ Q_alt from fun h => hd h.2.2),
                Set.indicator_of_notMem (show θ ∉ E_x from fun h => hd h.2)]
        rw [hcongr, setIntegral_indicator hEx_m, Set.inter_eq_right.mpr (fun _ h => h.1),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        exact (anti_alternation_dir_measure_lt hr0_ge4 hδ_dir hr0_alt hp1_m hp1_01 x hex).le
      · have hzero : ∀ θ ∈ I2pi, indAlt (θ, x) = (0 : ℝ) := fun θ _ => by
          dsimp only [indAlt]
          exact Set.indicator_of_notMem (f := fun _ => (1 : ℝ))
            (show (θ, x) ∉ Q_alt from fun h => hex h.2.1)
        rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
        exact hδ_dir.le
    have hI_alt : ∫ x in B25, ∫ θ in I2pi, indAlt (θ, x) ≤ δ_dir * (Real.pi * (25 * S.H n) ^ 2) := by
      calc _ ≤ ∫ _ in B25, δ_dir :=
            setIntegral_mono_on hindAlt_int.integral_prod_right (integrable_const δ_dir)
              Metric.isOpen_ball.measurableSet hx_le
        _ = δ_dir * (Real.pi * (25 * S.H n) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              volume_ball_complex_toReal 0 (by positivity)]; ring
    calc (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ x in B25, ∫ θ in I2pi, indAlt (θ, x)
        ≤ (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
            (δ_dir * (Real.pi * (25 * S.H n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hI_alt (by positivity)
      _ = δ₁ := by dsimp only [δ_dir]; field_simp [Real.pi_ne_zero, hH.ne']
  -- Combine Bound 1 + Bound 2!
  have hsum_le : ∫ θ in I2pi, volume.real (A_bad θ) ≤
      (∫ θ in I2pi, volume.real (A_phi θ)) + ∫ θ in I2pi, volume.real (A_alt θ) := by
    rw [← integral_add hint_phi hint_alt]
    exact setIntegral_mono_on hint_bad (hint_phi.add hint_alt) measurableSet_Ioo fun θ _ => hsub_θ θ
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_le
    (show (0 : ℝ) ≤ (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) by positivity)
  linarith [mul_add ((1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)))
    (∫ θ in I2pi, volume.real (A_phi θ)) (∫ θ in I2pi, volume.real (A_alt θ))]

#print axioms InitialScaleSeq.edge_rule_on_B25

/-- Rotating the angle variable by a unit complex number `u` preserves the integral over
`Ioo 0 (2π)` of `θ ↦ F (Complex.exp (Complex.I * θ))`. -/
lemma setIntegral_Ioo_two_pi_mul_unit {F : ℂ → ℝ} {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), F (u * Complex.exp (Complex.I * (θ : ℂ))) =
    ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), F (Complex.exp (Complex.I * (θ : ℂ))) := by
  let φ : ℝ := Complex.arg u
  have hu_eq : u = Complex.exp (Complex.I * (φ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  have hper : Function.Periodic (fun θ : ℝ => F (Complex.exp (Complex.I * (θ : ℂ)))) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hfun : (fun θ : ℝ => F (u * Complex.exp (Complex.I * (θ : ℂ)))) =
      fun θ : ℝ => F (Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))) := by
    ext θ
    rw [hu_eq, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfun, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_comp_add_right (f := fun θ : ℝ => F (Complex.exp (Complex.I * (θ : ℂ)))) φ]
  have hper_eq := hper.intervalIntegral_add_eq (0 + φ) 0
  rw [add_comm (2 * Real.pi) φ]
  simpa using hper_eq

/-- Fullness of `p₀` on `B_15`:
for every `ε > 0`, there exists `η₀ > 0` such that eventually
`volume.real {x ∈ B_15 | ∃ col, p₀(x) < η₀} / (π (15 H)²) < ε`. -/
theorem InitialScaleSeq.fullness_on_B15 (S : InitialScaleSeq) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > (0 : ℝ), ∀ᶠ n in atTop,
      volume.real {x ∈ Metric.ball (0 : ℂ) (15 * S.H n) |
        ∃ col : Fin 3, pAvg (S.H n) S.α (S.c n) 0 col x < η₀} /
        (Real.pi * (15 * S.H n) ^ 2) < ε := by
  -- Choose `δ_edge > 0` so that `198 * (25/15)^2 * δ_edge < ε` (11 edges × 2 dirs × 3 colours × 3 levels = 198).
  let δ_edge : ℝ := ε / 1000
  have hδ_edge : 0 < δ_edge := by dsimp only [δ_edge]; positivity
  -- Build the 3-level ladder `η₃ = 1/100`, `τ₃`, `η₂`, `τ₂`, `η₁`, `τ₁`, `η₀` via `edge_rule_on_B25`!
  let η₃ : ℝ := 1 / 100
  have hη₃_pos : 0 < η₃ := by norm_num
  have hη₃_le1 : η₃ ≤ 1 := by norm_num
  have hex3 : ∀ col : Fin 3, ∃ τ > (0 : ℝ), ∀ᶠ n in atTop,
      (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          volume.real {x ∈ Metric.ball (0 : ℂ) (25 * S.H n) |
            1 / 2 - τ ≤ pAvg (S.H n) S.α (S.c n) 0 col x ∧
            η₃ ≤ pAvg (S.H n) S.α (S.c n) 0 col
              (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge :=
    fun col => S.edge_rule_on_B25 col hδ_edge hη₃_pos hη₃_le1
  choose τ3_fn hτ3_pos hτ3_ev using hex3
  let τ₃ : ℝ := min (τ3_fn 0) (min (τ3_fn 1) (τ3_fn 2))
  have hτ₃_pos : 0 < τ₃ := lt_min (hτ3_pos 0) (lt_min (hτ3_pos 1) (hτ3_pos 2))
  have hτ₃_le : ∀ col : Fin 3, τ₃ ≤ τ3_fn col := fun col => by
    fin_cases col
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  let η₂ : ℝ := min η₃ (2 * τ₃)
  have hη₂_pos : 0 < η₂ := lt_min hη₃_pos (by positivity)
  have hη₂_le1 : η₂ ≤ 1 := le_trans (min_le_left _ _) hη₃_le1
  have hex2 : ∀ col : Fin 3, ∃ τ > (0 : ℝ), ∀ᶠ n in atTop,
      (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          volume.real {x ∈ Metric.ball (0 : ℂ) (25 * S.H n) |
            1 / 2 - τ ≤ pAvg (S.H n) S.α (S.c n) 0 col x ∧
            η₂ ≤ pAvg (S.H n) S.α (S.c n) 0 col
              (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge :=
    fun col => S.edge_rule_on_B25 col hδ_edge hη₂_pos hη₂_le1
  choose τ2_fn hτ2_pos hτ2_ev using hex2
  let τ₂ : ℝ := min τ₃ (min (τ2_fn 0) (min (τ2_fn 1) (τ2_fn 2)))
  have hτ₂_pos : 0 < τ₂ := lt_min hτ₃_pos (lt_min (hτ2_pos 0) (lt_min (hτ2_pos 1) (hτ2_pos 2)))
  have hτ₂_le : ∀ col : Fin 3, τ₂ ≤ τ2_fn col := fun col => by
    fin_cases col
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let η₁ : ℝ := min η₂ (2 * τ₂)
  have hη₁_pos : 0 < η₁ := lt_min hη₂_pos (by positivity)
  have hη₁_le1 : η₁ ≤ 1 := le_trans (min_le_left _ _) hη₂_le1
  have hex1 : ∀ col : Fin 3, ∃ τ > (0 : ℝ), ∀ᶠ n in atTop,
      (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          volume.real {x ∈ Metric.ball (0 : ℂ) (25 * S.H n) |
            1 / 2 - τ ≤ pAvg (S.H n) S.α (S.c n) 0 col x ∧
            η₁ ≤ pAvg (S.H n) S.α (S.c n) 0 col
              (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge :=
    fun col => S.edge_rule_on_B25 col hδ_edge hη₁_pos hη₁_le1
  choose τ1_fn hτ1_pos hτ1_ev using hex1
  let τ₁ : ℝ := min τ₂ (min (τ1_fn 0) (min (τ1_fn 1) (τ1_fn 2)))
  have hτ₁_pos : 0 < τ₁ := lt_min hτ₂_pos (lt_min (hτ1_pos 0) (lt_min (hτ1_pos 1) (hτ1_pos 2)))
  have hτ₁_le : ∀ col : Fin 3, τ₁ ≤ τ1_fn col := fun col => by
    fin_cases col
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let η₀ : ℝ := min η₁ (2 * τ₁)
  have hη₀_pos : 0 < η₀ := lt_min hη₁_pos (by positivity)
  refine ⟨η₀, hη₀_pos, ?_⟩
  -- Combine all 9 `∀ᶠ n` bounds (3 colours × 3 levels)!
  have hev_all : ∀ᶠ n in atTop,
      (∀ col : Fin 3,
        (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
            volume.real {x ∈ Metric.ball (0 : ℂ) (25 * S.H n) |
              1 / 2 - τ3_fn col ≤ pAvg (S.H n) S.α (S.c n) 0 col x ∧
              η₃ ≤ pAvg (S.H n) S.α (S.c n) 0 col
                (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge) ∧
      (∀ col : Fin 3,
        (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
            volume.real {x ∈ Metric.ball (0 : ℂ) (25 * S.H n) |
              1 / 2 - τ2_fn col ≤ pAvg (S.H n) S.α (S.c n) 0 col x ∧
              η₂ ≤ pAvg (S.H n) S.α (S.c n) 0 col
                (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge) ∧
      (∀ col : Fin 3,
        (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
            volume.real {x ∈ Metric.ball (0 : ℂ) (25 * S.H n) |
              1 / 2 - τ1_fn col ≤ pAvg (S.H n) S.α (S.c n) 0 col x ∧
              η₁ ≤ pAvg (S.H n) S.α (S.c n) 0 col
                (x + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge) := by
    filter_upwards [eventually_all.mpr hτ3_ev, eventually_all.mpr hτ2_ev, eventually_all.mpr hτ1_ev]
      with n h3 h2 h1 using ⟨h3, h2, h1⟩
  filter_upwards [hev_all] with n ⟨hb3, hb2, hb1⟩
  have hH : 0 < S.H n := by linarith [S.hH_ge n]
  have hH1 : 1 ≤ S.H n := by linarith [S.hH_ge n]
  let p0 : Fin 3 → ℂ → ℝ := fun col => pAvg (S.H n) S.α (S.c n) 0 col
  let B15 : Set ℂ := Metric.ball (0 : ℂ) (15 * S.H n)
  let B25 : Set ℂ := Metric.ball (0 : ℂ) (25 * S.H n)
  let I2pi : Set ℝ := Ioo (0 : ℝ) (2 * Real.pi)
  have hIoo_fin : volume I2pi ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  -- For any fixed `θ ∈ I2pi` and `x ∈ B15`, place the rotated `H`-spindle `V_i = x + H * e^{iθ} * v_i`.
  -- Every vertex `V_i` satisfies `‖V_i - x‖ ≤ 2 H`, so `V_i ∈ B25`!
  -- And for every oriented edge `(u, v)` (with `‖v_v - v_u‖ = 1`), `V_v - V_u = i H * e^{iθ} * (-i * (v_v - v_u))`,
  -- where `-i * (v_v - v_u)` has norm `1`!
  have hbad_edge_bound : ∀ (u v : Fin 7) (hunit : ‖Graham.Spindle.vertices v - Graham.Spindle.vertices u‖ = 1)
      (col : Fin 3) (τ η : ℝ)
      (hbd : (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in I2pi, volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge),
      (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in I2pi, volume.real {x ∈ B15 |
          1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices u) ∧
          η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices v)} ≤
        (25 / 15 : ℝ) ^ 2 * δ_edge := by
    intro u v hunit col τ η hbd
    let dir : ℂ := -Complex.I * (Graham.Spindle.vertices v - Graham.Spindle.vertices u)
    have hdir_norm : ‖dir‖ = 1 := by
      dsimp only [dir]; rw [norm_mul, norm_neg, Complex.norm_I, hunit, one_mul]
    have hpt_θ : ∀ θ : ℝ,
        volume.real {x ∈ B15 |
          1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices u) ∧
          η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices v)} ≤
        volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * (dir * Complex.exp (Complex.I * (θ : ℂ))))} := by
      intro θ
      let shift : ℂ := (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices u
      have hshift_norm : ‖shift‖ ≤ 2 * S.H n := by
        dsimp only [shift]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        nlinarith [spindle_vertex_norm_le u]
      have hdiff_eq : ∀ x : ℂ,
          x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices v =
          (x + shift) + Complex.I * (S.H n : ℂ) * (dir * Complex.exp (Complex.I * (θ : ℂ))) := fun x => by
        dsimp only [shift, dir]
        have hi2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        calc x + ↑(S.H n) * Complex.exp (Complex.I * ↑θ) * Graham.Spindle.vertices v
            = x + ↑(S.H n) * Complex.exp (Complex.I * ↑θ) * Graham.Spindle.vertices u +
              (Complex.I * (-Complex.I)) * (↑(S.H n) * Complex.exp (Complex.I * ↑θ) *
                (Graham.Spindle.vertices v - Graham.Spindle.vertices u)) := by rw [hi2, one_mul]; ring
          _ = _ := by ring
      let Sx : Set ℂ := {x ∈ B15 |
          1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices u) ∧
          η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices v)}
      let Sz : Set ℂ := {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * (dir * Complex.exp (Complex.I * (θ : ℂ))))}
      have himg_sub : (fun x => x + shift) '' Sx ⊆ Sz := by
        rintro z ⟨x, ⟨hxB, hx1, hx2⟩, rfl⟩
        refine ⟨?_, hx1, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right] at hxB ⊢
          calc ‖x + shift‖ ≤ ‖x‖ + ‖shift‖ := norm_add_le _ _
            _ < 15 * S.H n + 2 * S.H n := by linarith
            _ ≤ 25 * S.H n := by linarith
        · rwa [← hdiff_eq x]
      have hvol_shift : volume.real ((fun x => x + shift) '' Sx) = volume.real Sx := by
        rw [Measure.real, Measure.real]
        congr 1
        have hmp := measurePreserving_add_right (volume : Measure ℂ) shift
        rw [← hmp.measure_preimage_emb (measurableEmbedding_addRight shift),
          Set.preimage_image_eq _ (add_left_injective shift)]
      rw [← hvol_shift]
      exact measureReal_mono himg_sub
        (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top).ne
    -- Integrate `hpt_θ` over `θ ∈ I2pi` and rotate `dir * exp(i θ)` away via `setIntegral_Ioo_two_pi_mul_unit`!
    have hvol_meas_fn : ∀ (w₁ w₂ : ℂ), Measurable (fun θ : ℝ =>
        volume.real {x ∈ B15 |
          1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * w₁) ∧
          η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * w₂)}) := by
      intro w₁ w₂
      let Q : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ B15 ∧
          1 / 2 - τ ≤ p0 col (q.2 + (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)) * w₁) ∧
          η ≤ p0 col (q.2 + (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)) * w₂)}
      have hQm : MeasurableSet Q := by
        have hp0_m : Measurable (p0 col) := pAvg_measurable (S.hc_meas n) 0 col
        have hexp : Measurable (fun q : ℝ × ℂ => Complex.exp (Complex.I * (q.1 : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))
        exact (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
          ((measurableSet_le measurable_const (hp0_m.comp (measurable_snd.add ((measurable_const.mul hexp).mul measurable_const)))).inter
           (measurableSet_le measurable_const (hp0_m.comp (measurable_snd.add ((measurable_const.mul hexp).mul measurable_const)))))
      have heq : (fun θ : ℝ => volume.real {x ∈ B15 |
          1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * w₁) ∧
          η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * w₂)}) =
          fun θ => ∫ x in B15, Q.indicator (fun _ => (1 : ℝ)) (θ, x) := by
        ext θ
        let T : Set ℂ := {x ∈ B15 |
          1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * w₁) ∧
          η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * w₂)}
        have hTm : MeasurableSet T := hQm.preimage (measurable_const.prodMk measurable_id)
        have h1 : volume.real T = ∫ x in B15, T.indicator (fun _ => (1 : ℝ)) x := by
          rw [setIntegral_indicator hTm, Set.inter_eq_right.mpr (fun _ h => h.1),
            setIntegral_const, smul_eq_mul, mul_one]
        rw [h1]
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
        by_cases hx : x ∈ T
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (θ, x) ∈ Q from hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (θ, x) ∉ Q from hx)]
      rw [heq]
      exact ((measurable_const.indicator hQm).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict B15)).measurable
    have hvol_meas_B25 : ∀ (w : ℂ), Measurable (fun θ : ℝ =>
        volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * (w * Complex.exp (Complex.I * (θ : ℂ))))}) := by
      intro w
      let Q : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ B25 ∧ 1 / 2 - τ ≤ p0 col q.2 ∧
          η ≤ p0 col (q.2 + Complex.I * (S.H n : ℂ) * (w * Complex.exp (Complex.I * (q.1 : ℂ))))}
      have hQm : MeasurableSet Q := by
        have hp0_m : Measurable (p0 col) := pAvg_measurable (S.hc_meas n) 0 col
        have hexp : Measurable (fun q : ℝ × ℂ => Complex.exp (Complex.I * (q.1 : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))
        exact (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
          ((measurableSet_le measurable_const (hp0_m.comp measurable_snd)).inter
           (measurableSet_le measurable_const (hp0_m.comp (measurable_snd.add (measurable_const.mul (measurable_const.mul hexp))))))
      have heq : (fun θ : ℝ => volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * (w * Complex.exp (Complex.I * (θ : ℂ))))}) =
          fun θ => ∫ z in B25, Q.indicator (fun _ => (1 : ℝ)) (θ, z) := by
        ext θ
        let T : Set ℂ := {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * (w * Complex.exp (Complex.I * (θ : ℂ))))}
        have hTm : MeasurableSet T := hQm.preimage (measurable_const.prodMk measurable_id)
        have h1 : volume.real T = ∫ z in B25, T.indicator (fun _ => (1 : ℝ)) z := by
          rw [setIntegral_indicator hTm, Set.inter_eq_right.mpr (fun _ h => h.1),
            setIntegral_const, smul_eq_mul, mul_one]
        rw [h1]
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_
        by_cases hz : z ∈ T
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (θ, z) ∈ Q from hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show (θ, z) ∉ Q from hz)]
      rw [heq]
      exact ((measurable_const.indicator hQm).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict B25)).measurable
    have hI_le : ∫ θ in I2pi, volume.real {x ∈ B15 |
          1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices u) ∧
          η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices v)} ≤
        ∫ θ in I2pi, volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} := by
      have h1 : ∫ θ in I2pi, volume.real {x ∈ B15 |
            1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices u) ∧
            η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices v)} ≤
          ∫ θ in I2pi, volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
            η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * (dir * Complex.exp (Complex.I * (θ : ℂ))))} :=
        setIntegral_mono_on
          (integrableOn_of_bdd hIoo_fin (hvol_meas_fn _ _) (C := Real.pi * (15 * S.H n) ^ 2) fun θ => by
            rw [abs_of_nonneg measureReal_nonneg]
            calc _ ≤ volume.real B15 := measureReal_mono (fun _ h => h.1) measure_ball_lt_top.ne
              _ = Real.pi * (15 * S.H n) ^ 2 := by rw [Measure.real, volume_ball_complex_toReal 0 (by positivity)])
          (integrableOn_of_bdd hIoo_fin (hvol_meas_B25 dir) (C := Real.pi * (25 * S.H n) ^ 2) fun θ => by
            rw [abs_of_nonneg measureReal_nonneg]
            calc _ ≤ volume.real B25 := measureReal_mono (fun _ h => h.1) measure_ball_lt_top.ne
              _ = Real.pi * (25 * S.H n) ^ 2 := by rw [Measure.real, volume_ball_complex_toReal 0 (by positivity)])
          measurableSet_Ioo fun θ _ => hpt_θ θ
      have hrot := setIntegral_Ioo_two_pi_mul_unit
        (F := fun w : ℂ => volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
          η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * w)}) hdir_norm
      linarith
    have hmul := mul_le_mul_of_nonneg_left hI_le
      (show (0 : ℝ) ≤ (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) by positivity)
    set I_B25 : ℝ := ∫ θ in I2pi, volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
      η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))}
    calc (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) * _
        ≤ (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) * I_B25 := hmul
      _ = (25 / 15 : ℝ) ^ 2 * ((1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) * I_B25) := by
          field_simp [Real.pi_ne_zero, hH.ne']
      _ ≤ (25 / 15 : ℝ) ^ 2 * δ_edge := mul_le_mul_of_nonneg_left hbd (by positivity)
  -- Now cover `{x ∈ B15 | ∃ col, p0 col x < η₀}` at EVERY `θ ∈ I2pi` by the 198 bad edge events
  -- via `spindle_four_step_ladder`!
  let Bad0 : Set ℂ := {x ∈ B15 | ∃ col : Fin 3, p0 col x < η₀}
  let EdgeBad (e : Fin 7 × Fin 7) (rev : Bool) (col : Fin 3) (lvl : Fin 3) (θ : ℝ) : Set ℂ :=
    let u := if rev then e.2 else e.1
    let v := if rev then e.1 else e.2
    let τ := if lvl = 0 then τ₁ else if lvl = 1 then τ₂ else τ₃
    let η := if lvl = 0 then η₁ else if lvl = 1 then η₂ else η₃
    {x ∈ B15 |
      1 / 2 - τ ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices u) ∧
      η ≤ p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices v)}
  have hcover_θ : ∀ θ : ℝ,
      volume.real Bad0 ≤
      ∑ e ∈ Graham.Spindle.edges.toFinset, ∑ rev : Bool, ∑ col : Fin 3, ∑ lvl : Fin 3,
        volume.real (EdgeBad e rev col lvl θ) := by
    intro θ
    have hsub : Bad0 ⊆ ⋃ e ∈ Graham.Spindle.edges.toFinset, ⋃ rev : Bool, ⋃ col : Fin 3, ⋃ lvl : Fin 3,
        EdgeBad e rev col lvl θ := by
      intro x ⟨hxB, col₀, hlt₀⟩
      by_contra hnone
      simp only [Set.mem_iUnion, not_exists] at hnone
      let pv : Fin 7 → Fin 3 → ℝ := fun i col =>
        p0 col (x + (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices i)
      have hrule : ∀ (lvl : Fin 3) (e : Fin 7 × Fin 7), e ∈ Graham.Spindle.edges → ∀ col : Fin 3,
          let τ := if lvl = 0 then τ₁ else if lvl = 1 then τ₂ else τ₃
          let η := if lvl = 0 then η₁ else if lvl = 1 then η₂ else η₃
          (1 / 2 - τ ≤ pv e.1 col → pv e.2 col < η) ∧ (1 / 2 - τ ≤ pv e.2 col → pv e.1 col < η) := by
        intro lvl e he col
        have h1 := hnone e (List.mem_toFinset.mpr he) false col lvl
        have h2 := hnone e (List.mem_toFinset.mpr he) true col lvl
        simp only [EdgeBad, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_le] at h1 h2
        exact ⟨h1 hxB, h2 hxB⟩
      have hfull := spindle_four_step_ladder
        (min_le_left _ _ : τ₁ ≤ τ₂) (min_le_left _ _ : τ₂ ≤ τ₃)
        (min_le_right _ _ : η₀ ≤ 2 * τ₁) (min_le_right _ _ : η₁ ≤ 2 * τ₂) (min_le_right _ _ : η₂ ≤ 2 * τ₃)
        (by norm_num [η₃] : η₃ < 1 / 3)
        pv (fun i col => (pAvg_mem_Icc hH1 (S.hc_meas n) 0 col _).1)
        (fun i => sum_pAvg hH1 (S.hc_meas n) 0 _)
        (fun e he col => hrule 0 e he col)
        (fun e he col => hrule 1 e he col)
        (fun e he col => hrule 2 e he col)
      have hv0 : Graham.Spindle.vertices 0 = 0 := rfl
      have hge := hfull col₀
      dsimp only [pv] at hge
      rw [hv0, mul_zero, add_zero] at hge
      linarith
    -- Apply `measureReal_biUnion_finset_le` iteratively!
    have hU : volume.real Bad0 ≤
        volume.real (⋃ e ∈ Graham.Spindle.edges.toFinset, ⋃ rev : Bool, ⋃ col : Fin 3, ⋃ lvl : Fin 3,
          EdgeBad e rev col lvl θ) := by
      refine measureReal_mono hsub ?_
      refine (lt_of_le_of_lt (measure_mono (t := B15) ?_) measure_ball_lt_top).ne
      exact Set.iUnion₂_subset fun _ _ => Set.iUnion_subset fun _ =>
        Set.iUnion_subset fun _ => Set.iUnion_subset fun _ _ h => h.1
    refine le_trans hU ?_
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (measureReal_iUnion_fintype_le _) ?_
    refine Finset.sum_le_sum fun rev _ => ?_
    refine le_trans (measureReal_iUnion_fintype_le _) ?_
    refine Finset.sum_le_sum fun col _ => ?_
    exact measureReal_iUnion_fintype_le _
  -- Integrate `hcover_θ` over `θ ∈ I2pi` and divide by `2π * π * (15 H)²`!
  have hEdgeBad_int : ∀ (e : Fin 7 × Fin 7) (rev : Bool) (col : Fin 3) (lvl : Fin 3),
      IntegrableOn (fun θ => volume.real (EdgeBad e rev col lvl θ)) I2pi volume := by
    intro e rev col lvl
    let u := if rev then e.2 else e.1
    let v := if rev then e.1 else e.2
    let τ := if lvl = 0 then τ₁ else if lvl = 1 then τ₂ else τ₃
    let η := if lvl = 0 then η₁ else if lvl = 1 then η₂ else η₃
    let Q : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ B15 ∧
      1 / 2 - τ ≤ p0 col (q.2 + (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)) * Graham.Spindle.vertices u) ∧
      η ≤ p0 col (q.2 + (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)) * Graham.Spindle.vertices v)}
    have hQm : MeasurableSet Q := by
      have hp0_m : Measurable (p0 col) := pAvg_measurable (S.hc_meas n) 0 col
      have hexp : Measurable (fun q : ℝ × ℂ => Complex.exp (Complex.I * (q.1 : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))
      exact (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
        ((measurableSet_le measurable_const (hp0_m.comp (measurable_snd.add ((measurable_const.mul hexp).mul measurable_const)))).inter
         (measurableSet_le measurable_const (hp0_m.comp (measurable_snd.add ((measurable_const.mul hexp).mul measurable_const)))))
    have hm : Measurable (fun θ => volume.real (EdgeBad e rev col lvl θ)) := by
      have heq : (fun θ => volume.real (EdgeBad e rev col lvl θ)) =
          fun θ => ∫ x in B15, Q.indicator (fun _ => (1 : ℝ)) (θ, x) := by
        ext θ
        have hTm : MeasurableSet (EdgeBad e rev col lvl θ) :=
          hQm.preimage (measurable_const.prodMk measurable_id)
        have h1 : volume.real (EdgeBad e rev col lvl θ) =
            ∫ x in B15, (EdgeBad e rev col lvl θ).indicator (fun _ => (1 : ℝ)) x := by
          rw [setIntegral_indicator hTm, Set.inter_eq_right.mpr (fun _ h => h.1),
            setIntegral_const, smul_eq_mul, mul_one]
        rw [h1]
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
        by_cases hx : x ∈ EdgeBad e rev col lvl θ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (θ, x) ∈ Q from hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (θ, x) ∉ Q from hx)]
      rw [heq]
      exact ((measurable_const.indicator hQm).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict B15)).measurable
    refine integrableOn_of_bdd hIoo_fin hm (C := Real.pi * (15 * S.H n) ^ 2) fun θ => by
      rw [abs_of_nonneg measureReal_nonneg]
      calc _ ≤ volume.real B15 := measureReal_mono (fun _ h => h.1) measure_ball_lt_top.ne
        _ = Real.pi * (15 * S.H n) ^ 2 := by rw [Measure.real, volume_ball_complex_toReal 0 (by positivity)]
  have hEdgeBad_bd : ∀ e ∈ Graham.Spindle.edges.toFinset, ∀ (rev : Bool) (col : Fin 3) (lvl : Fin 3),
      (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in I2pi, volume.real (EdgeBad e rev col lvl θ) ≤ (25 / 15 : ℝ) ^ 2 * δ_edge := by
    intro e he rev col lvl
    have he' : e ∈ Graham.Spindle.edges := List.mem_toFinset.mp he
    have hunit : ‖Graham.Spindle.vertices (if rev then e.1 else e.2) -
        Graham.Spindle.vertices (if rev then e.2 else e.1)‖ = 1 := by
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [norm_sub_rev]; exact Graham.Spindle.unit e he'
      · simp only [↓reduceIte]
        exact Graham.Spindle.unit e he'
    have hmono : ∀ (τ' τ η : ℝ), τ ≤ τ' →
        (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in I2pi, volume.real {z ∈ B25 | 1 / 2 - τ' ≤ p0 col z ∧
            η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge →
        (1 / (Real.pi * (25 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
          ∫ θ in I2pi, volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
            η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤ δ_edge := by
      intro τ' τ η hτle hbd'
      have hpt : ∀ θ ∈ I2pi,
          volume.real {z ∈ B25 | 1 / 2 - τ ≤ p0 col z ∧
            η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} ≤
          volume.real {z ∈ B25 | 1 / 2 - τ' ≤ p0 col z ∧
            η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))} := fun θ _ =>
        measureReal_mono (fun z ⟨hzB, hz1, hz2⟩ => ⟨hzB, by linarith, hz2⟩)
          (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top).ne
      have hmeas_b : ∀ t₀ : ℝ, IntegrableOn (fun θ : ℝ =>
          volume.real {z ∈ B25 | 1 / 2 - t₀ ≤ p0 col z ∧
            η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))}) I2pi (volume : Measure ℝ) := by
        intro t₀
        let Q : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ B25 ∧ 1 / 2 - t₀ ≤ p0 col q.2 ∧
          η ≤ p0 col (q.2 + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ)))}
        have hQm : MeasurableSet Q := by
          have hp0_m : Measurable (p0 col) := pAvg_measurable (S.hc_meas n) 0 col
          have hexp : Measurable (fun q : ℝ × ℂ => Complex.exp (Complex.I * (q.1 : ℂ))) :=
            Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))
          exact (Metric.isOpen_ball.measurableSet.preimage measurable_snd).inter
            ((measurableSet_le measurable_const (hp0_m.comp measurable_snd)).inter
             (measurableSet_le measurable_const (hp0_m.comp (measurable_snd.add (measurable_const.mul hexp)))))
        have hm : Measurable (fun θ : ℝ => volume.real {z ∈ B25 | 1 / 2 - t₀ ≤ p0 col z ∧
            η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))}) := by
          have heq : (fun θ : ℝ => volume.real {z ∈ B25 | 1 / 2 - t₀ ≤ p0 col z ∧
              η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))}) =
              fun θ : ℝ => ∫ z in B25, Q.indicator (fun _ => (1 : ℝ)) (θ, z) := by
            ext θ
            let T := {z ∈ B25 | 1 / 2 - t₀ ≤ p0 col z ∧
              η ≤ p0 col (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))}
            have hTm : MeasurableSet T := hQm.preimage (measurable_const.prodMk measurable_id)
            rw [show volume.real T = ∫ z in B25, T.indicator (fun _ => (1 : ℝ)) z by
              rw [setIntegral_indicator hTm, Set.inter_eq_right.mpr (fun _ h => h.1),
                setIntegral_const, smul_eq_mul, mul_one]]
            refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_
            by_cases hz : z ∈ T
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (θ, z) ∈ Q from hz)]
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show (θ, z) ∉ Q from hz)]
          rw [heq]
          exact ((measurable_const.indicator hQm).stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict B25)).measurable
        refine integrableOn_of_bdd hIoo_fin hm (C := Real.pi * (25 * S.H n) ^ 2) fun θ => by
          rw [abs_of_nonneg measureReal_nonneg]
          calc _ ≤ volume.real B25 := measureReal_mono (fun _ h => h.1) measure_ball_lt_top.ne
            _ = Real.pi * (25 * S.H n) ^ 2 := by rw [Measure.real, volume_ball_complex_toReal 0 (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hmeas_b τ) (hmeas_b τ') measurableSet_Ioo hpt) (by positivity)) hbd'
    fin_cases lvl
    · exact hbad_edge_bound _ _ hunit col τ₁ η₁ (hmono (τ1_fn col) τ₁ η₁ (hτ₁_le col) (hb1 col))
    · exact hbad_edge_bound _ _ hunit col τ₂ η₂ (hmono (τ2_fn col) τ₂ η₂ (hτ₂_le col) (hb2 col))
    · exact hbad_edge_bound _ _ hunit col τ₃ η₃ (hmono (τ3_fn col) τ₃ η₃ (hτ₃_le col) (hb3 col))
  have : IsFiniteMeasure (volume.restrict I2pi) := ⟨by rw [Measure.restrict_apply_univ]; exact hIoo_fin.lt_top⟩
  have hsum_int :
      ∫ θ in I2pi, (∑ e ∈ Graham.Spindle.edges.toFinset, ∑ rev : Bool, ∑ col : Fin 3, ∑ lvl : Fin 3,
        volume.real (EdgeBad e rev col lvl θ)) =
      ∑ e ∈ Graham.Spindle.edges.toFinset, ∑ rev : Bool, ∑ col : Fin 3, ∑ lvl : Fin 3,
        ∫ θ in I2pi, volume.real (EdgeBad e rev col lvl θ) := by
    rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun rev _ =>
      integrable_finsetSum _ fun col _ => integrable_finsetSum _ fun lvl _ => hEdgeBad_int e rev col lvl]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finsetSum _ fun rev _ => integrable_finsetSum _ fun col _ =>
      integrable_finsetSum _ fun lvl _ => hEdgeBad_int e rev col lvl]
    refine Finset.sum_congr rfl fun rev _ => ?_
    rw [integral_finsetSum _ fun col _ => integrable_finsetSum _ fun lvl _ => hEdgeBad_int e rev col lvl]
    refine Finset.sum_congr rfl fun col _ => ?_
    exact integral_finsetSum _ fun lvl _ => hEdgeBad_int e rev col lvl
  have hI_cover : (2 * Real.pi) * volume.real Bad0 ≤
      ∑ e ∈ Graham.Spindle.edges.toFinset, ∑ rev : Bool, ∑ col : Fin 3, ∑ lvl : Fin 3,
        ∫ θ in I2pi, volume.real (EdgeBad e rev col lvl θ) := by
    rw [← hsum_int]
    calc (2 * Real.pi) * volume.real Bad0 = ∫ _ in I2pi, volume.real Bad0 := by
          rw [setIntegral_const, smul_eq_mul]
          have hvol_I2pi : volume.real I2pi = 2 * Real.pi := by
            dsimp only [I2pi]
            rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
          rw [hvol_I2pi]
      _ ≤ _ := setIntegral_mono_on (integrable_const _)
          (integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun rev _ =>
            integrable_finsetSum _ fun col _ => integrable_finsetSum _ fun lvl _ => hEdgeBad_int e rev col lvl)
          measurableSet_Ioo fun θ _ => hcover_θ θ
  have hcard_edges : Graham.Spindle.edges.toFinset.card ≤ 11 := by decide
  have hfinal : volume.real Bad0 / (Real.pi * (15 * S.H n) ^ 2) ≤
      198 * ((25 / 15 : ℝ) ^ 2 * δ_edge) := by
    have hlhs : volume.real Bad0 / (Real.pi * (15 * S.H n) ^ 2) =
        (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) * ((2 * Real.pi) * volume.real Bad0) := by
      field_simp [Real.pi_ne_zero, hH.ne']
    rw [hlhs]
    calc (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) * ((2 * Real.pi) * volume.real Bad0)
        ≤ (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
            (∑ e ∈ Graham.Spindle.edges.toFinset, ∑ rev : Bool, ∑ col : Fin 3, ∑ lvl : Fin 3,
              ∫ θ in I2pi, volume.real (EdgeBad e rev col lvl θ)) :=
          mul_le_mul_of_nonneg_left hI_cover (by positivity)
      _ = ∑ e ∈ Graham.Spindle.edges.toFinset, ∑ rev : Bool, ∑ col : Fin 3, ∑ lvl : Fin 3,
            (1 / (Real.pi * (15 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
              ∫ θ in I2pi, volume.real (EdgeBad e rev col lvl θ) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ _e ∈ Graham.Spindle.edges.toFinset, ∑ _rev : Bool, ∑ _col : Fin 3, ∑ _lvl : Fin 3,
            ((25 / 15 : ℝ) ^ 2 * δ_edge) :=
          Finset.sum_le_sum fun e he => Finset.sum_le_sum fun rev _ =>
            Finset.sum_le_sum fun col _ => Finset.sum_le_sum fun lvl _ => hEdgeBad_bd e he rev col lvl
      _ = (Graham.Spindle.edges.toFinset.card : ℝ) * (2 * (3 * (3 * ((25 / 15 : ℝ) ^ 2 * δ_edge)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 11 * (2 * (3 * (3 * ((25 / 15 : ℝ) ^ 2 * δ_edge)))) := by
          have hc : (Graham.Spindle.edges.toFinset.card : ℝ) ≤ 11 := by exact_mod_cast hcard_edges
          nlinarith [show 0 ≤ (25 / 15 : ℝ) ^ 2 * δ_edge by positivity]
      _ = 198 * ((25 / 15 : ℝ) ^ 2 * δ_edge) := by ring
  have h198 : 198 * ((25 / 15 : ℝ) ^ 2 * δ_edge) < ε := by
    dsimp only [δ_edge]; linarith
  exact lt_of_le_of_lt hfinal h198

#print axioms InitialScaleSeq.fullness_on_B15

/-! ### 4. Base case `q₀`, seven-step spindle induction, and polynomial-scale contradiction -/

/-- `lK k` is `k`-Lipschitz. -/
lemma abs_lK_sub_le (k : ℕ) (a b : ℝ) : |lK k a - lK k b| ≤ (k : ℝ) * |a - b| := by
  have hclamp : ∀ u v : ℝ, |clamp u - clamp v| ≤ |u - v| := fun u v => by
    unfold clamp
    have h1 : |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |min 1 u - min 1 v| := by
      rw [max_comm 0 (min 1 u), max_comm 0 (min 1 v)]
      exact abs_max_sub_max_le_abs (min 1 u) (min 1 v) 0
    have h2 : |min 1 u - min 1 v| ≤ |u - v| := by
      rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
      · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hu, min_eq_right hv]
    linarith
  calc |lK k a - lK k b| ≤ |((k : ℝ) * a - 3) - ((k : ℝ) * b - 3)| := hclamp _ _
    _ = |(k : ℝ) * (a - b)| := by ring_nf
    _ = (k : ℝ) * |a - b| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

/-- `lK k z = 1` whenever `4 ≤ k * z`. -/
lemma lK_eq_one_of_ge {k : ℕ} {z : ℝ} (h : 4 ≤ (k : ℝ) * z) : lK k z = 1 := by
  unfold lK clamp
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- Finitary induction hypothesis at level `i ∈ {0, ..., 7}` on `B_{15 - 2i}`. -/
def InitialScaleSeq.StepProp (S : InitialScaleSeq) (i : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, 10 ≤ K₀ ∧ ∀ k ≥ K₀, ∀ᶠ n in atTop,
    volume.real {x ∈ Metric.ball (0 : ℂ) ((15 - 2 * (i : ℝ)) * S.H n) |
      ∃ col : Fin 3, qAvg (S.H n) S.α (S.c n) i k col x < 3 / 7 - ε} /
      (Real.pi * ((15 - 2 * (i : ℝ)) * S.H n) ^ 2) < ε

/-- Base case `i = 0`: `q₀` is arbitrarily close to `1` (hence `≥ 3/7 - ε`) off a small set in `B_15`. -/
theorem InitialScaleSeq.stepProp_zero (S : InitialScaleSeq) : S.StepProp 0 := by
  intro ε hε
  let ε₁ : ℝ := min (ε / 6) (1 / 10)
  have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; positivity
  obtain ⟨η₀, hη₀, hfull⟩ := S.fullness_on_B15 hε₁
  let K₀ : ℕ := max 10 (Nat.ceil (4 / η₀))
  refine ⟨K₀, le_max_left _ _, fun k hk => ?_⟩
  have hk_ge : 4 / η₀ ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 10 _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 10 ≤ k := le_trans (le_max_left _ _) hk
    exact_mod_cast (by omega : 0 < k)
  -- For each `col`, the `p₀` shift-invariance error on `B_30` tends to `0`.
  have hshift_all : ∀ᶠ n in atTop, ∀ col : Fin 3,
      (1 / (Real.pi * (30 * S.H n) ^ 2)) * (1 / (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)) *
        ∫ y in Metric.ball (0 : ℂ) (indRadius (S.H n) S.α 0),
          ∫ x in Metric.ball (0 : ℂ) (30 * S.H n),
            |pAvg (S.H n) S.α (S.c n) 0 col (x + y) - pAvg (S.H n) S.α (S.c n) 0 col x| <
      (ε / (24 * (k : ℝ))) * (1 / 4) * (1 / 2) := by
    have hpos : 0 < (ε / (24 * (k : ℝ))) * (1 / 4) * (1 / 2) := by positivity
    have h0 := (Metric.tendsto_atTop.mp (S.p0_shift_tendsto 0)) _ hpos
    have h1 := (Metric.tendsto_atTop.mp (S.p0_shift_tendsto 1)) _ hpos
    have h2 := (Metric.tendsto_atTop.mp (S.p0_shift_tendsto 2)) _ hpos
    obtain ⟨N0, hN0⟩ := h0; obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2
    refine Filter.eventually_atTop.mpr ⟨max N0 (max N1 N2), fun n hn col => ?_⟩
    have hbd : ∀ {a : ℝ}, dist a 0 < (ε / (24 * (k : ℝ))) * (1 / 4) * (1 / 2) →
        a < (ε / (24 * (k : ℝ))) * (1 / 4) * (1 / 2) := fun {a} h => by
      rw [Real.dist_eq, sub_zero] at h; exact lt_of_le_of_lt (le_abs_self a) h
    fin_cases col
    · exact hbd (hN0 n (le_trans (le_max_left _ _) hn))
    · exact hbd (hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
    · exact hbd (hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  filter_upwards [hfull, hshift_all] with n hn_full hn_shift
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  have hH : 0 < S.H n := by linarith [S.hH_ge n]
  have hH1 : 1 ≤ S.H n := by linarith [S.hH_ge n]
  have hr0 : 0 < indRadius (S.H n) S.α 0 := Real.rpow_pos_of_pos hH _
  have hA0 : outerRadius (S.H n) S.α 0 = indRadius (S.H n) S.α 0 := by simp [outerRadius]
  let B15 : Set ℂ := Metric.ball (0 : ℂ) (15 * S.H n)
  let B30 : Set ℂ := Metric.ball (0 : ℂ) (30 * S.H n)
  let Br0 : Set ℂ := Metric.ball (0 : ℂ) (indRadius (S.H n) S.α 0)
  let p0 : Fin 3 → ℂ → ℝ := fun col => pAvg (S.H n) S.α (S.c n) 0 col
  let q0 : Fin 3 → ℂ → ℝ := fun col => qAvg (S.H n) S.α (S.c n) 0 k col
  let D : Fin 3 → ℂ → ℝ := fun col x =>
    (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ * ∫ y in Br0, |p0 col (x + y) - p0 col x|
  let BadFull : Set ℂ := {x ∈ B15 | ∃ col : Fin 3, p0 col x < η₀}
  let BadShift : Fin 3 → Set ℂ := fun col => {x ∈ B15 | 1 / 2 ≤ (k : ℝ) * D col x}
  let Target : Set ℂ := {x ∈ B15 | ∃ col : Fin 3, q0 col x < 3 / 7 - ε}
  -- Pointwise: `Target ⊆ BadFull ∪ ⋃ col, BadShift col`.
  have hsub : Target ⊆ BadFull ∪ ⋃ col : Fin 3, BadShift col := by
    intro x ⟨hxB, col, hq_lt⟩
    by_cases hp : p0 col x < η₀
    · exact Or.inl ⟨hxB, col, hp⟩
    · push Not at hp
      right; refine Set.mem_iUnion.mpr ⟨col, hxB, ?_⟩
      have hl1 : lK k (p0 col x) = 1 := by
        refine lK_eq_one_of_ge ?_
        calc (4 : ℝ) = (4 / η₀) * η₀ := by field_simp [hη₀.ne']
          _ ≤ (k : ℝ) * p0 col x := mul_le_mul hk_ge hp hη₀.le hk_pos.le
      have hdiff : |q0 col x - lK k (p0 col x)| ≤ (k : ℝ) * D col x := by
        have hq_eq : q0 col x = (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ *
            ∫ y in Br0, lK k (p0 col (x + y)) := by
          dsimp only [q0, qAvg, p0]; rw [hA0]; rfl
        have hl_eq : lK k (p0 col x) = (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ *
            ∫ _y in Br0, lK k (p0 col x) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real,
            volume_ball_complex_toReal 0 hr0]
          field_simp [Real.pi_ne_zero, hr0.ne']
        have hp_m : Measurable (p0 col) := pAvg_measurable (S.hc_meas n) 0 col
        have hint1 : IntegrableOn (fun y => lK k (p0 col (x + y))) Br0 volume :=
          integrableOn_of_bdd measure_ball_lt_top.ne
            ((lK_continuous k).measurable.comp (hp_m.comp (measurable_const.add measurable_id)))
            (C := 1) (fun y => abs_le.mpr
              ⟨by linarith [(lK_mem_Icc k (p0 col (x + y))).1], (lK_mem_Icc k (p0 col (x + y))).2⟩)
        have hint2 : IntegrableOn (fun _y : ℂ => lK k (p0 col x)) Br0 volume :=
          integrableOn_const (hs := measure_ball_lt_top.ne)
        have hint_abs : IntegrableOn (fun y => |p0 col (x + y) - p0 col x|) Br0 volume :=
          integrableOn_of_bdd measure_ball_lt_top.ne
            (continuous_abs.measurable.comp ((hp_m.comp (measurable_const.add measurable_id)).sub measurable_const))
            (C := 1) (fun y => by
              rw [abs_abs]
              have h1 : p0 col (x + y) ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 0 col (x + y)
              have h2 : p0 col x ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 0 col x
              exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
        rw [hq_eq, hl_eq, ← mul_sub, ← integral_sub hint1 hint2, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹)]
        calc (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ *
              |∫ y in Br0, (lK k (p0 col (x + y)) - lK k (p0 col x))|
            ≤ (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ *
                ∫ y in Br0, |lK k (p0 col (x + y)) - lK k (p0 col x)| := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (fun y => lK k (p0 col (x + y)) - lK k (p0 col x)))
          _ ≤ (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ *
                ∫ y in Br0, (k : ℝ) * |p0 col (x + y) - p0 col x| := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact setIntegral_mono_on (hint1.sub hint2).abs (hint_abs.const_mul (k : ℝ))
                Metric.isOpen_ball.measurableSet fun y _ => abs_lK_sub_le k _ _
          _ = (k : ℝ) * D col x := by
              rw [integral_const_mul]; dsimp only [D]; ring
      have hge := (abs_sub_le_iff.mp hdiff).2
      rw [hl1] at hge
      linarith
  -- Bound `volume.real (BadShift col)` via Markov + Fubini + `hn_shift`.
  have hshift_bd : ∀ col : Fin 3, volume.real (BadShift col) / (Real.pi * (15 * S.H n) ^ 2) ≤ ε / 6 := by
    intro col
    have hp_m : Measurable (p0 col) := pAvg_measurable (S.hc_meas n) 0 col
    have hF_m : Measurable (fun q : ℂ × ℂ => |p0 col (q.1 + q.2) - p0 col q.1|) :=
      continuous_abs.measurable.comp
        ((hp_m.comp (measurable_fst.add measurable_snd)).sub (hp_m.comp measurable_fst))
    have hF_bdd : ∀ q : ℂ × ℂ, ‖|p0 col (q.1 + q.2) - p0 col q.1|‖ ≤ 1 := fun q => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : p0 col (q.1 + q.2) ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 0 col (q.1 + q.2)
      have h2 : p0 col q.1 ∈ Icc (0 : ℝ) 1 := pAvg_mem_Icc hH1 (S.hc_meas n) 0 col q.1
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have : IsFiniteMeasure (volume.restrict B15) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have : IsFiniteMeasure (volume.restrict Br0) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hF_prod : Integrable (fun q : ℂ × ℂ => |p0 col (q.1 + q.2) - p0 col q.1|)
        ((volume.restrict B15).prod (volume.restrict Br0)) :=
      ⟨hF_m.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall hF_bdd)⟩
    have hD_m : Measurable (D col) :=
      measurable_const.mul (hF_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Br0)).measurable
    have hBad_m : MeasurableSet (BadShift col) :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const (measurable_const.mul hD_m))
    have hD_int : IntegrableOn (D col) B15 volume :=
      (hF_prod.integral_prod_left).const_mul _
    have hmarkov : (1 / 2) * volume.real (BadShift col) ≤ (k : ℝ) * ∫ x in B15, D col x := by
      have h1 : (1 / 2) * volume.real (BadShift col) = ∫ _ in BadShift col, (1 / 2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1, ← integral_const_mul]
      calc ∫ _ in BadShift col, (1 / 2 : ℝ)
          ≤ ∫ x in BadShift col, (k : ℝ) * D col x :=
            setIntegral_mono_on (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top).ne))
              (IntegrableOn.mono_set (hD_int.const_mul (k : ℝ)) (fun _ h => h.1)) hBad_m fun x hx => hx.2
        _ ≤ ∫ x in B15, (k : ℝ) * D col x :=
            setIntegral_mono_set (hD_int.const_mul (k : ℝ))
              (Eventually.of_forall fun x => mul_nonneg hk_pos.le
                (mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => abs_nonneg _))))
              (Eventually.of_forall fun _ h => h.1)
    have hint_D : ∫ x in B15, D col x ≤
        (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ *
          ∫ y in Br0, ∫ x in B30, |p0 col (x + y) - p0 col x| := by
      dsimp only [D]
      rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_prod]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hF30 : Integrable (fun q : ℂ × ℂ => |p0 col (q.2 + q.1) - p0 col q.2|)
          ((volume.restrict Br0).prod (volume.restrict B30)) := by
        have : IsFiniteMeasure (volume.restrict B30) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        exact ⟨(continuous_abs.measurable.comp ((hp_m.comp (measurable_snd.add measurable_fst)).sub
          (hp_m.comp measurable_snd))).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun q => hF_bdd (q.2, q.1))⟩
      refine setIntegral_mono_on hF_prod.integral_prod_right hF30.integral_prod_left
        Metric.isOpen_ball.measurableSet fun y _ => ?_
      refine setIntegral_mono_set
        (integrableOn_of_bdd measure_ball_lt_top.ne
          (continuous_abs.measurable.comp ((hp_m.comp (measurable_id.add measurable_const)).sub hp_m))
          (C := 1) (fun x => by simpa [Real.norm_eq_abs] using hF_bdd (x, y)))
        (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun x hx => ?_)
      change x ∈ B30
      change x ∈ B15 at hx
      dsimp only [B15, B30] at hx ⊢
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
    have hsh := hn_shift col
    have hscale : 1 / (Real.pi * (15 * S.H n) ^ 2) = 4 * (1 / (Real.pi * (30 * S.H n) ^ 2)) := by
      field_simp [Real.pi_ne_zero, hH.ne']; ring
    have hmul : volume.real (BadShift col) / (Real.pi * (15 * S.H n) ^ 2) ≤
        2 * (k : ℝ) * 4 *
          ((1 / (Real.pi * (30 * S.H n) ^ 2)) * (1 / (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)) *
            ∫ y in Br0, ∫ x in B30, |p0 col (x + y) - p0 col x|) := by
      have h1 : volume.real (BadShift col) ≤ 2 * (k : ℝ) * ∫ x in B15, D col x := by linarith
      calc volume.real (BadShift col) / (Real.pi * (15 * S.H n) ^ 2)
          = (1 / (Real.pi * (15 * S.H n) ^ 2)) * volume.real (BadShift col) := by ring
        _ ≤ (1 / (Real.pi * (15 * S.H n) ^ 2)) * (2 * (k : ℝ) * ∫ x in B15, D col x) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (1 / (Real.pi * (15 * S.H n) ^ 2)) * (2 * (k : ℝ) *
              ((Real.pi * (indRadius (S.H n) S.α 0) ^ 2)⁻¹ *
                ∫ y in Br0, ∫ x in B30, |p0 col (x + y) - p0 col x|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_D (by positivity)) (by positivity)
        _ = 2 * (k : ℝ) * 4 *
              ((1 / (Real.pi * (30 * S.H n) ^ 2)) * (1 / (Real.pi * (indRadius (S.H n) S.α 0) ^ 2)) *
                ∫ y in Br0, ∫ x in B30, |p0 col (x + y) - p0 col x|) := by
            rw [hscale, one_div]; ring
    have h8k : 2 * (k : ℝ) * 4 * ((ε / (24 * (k : ℝ))) * (1 / 4) * (1 / 2)) = ε / 24 := by
      field_simp [hk_pos.ne']
    have hlt := mul_lt_mul_of_pos_left hsh (show 0 < 2 * (k : ℝ) * 4 by positivity)
    linarith
  -- Combine `BadFull` + `BadShift 0, 1, 2`.
  have hU_fin : volume (BadFull ∪ ⋃ col : Fin 3, BadShift col) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (t := B15) (Set.union_subset (fun _ h => h.1)
      (Set.iUnion_subset fun _ _ h => h.1))) measure_ball_lt_top).ne
  have hmeas_sum : volume.real Target ≤ volume.real BadFull + ∑ col : Fin 3, volume.real (BadShift col) := by
    calc volume.real Target
        ≤ volume.real (BadFull ∪ ⋃ col : Fin 3, BadShift col) := measureReal_mono hsub hU_fin
      _ ≤ volume.real BadFull + volume.real (⋃ col : Fin 3, BadShift col) := measureReal_union_le _ _
      _ ≤ volume.real BadFull + ∑ col : Fin 3, volume.real (BadShift col) := by
          have h := measureReal_iUnion_fintype_le (μ := (volume : Measure ℂ)) BadShift
          linarith
  have hden_pos : 0 < Real.pi * (15 * S.H n) ^ 2 := by positivity
  calc volume.real Target / (Real.pi * (15 * S.H n) ^ 2)
      ≤ (volume.real BadFull + ∑ col : Fin 3, volume.real (BadShift col)) / (Real.pi * (15 * S.H n) ^ 2) :=
        div_le_div_of_nonneg_right hmeas_sum hden_pos.le
    _ = volume.real BadFull / (Real.pi * (15 * S.H n) ^ 2) +
          ∑ col : Fin 3, volume.real (BadShift col) / (Real.pi * (15 * S.H n) ^ 2) := by
        rw [add_div, Finset.sum_div]
    _ < ε₁ + ∑ _col : Fin 3, (ε / 6) :=
        add_lt_add_of_lt_of_le hn_full (Finset.sum_le_sum fun col _ => hshift_bd col)
    _ ≤ ε / 6 + 3 * (ε / 6) := by
        have : ε₁ ≤ ε / 6 := min_le_left _ _
        simp [Finset.sum_const]; linarith
    _ < ε := by linarith

#print axioms InitialScaleSeq.stepProp_zero

set_option maxHeartbeats 800000 in
/-- Inductive step `i - 1 → i` for `1 ≤ i ≤ 7`:
uses rotated unit spindles at `x + y` (`y ∈ B(0, A_i)`), `perturbed_spindle_weighted`,
`eq7_tendsto`, and `lK_ge_one_sub_gK_sum`. -/
theorem InitialScaleSeq.stepProp_succ (S : InitialScaleSeq) {i : ℕ} (hi1 : 1 ≤ i) (hi7 : i ≤ 7)
    (hprev : S.StepProp (i - 1)) : S.StepProp i := by
  intro ε hε
  let δ : ℝ := min (ε / 10) (1 / 100)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  let γ : ℝ := min (δ / 12) (1 / 100)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hγ100 : γ ≤ 1 / 100 := min_le_right _ _
  let ε_prev : ℝ := min (δ / 12) (min (1 / 100) (δ ^ 2 / 50000))
  have hεp_pos : 0 < ε_prev := by dsimp only [ε_prev]; positivity
  have hεp_100 : ε_prev ≤ 1 / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεp_d : ε_prev ≤ δ / 12 := min_le_left _ _
  have hεp_sq : ε_prev ≤ δ ^ 2 / 50000 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨K_prev, hK_prev10, hK_prev⟩ := hprev ε_prev hεp_pos
  let k_mid : ℕ := K_prev
  have hk_mid10 : 10 ≤ k_mid := hK_prev10
  have hprev_ev := hK_prev k_mid le_rfl
  -- Choose `K₀ ≥ 10` large enough for `lK_ge_one_sub_gK_sum` with `k_mid` and `δ`.
  let K₀ : ℕ := max 10 (Nat.ceil (2 * (k_mid : ℝ) / δ))
  refine ⟨K₀, le_max_left _ _, fun k hk => ?_⟩
  have hkk' : 2 * (k_mid : ℝ) ≤ δ * (k : ℝ) := by
    have h1 : 2 * (k_mid : ℝ) / δ ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 10 _) hk)
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith
  -- Collect all eventual smallness conditions on `n`.
  have hAi_div_H : ∀ᶠ n in atTop, outerRadius (S.H n) S.α i + 2 ≤ S.H n := by
    have h1 := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp (S.outerRadius_div_H_tendsto i)) (1 / 2) (by norm_num))
    have h2 := Filter.tendsto_atTop.mp S.hH_tendsto 4
    filter_upwards [h1, h2] with n hn1 hn2
    have hH : 0 < S.H n := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have : 0 ≤ outerRadius (S.H n) S.α i := by
        unfold outerRadius; split_ifs <;> exact (Real.rpow_pos_of_pos hH _).le
      exact div_nonneg this hH.le)] at hn1
    have hle : outerRadius (S.H n) S.α i ≤ (1 / 2) * S.H n := (div_lt_iff₀ hH).mp hn1 |>.le
    linarith
  have hAi_big : ∀ᶠ n in atTop, (8 + 4 * indRadius (S.H n) S.α 1) / outerRadius (S.H n) S.α i ≤ δ / 4 := by
    have h1 := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp S.r1_tendsto) 1 zero_lt_one)
    have h2 := Filter.tendsto_atTop.mp (S.outerRadius_tendsto i) (48 / δ)
    filter_upwards [h1, h2] with n hn1 hn2
    have hH : 0 < S.H n := by linarith [S.hH_ge n]
    have hr1_nn : 0 ≤ indRadius (S.H n) S.α 1 := (Real.rpow_pos_of_pos hH _).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr1_nn] at hn1
    have hAi_pos : 0 < outerRadius (S.H n) S.α i := by
      have : 0 < 48 / δ := by positivity
      linarith
    rw [div_le_iff₀ hAi_pos]
    have : 48 ≤ (δ / 4) * (4 * outerRadius (S.H n) S.α i) := by
      have hmul := mul_le_mul_of_nonneg_left hn2 hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at hmul
      linarith
    nlinarith
  have heq7_all : ∀ᶠ n in atTop, ∀ col : Fin 3,
      (1 / (Real.pi * (30 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
        ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          ∫ z in Metric.ball (0 : ℂ) (30 * S.H n),
            Phi (hAvg (S.H n) S.α (S.c n) i k_mid col z)
                (hAvg (S.H n) S.α (S.c n) i k_mid col (z + Complex.exp (Complex.I * (θ : ℂ))))
                (qAvg (S.H n) S.α (S.c n) (i - 1) k_mid col
                  (z + Complex.I * (S.H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) <
      δ ^ 2 * γ ^ 2 / 500000 := by
    have hpos : 0 < δ ^ 2 * γ ^ 2 / 500000 := by positivity
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp (S.eq7_tendsto i hi1 hi7 k_mid hk_mid10 0)) _ hpos
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp (S.eq7_tendsto i hi1 hi7 k_mid hk_mid10 1)) _ hpos
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp (S.eq7_tendsto i hi1 hi7 k_mid hk_mid10 2)) _ hpos
    refine Filter.eventually_atTop.mpr ⟨max N0 (max N1 N2), fun n hn col => ?_⟩
    have hbd : ∀ {a : ℝ}, dist a 0 < δ ^ 2 * γ ^ 2 / 500000 → a < δ ^ 2 * γ ^ 2 / 500000 := fun {a} h => by
      rw [Real.dist_eq, sub_zero] at h; exact lt_of_le_of_lt (le_abs_self a) h
    fin_cases col
    · exact hbd (hN0 n (le_trans (le_max_left _ _) hn))
    · exact hbd (hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
    · exact hbd (hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  filter_upwards [hprev_ev, hAi_div_H, hAi_big, heq7_all] with n hn_prev hn_AiH hn_AiBig hn_eq7
  have hH : 0 < S.H n := by linarith [S.hH_ge n]
  have hH1 : 1 ≤ S.H n := by linarith [S.hH_ge n]
  have hi_le7 : (i : ℝ) ≤ 7 := by exact_mod_cast hi7
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hcoeff_curr : 1 ≤ 15 - 2 * (i : ℝ) := by linarith
  have hcoeff_prev : 15 - 2 * ((i - 1 : ℕ) : ℝ) = (15 - 2 * (i : ℝ)) + 2 := by
    rw [Nat.cast_sub hi1]; push_cast; ring
  have hRcurr_pos : 0 < (15 - 2 * (i : ℝ)) * S.H n := by positivity
  have hRprev_pos : 0 < (15 - 2 * ((i - 1 : ℕ) : ℝ)) * S.H n := by rw [hcoeff_prev]; positivity
  have hAi_pos : 0 < outerRadius (S.H n) S.α i := by
    unfold outerRadius; split_ifs <;> exact Real.rpow_pos_of_pos hH _
  have hr1_pos : 0 < indRadius (S.H n) S.α 1 := Real.rpow_pos_of_pos hH _
  let Rcurr : ℝ := (15 - 2 * (i : ℝ)) * S.H n
  let Rprev : ℝ := (15 - 2 * ((i - 1 : ℕ) : ℝ)) * S.H n
  let Ai : ℝ := outerRadius (S.H n) S.α i
  let Bcurr : Set ℂ := Metric.ball (0 : ℂ) Rcurr
  let Bprev : Set ℂ := Metric.ball (0 : ℂ) Rprev
  let B30 : Set ℂ := Metric.ball (0 : ℂ) (30 * S.H n)
  let BA : Set ℂ := Metric.ball (0 : ℂ) Ai
  let I2pi : Set ℝ := Ioo (0 : ℝ) (2 * Real.pi)
  have hIoo_fin : volume I2pi ≠ ⊤ := by dsimp only [I2pi]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hvol_I2pi : volume.real I2pi = 2 * Real.pi := by
    dsimp only [I2pi]; rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have : IsFiniteMeasure (volume.restrict Bcurr) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict BA) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict I2pi) := ⟨by rw [Measure.restrict_apply_univ]; exact hIoo_fin.lt_top⟩
  -- Part A: For each `col : Fin 3`, `{x ∈ Bcurr | 2/7 + δ < bAvg i k_mid col x}` has proportion `< δ / 3`.
  have hb_bound : ∀ col : Fin 3,
      volume.real {x ∈ Bcurr | 2 / 7 + δ < bAvg (S.H n) S.α (S.c n) i k_mid col x} /
        (Real.pi * Rcurr ^ 2) < δ / 3 := by
    intro col
    let h_fn : ℂ → ℝ := hAvg (S.H n) S.α (S.c n) i k_mid col
    let b_fn : ℂ → ℝ := bAvg (S.H n) S.α (S.c n) i k_mid col
    let q_prev : ℂ → ℝ := qAvg (S.H n) S.α (S.c n) (i - 1) k_mid col
    have hh_m : Measurable h_fn :=
      diskAvg_measurable ((gK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) i col))
    have hh_01 : ∀ z, h_fn z ∈ Icc (0 : ℝ) 1 := fun z =>
      diskAvg_mem_Icc hr1_pos
        ((gK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) i col))
        (fun w => gK_mem_Icc k_mid _) z
    have hq_m : Measurable q_prev :=
      diskAvg_measurable ((lK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) (i - 1) col))
    have hq_01 : ∀ z, q_prev z ∈ Icc (0 : ℝ) 1 := fun z =>
      diskAvg_mem_Icc (by unfold outerRadius; split_ifs <;> exact Real.rpow_pos_of_pos hH _)
        ((lK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) (i - 1) col))
        (fun w => lK_mem_Icc k_mid _) z
    have hb_m : Measurable b_fn :=
      diskAvg_measurable ((gK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) i col))
    let BadQPrev : Set ℂ := {z | q_prev z < 3 / 7 - ε_prev}
    have hBadQPrev_m : MeasurableSet BadQPrev := measurableSet_lt hq_m measurable_const
    let indQ : ℂ → ℝ := BadQPrev.indicator (fun _ => (1 : ℝ))
    have hindQ_m : Measurable indQ := measurable_const.indicator hBadQPrev_m
    have hindQ_01 : ∀ z, indQ z ∈ Icc (0 : ℝ) 1 := fun z => by
      dsimp only [indQ]; by_cases hz : z ∈ BadQPrev
      · rw [Set.indicator_of_mem hz]; exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩
    -- Edge helper functions for `e : Fin 7 × Fin 7`:
    let rotV : Fin 7 → ℝ → ℂ := fun j θ => Complex.exp (Complex.I * (θ : ℂ)) * Graham.Spindle.vertices j
    let rotT : Fin 7 × Fin 7 → ℝ → ℂ := fun e θ =>
      Complex.exp (Complex.I * (θ : ℂ)) * (Graham.Spindle.vertices e.2 - Graham.Spindle.vertices e.1)
    let apex : Fin 7 × Fin 7 → ℂ → ℂ → ℝ → ℂ := fun e x y θ =>
      x + y + rotV e.1 θ + Complex.I * (S.H n : ℂ) * rotT e θ
    let phiE : Fin 7 × Fin 7 → ℂ → ℂ → ℝ → ℝ := fun e x y θ =>
      Phi (h_fn (x + y + rotV e.1 θ)) (h_fn (x + y + rotV e.2 θ)) (q_prev (apex e x y θ))
    have hrotV_m : ∀ j, Measurable (rotV j) := fun j =>
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal)).mul measurable_const
    have hrotT_m : ∀ e, Measurable (rotT e) := fun e =>
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal)).mul measurable_const
    -- Pointwise weighted spindle bound for every `(x, y, θ)`:
    have hpt_spindle : ∀ x y : ℂ, ∀ θ : ℝ,
        ∑ j : Fin 7, h_fn (x + y + rotV j θ) ≤
        2 + (7 / 2) * ε_prev + (21 / 2) * γ +
        7 * ∑ e ∈ Graham.Spindle.edges.toFinset, (indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ) := by
      intro x y θ
      have hterm_nn : ∀ e ∈ Graham.Spindle.edges.toFinset,
          0 ≤ indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ := fun e _ =>
        add_nonneg (hindQ_01 _).1
          (mul_nonneg (by positivity) (Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1))
      by_cases hgood : ∀ e ∈ Graham.Spindle.edges,
          3 / 7 - ε_prev ≤ q_prev (apex e x y θ) ∧ phiE e x y θ ≤ γ ^ 2
      · have hsp := perturbed_spindle_weighted hεp_pos.le hεp_100 hγ hγ100
          (fun j => h_fn (x + y + rotV j θ)) (fun j => hh_01 _)
          (fun e => q_prev (apex e x y θ)) (fun e he => (hgood e he).1)
          (fun e he => (hgood e he).2)
        have hsum_nn : 0 ≤ ∑ e ∈ Graham.Spindle.edges.toFinset,
            (indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ) :=
          Finset.sum_nonneg hterm_nn
        linarith
      · push Not at hgood
        obtain ⟨e₀, he₀, hbad₀⟩ := hgood
        have he₀_fs : e₀ ∈ Graham.Spindle.edges.toFinset := List.mem_toFinset.mpr he₀
        have hge1 : 1 ≤ indQ (apex e₀ x y θ) + (1 / γ ^ 2) * phiE e₀ x y θ := by
          by_cases hq_lt : q_prev (apex e₀ x y θ) < 3 / 7 - ε_prev
          · have h1 : indQ (apex e₀ x y θ) = 1 := Set.indicator_of_mem (show apex e₀ x y θ ∈ BadQPrev from hq_lt) _
            have h2 : 0 ≤ (1 / γ ^ 2) * phiE e₀ x y θ :=
              mul_nonneg (by positivity) (Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)
            linarith
          · push Not at hq_lt
            have hphi_gt : γ ^ 2 < phiE e₀ x y θ := hbad₀ hq_lt
            have h1 : 1 ≤ (1 / γ ^ 2) * phiE e₀ x y θ := by
              rw [one_div_mul_eq_div, one_le_div (by positivity)]
              exact hphi_gt.le
            linarith [(hindQ_01 (apex e₀ x y θ)).1]
        have hsum_ge1 : 1 ≤ ∑ e ∈ Graham.Spindle.edges.toFinset,
            (indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ) :=
          le_trans hge1 (Finset.single_le_sum hterm_nn he₀_fs)
        have hlhs_le7 : ∑ j : Fin 7, h_fn (x + y + rotV j θ) ≤ 7 := by
          calc ∑ j : Fin 7, h_fn (x + y + rotV j θ) ≤ ∑ _j : Fin 7, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => (hh_01 _).2
            _ = 7 := by simp
        linarith
    -- Define the `(y, θ)`-averaged error `Z_Q e x` and `Z_Phi e x`.
    let ZQ : Fin 7 × Fin 7 → ℂ → ℝ := fun e x =>
      (2 * Real.pi)⁻¹ * ∫ θ in I2pi, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)
    let ZPhi : Fin 7 × Fin 7 → ℂ → ℝ := fun e x =>
      (2 * Real.pi)⁻¹ * ∫ θ in I2pi, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ
    let Z : ℂ → ℝ := fun x =>
      ∑ e ∈ Graham.Spindle.edges.toFinset, (ZQ e x + (1 / γ ^ 2) * ZPhi e x)
    -- Measurability and integrability of `indQ (apex e x y θ)` and `phiE e x y θ` on `Bcurr × I2pi × BA`:
    have hindQ_joint_m : ∀ e, Measurable (fun p : (ℂ × ℝ) × ℂ => indQ (apex e p.1.1 p.2 p.1.2)) := fun e =>
      hindQ_m.comp ((((measurable_fst.comp measurable_fst).add measurable_snd).add
        ((hrotV_m e.1).comp (measurable_snd.comp measurable_fst))).add
        (measurable_const.mul ((hrotT_m e).comp (measurable_snd.comp measurable_fst))))
    have hphiE_joint_m : ∀ e, Measurable (fun p : (ℂ × ℝ) × ℂ => phiE e p.1.1 p.2 p.1.2) := fun e =>
      Phi_continuous.measurable.comp
        ((hh_m.comp (((measurable_fst.comp measurable_fst).add measurable_snd).add
            ((hrotV_m e.1).comp (measurable_snd.comp measurable_fst)))).prodMk
         ((hh_m.comp (((measurable_fst.comp measurable_fst).add measurable_snd).add
            ((hrotV_m e.2).comp (measurable_snd.comp measurable_fst)))).prodMk
          (hq_m.comp ((((measurable_fst.comp measurable_fst).add measurable_snd).add
            ((hrotV_m e.1).comp (measurable_snd.comp measurable_fst))).add
            (measurable_const.mul ((hrotT_m e).comp (measurable_snd.comp measurable_fst)))))))
    -- Hoist clean integrability helpers directly (no nested product `.comp` unfolding!).
    have hint_h_BA : ∀ (x : ℂ) (θ : ℝ) (j : Fin 7),
        IntegrableOn (fun y => h_fn (x + y + rotV j θ)) BA volume := fun x θ j => by
      have hm : Measurable (fun y : ℂ => h_fn (x + y + rotV j θ)) :=
        hh_m.comp ((measurable_const.add measurable_id).add measurable_const)
      exact integrableOn_of_bdd measure_ball_lt_top.ne hm
        (C := 1) (fun y => abs_le.mpr ⟨by linarith [(hh_01 (x + y + rotV j θ)).1], (hh_01 (x + y + rotV j θ)).2⟩)
    have hint_q_BA : ∀ (e : Fin 7 × Fin 7) (x : ℂ) (θ : ℝ),
        IntegrableOn (fun y => indQ (apex e x y θ)) BA volume := fun e x θ => by
      have hm : Measurable (fun y : ℂ => indQ (apex e x y θ)) :=
        hindQ_m.comp (((measurable_const.add measurable_id).add measurable_const).add measurable_const)
      exact integrableOn_of_bdd measure_ball_lt_top.ne hm
        (C := 1) (fun y => abs_le.mpr ⟨by linarith [(hindQ_01 (apex e x y θ)).1], (hindQ_01 (apex e x y θ)).2⟩)
    have hint_p_BA : ∀ (e : Fin 7 × Fin 7) (x : ℂ) (θ : ℝ),
        IntegrableOn (fun y => phiE e x y θ) BA volume := fun e x θ => by
      have hm : Measurable (fun y : ℂ => phiE e x y θ) :=
        Phi_continuous.measurable.comp
          ((hh_m.comp ((measurable_const.add measurable_id).add measurable_const)).prodMk
           ((hh_m.comp ((measurable_const.add measurable_id).add measurable_const)).prodMk
            (hq_m.comp (((measurable_const.add measurable_id).add measurable_const).add measurable_const))))
      exact integrableOn_of_bdd measure_ball_lt_top.ne hm
        (C := 2) (fun y => by
          rw [abs_of_nonneg (Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)]
          exact Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _))
    -- For every `x ∈ Bcurr`, integrate `hpt_spindle` over `y ∈ BA` and `θ ∈ I2pi` to get `b_fn x ≤ 2/7 + δ/2 + Z x`!
    have hb_le_Z : ∀ x ∈ Bcurr, b_fn x ≤ 2 / 7 + δ / 2 + Z x := by
      intro x _hxB
      have hLHS_y : ∀ θ : ℝ, 7 * (b_fn x - (8 + 4 * indRadius (S.H n) S.α 1) / Ai) ≤
          (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, ∑ j : Fin 7, h_fn (x + y + rotV j θ) := by
        intro θ
        rw [integral_finsetSum _ fun j _ => hint_h_BA x θ j, Finset.mul_sum]
        have h7 : 7 * (b_fn x - (8 + 4 * indRadius (S.H n) S.α 1) / Ai) =
            ∑ _j : Fin 7, (b_fn x - (8 + 4 * indRadius (S.H n) S.α 1) / Ai) := by
          simp [Finset.sum_const]; ring
        rw [h7]
        refine Finset.sum_le_sum fun j _ => ?_
        have havg_eq : (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, h_fn (x + y + rotV j θ) =
            diskAvg Ai h_fn (x + rotV j θ) := by
          unfold diskAvg; congr 1
          refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
          congr 1; ring
        rw [havg_eq]
        have htr := diskAvg_translate_sub_le hAi_pos hh_m
          (M := 1) (fun z => abs_le.mpr ⟨by linarith [(hh_01 z).1], (hh_01 z).2⟩) x (rotV j θ)
        have hnorm_v : ‖rotV j θ‖ ≤ 2 := by
          dsimp only [rotV]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
          exact spindle_vertex_norm_le j
        have htr' : |diskAvg Ai h_fn (x + rotV j θ) - diskAvg Ai h_fn x| ≤ 8 / Ai := by
          calc _ ≤ 4 * 1 * (‖rotV j θ‖ / Ai) := htr
            _ ≤ 4 * 1 * (2 / Ai) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm_v hAi_pos.le) (by norm_num)
            _ = 8 / Ai := by ring
        have hgk_m : Measurable (fun z => gK k_mid (pAvg (S.H n) S.α (S.c n) i col z)) :=
          (gK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) i col)
        have hcmp := diskAvg_comp_sub_le hr1_pos hAi_pos hgk_m
          (M := 1) (fun z => abs_le.mpr ⟨by linarith [(gK_mem_Icc k_mid (pAvg (S.H n) S.α (S.c n) i col z)).1],
                                          (gK_mem_Icc k_mid (pAvg (S.H n) S.α (S.c n) i col z)).2⟩) x
        have h1 := (abs_sub_le_iff.mp htr').2
        have h2 := (abs_sub_le_iff.mp hcmp).2
        have hh_eq : h_fn = diskAvg (indRadius (S.H n) S.α 1) (fun z => gK k_mid (pAvg (S.H n) S.α (S.c n) i col z)) := rfl
        have hb_eq : b_fn x = diskAvg Ai (fun z => gK k_mid (pAvg (S.H n) S.α (S.c n) i col z)) x := rfl
        have hsum_div : (8 + 4 * indRadius (S.H n) S.α 1) / Ai = 8 / Ai + 4 * 1 * (indRadius (S.H n) S.α 1 / Ai) := by ring
        rw [hb_eq]
        rw [hh_eq] at h1 ⊢
        linarith
      have hRHS_y : ∀ θ : ℝ,
          (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, ∑ j : Fin 7, h_fn (x + y + rotV j θ) ≤
          2 + (7 / 2) * ε_prev + (21 / 2) * γ +
          7 * ∑ e ∈ Graham.Spindle.edges.toFinset,
            (((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
             (1 / γ ^ 2) * ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ)) := by
        intro θ
        have hint_lhs : IntegrableOn (fun y => ∑ j : Fin 7, h_fn (x + y + rotV j θ)) BA volume :=
          integrable_finsetSum _ fun j _ => hint_h_BA x θ j
        have hint_sum : IntegrableOn (fun y =>
            ∑ e ∈ Graham.Spindle.edges.toFinset, (indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ)) BA volume :=
          integrable_finsetSum _ fun e _ => (hint_q_BA e x θ).add ((hint_p_BA e x θ).const_mul _)
        have hmono := setIntegral_mono_on hint_lhs
          ((integrableOn_const (hs := measure_ball_lt_top.ne)).add (hint_sum.const_mul 7))
          Metric.isOpen_ball.measurableSet fun y _ => hpt_spindle x y θ
        have hrhs_eq : (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA,
            (2 + (7 / 2) * ε_prev + (21 / 2) * γ +
             7 * ∑ e ∈ Graham.Spindle.edges.toFinset, (indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ)) =
            2 + (7 / 2) * ε_prev + (21 / 2) * γ +
            7 * ∑ e ∈ Graham.Spindle.edges.toFinset,
              (((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
               (1 / γ ^ 2) * ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ)) := by
          have hint_c : IntegrableOn (fun _y : ℂ => 2 + (7 / 2) * ε_prev + (21 / 2) * γ) BA volume :=
            integrableOn_const (hs := measure_ball_lt_top.ne)
          have hint_e : ∀ e ∈ Graham.Spindle.edges.toFinset,
              IntegrableOn (fun y => indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ) BA volume := fun e _ =>
            (hint_q_BA e x θ).add ((hint_p_BA e x θ).const_mul _)
          rw [integral_add hint_c (hint_sum.const_mul 7),
            setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 hAi_pos,
            integral_const_mul, integral_finsetSum _ hint_e]
          have hsum_rw : ∑ e ∈ Graham.Spindle.edges.toFinset,
              ∫ y in BA, (indQ (apex e x y θ) + (1 / γ ^ 2) * phiE e x y θ) =
              ∑ e ∈ Graham.Spindle.edges.toFinset,
                ((∫ y in BA, indQ (apex e x y θ)) + (1 / γ ^ 2) * ∫ y in BA, phiE e x y θ) :=
            Finset.sum_congr rfl fun e _ => by
              rw [integral_add (hint_q_BA e x θ) ((hint_p_BA e x θ).const_mul _), integral_const_mul]
          rw [hsum_rw, mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          congr 1
          rw [← mul_assoc, mul_comm ((Real.pi * Ai ^ 2)⁻¹) 7, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun e _ => ?_; ring
        rw [← hrhs_eq]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      -- Average the `θ`-uniform inequality over `θ ∈ I2pi`!
      have hcomb_θ : ∀ θ ∈ I2pi,
          7 * (b_fn x - (8 + 4 * indRadius (S.H n) S.α 1) / Ai) ≤
          2 + (7 / 2) * ε_prev + (21 / 2) * γ +
          7 * ∑ e ∈ Graham.Spindle.edges.toFinset,
            (((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
             (1 / γ ^ 2) * ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ)) := fun θ _ =>
        le_trans (hLHS_y θ) (hRHS_y θ)
      have hint_θ_q : ∀ e, IntegrableOn (fun θ => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) I2pi volume := fun e => by
        have hjm : Measurable (fun p : ℝ × ℂ => indQ (apex e x p.2 p.1)) :=
          hindQ_m.comp ((((measurable_const.add measurable_snd).add ((hrotV_m e.1).comp measurable_fst)).add
            (measurable_const.mul ((hrotT_m e).comp measurable_fst))))
        have hm : Measurable (fun θ : ℝ => ∫ y in BA, indQ (apex e x y θ)) :=
          (hjm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
        exact (integrableOn_of_bdd hIoo_fin hm (C := Real.pi * Ai ^ 2) (fun θ => by
          rw [abs_of_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => (hindQ_01 _).1))]
          calc ∫ y in BA, indQ (apex e x y θ) ≤ ∫ _y in BA, (1 : ℝ) :=
                setIntegral_mono_on (hint_q_BA e x θ)
                  (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                  fun y _ => (hindQ_01 _).2
            _ = Real.pi * Ai ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_ball_complex_toReal 0 hAi_pos])).const_mul _
      have hint_θ_p : ∀ e, IntegrableOn (fun θ => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ) I2pi volume := fun e => by
        have hjm : Measurable (fun p : ℝ × ℂ => phiE e x p.2 p.1) :=
          Phi_continuous.measurable.comp
            ((hh_m.comp ((measurable_const.add measurable_snd).add ((hrotV_m e.1).comp measurable_fst))).prodMk
             ((hh_m.comp ((measurable_const.add measurable_snd).add ((hrotV_m e.2).comp measurable_fst))).prodMk
              (hq_m.comp ((((measurable_const.add measurable_snd).add ((hrotV_m e.1).comp measurable_fst)).add
                (measurable_const.mul ((hrotT_m e).comp measurable_fst)))))))
        have hm : Measurable (fun θ : ℝ => ∫ y in BA, phiE e x y θ) :=
          (hjm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
        exact (integrableOn_of_bdd hIoo_fin hm (C := 2 * (Real.pi * Ai ^ 2)) (fun θ => by
          rw [abs_of_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1))]
          calc ∫ y in BA, phiE e x y θ ≤ ∫ _y in BA, (2 : ℝ) :=
                setIntegral_mono_on (hint_p_BA e x θ)
                  (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                  fun y _ => Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _)
            _ = 2 * (Real.pi * Ai ^ 2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 hAi_pos]; ring)).const_mul _
      have hint_θ_e : ∀ e ∈ Graham.Spindle.edges.toFinset,
          IntegrableOn (fun θ =>
            ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
            (1 / γ ^ 2) * ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ)) I2pi volume := fun e _ =>
        Integrable.add (hint_θ_q e) ((hint_θ_p e).const_mul (1 / γ ^ 2))
      have hint_θ_sum : IntegrableOn (fun θ =>
          ∑ e ∈ Graham.Spindle.edges.toFinset,
            (((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
             (1 / γ ^ 2) * ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ))) I2pi volume :=
        integrable_finsetSum _ hint_θ_e
      have havg_θ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrableOn_const (hs := hIoo_fin))
          (Integrable.add (integrableOn_const (hs := hIoo_fin)) (hint_θ_sum.const_mul 7))
          measurableSet_Ioo hcomb_θ) (show (0 : ℝ) ≤ (2 * Real.pi)⁻¹ by positivity)
      have hlhs_θ : (2 * Real.pi)⁻¹ * ∫ _θ in I2pi, 7 * (b_fn x - (8 + 4 * indRadius (S.H n) S.α 1) / Ai) =
          7 * (b_fn x - (8 + 4 * indRadius (S.H n) S.α 1) / Ai) := by
        rw [setIntegral_const, smul_eq_mul, hvol_I2pi, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hrhs_θ : (2 * Real.pi)⁻¹ * ∫ θ in I2pi,
          (2 + (7 / 2) * ε_prev + (21 / 2) * γ +
           7 * ∑ e ∈ Graham.Spindle.edges.toFinset,
            (((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
             (1 / γ ^ 2) * ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ))) =
          2 + (7 / 2) * ε_prev + (21 / 2) * γ + 7 * Z x := by
        have hint_cθ : IntegrableOn (fun _θ : ℝ => 2 + (7 / 2) * ε_prev + (21 / 2) * γ) I2pi volume :=
          integrableOn_const (hs := hIoo_fin)
        rw [integral_add hint_cθ (hint_θ_sum.const_mul 7),
          setIntegral_const, smul_eq_mul, hvol_I2pi, integral_const_mul,
          integral_finsetSum _ hint_θ_e]
        have hsr : ∑ e ∈ Graham.Spindle.edges.toFinset,
            ∫ θ in I2pi, (((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
              (1 / γ ^ 2) * ((Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ)) =
            ∑ e ∈ Graham.Spindle.edges.toFinset,
              ((∫ θ in I2pi, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) +
               (1 / γ ^ 2) * ∫ θ in I2pi, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ) :=
          Finset.sum_congr rfl fun e _ => by
            rw [integral_add (hint_θ_q e) ((hint_θ_p e).const_mul (1 / γ ^ 2)),
              integral_const_mul (1 / γ ^ 2)]
        rw [hsr, mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        congr 1; dsimp only [Z, ZQ, ZPhi]
        rw [← mul_assoc, mul_comm (2 * Real.pi)⁻¹ 7, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun e _ => ?_; ring
      simp only [Pi.add_apply] at havg_θ
      rw [hlhs_θ, hrhs_θ] at havg_θ
      have hγ_d : γ ≤ δ / 12 := min_le_left _ _
      linarith
    -- Measurability and integral bounds for `ZQ e` and `ZPhi e` on `Bcurr`:
    have hZQ_int : ∀ e, IntegrableOn (ZQ e) Bcurr volume := fun e => by
      have hm1 : Measurable (fun q : ℂ × ℝ => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e q.1 y q.2)) :=
        measurable_const.mul ((hindQ_joint_m e).stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
      have hm : Measurable (ZQ e) :=
        measurable_const.mul (hm1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict I2pi)).measurable
      refine integrableOn_of_bdd measure_ball_lt_top.ne hm (C := 1) fun x => ?_
      rw [abs_of_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
        mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => (hindQ_01 _).1)))))]
      have h1 : ∀ θ, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ) ≤ 1 := fun θ => by
        calc _ ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ _y in BA, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint_q_BA e x θ)
                (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                fun y _ => (hindQ_01 _).2) (by positivity)
          _ = 1 := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
              volume_ball_complex_toReal 0 hAi_pos, inv_mul_cancel₀ (by positivity)]
      have hm_θ : Measurable (fun θ : ℝ => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)) := by
        have hjm : Measurable (fun p : ℝ × ℂ => indQ (apex e x p.2 p.1)) :=
          hindQ_m.comp ((((measurable_const.add measurable_snd).add ((hrotV_m e.1).comp measurable_fst)).add
            (measurable_const.mul ((hrotT_m e).comp measurable_fst))))
        exact measurable_const.mul (hjm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
      calc (2 * Real.pi)⁻¹ * ∫ θ in I2pi, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ)
          ≤ (2 * Real.pi)⁻¹ * ∫ _θ in I2pi, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on
              (integrableOn_of_bdd hIoo_fin hm_θ
                (C := 1) (fun θ => by
                  have hnn : 0 ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e x y θ) :=
                    mul_nonneg (by positivity)
                      (setIntegral_nonneg_of_ae (Eventually.of_forall fun y => (hindQ_01 (apex e x y θ)).1))
                  exact abs_le.mpr ⟨by linarith, h1 θ⟩))
              (integrableOn_const (hs := hIoo_fin)) measurableSet_Ioo fun θ _ => h1 θ) (by positivity)
        _ = 1 := by rw [setIntegral_const, smul_eq_mul, mul_one, hvol_I2pi, inv_mul_cancel₀ (by positivity)]
    have hZPhi_int : ∀ e, IntegrableOn (ZPhi e) Bcurr volume := fun e => by
      have hm1 : Measurable (fun q : ℂ × ℝ => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e q.1 y q.2) :=
        measurable_const.mul ((hphiE_joint_m e).stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
      have hm : Measurable (ZPhi e) :=
        measurable_const.mul (hm1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict I2pi)).measurable
      refine integrableOn_of_bdd measure_ball_lt_top.ne hm (C := 2) fun x => ?_
      rw [abs_of_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
        mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
          Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)))))]
      have h1 : ∀ θ, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ ≤ 2 := fun θ => by
        calc _ ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ _y in BA, (2 : ℝ) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint_p_BA e x θ)
                (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                fun y _ => Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _)) (by positivity)
          _ = 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real,
              volume_ball_complex_toReal 0 hAi_pos, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hm_θ : Measurable (fun θ : ℝ => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ) := by
        have hjm : Measurable (fun p : ℝ × ℂ => phiE e x p.2 p.1) :=
          Phi_continuous.measurable.comp
            ((hh_m.comp ((measurable_const.add measurable_snd).add ((hrotV_m e.1).comp measurable_fst))).prodMk
             ((hh_m.comp ((measurable_const.add measurable_snd).add ((hrotV_m e.2).comp measurable_fst))).prodMk
              (hq_m.comp ((((measurable_const.add measurable_snd).add ((hrotV_m e.1).comp measurable_fst)).add
                (measurable_const.mul ((hrotT_m e).comp measurable_fst)))))))
        exact measurable_const.mul (hjm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
      calc (2 * Real.pi)⁻¹ * ∫ θ in I2pi, (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ
          ≤ (2 * Real.pi)⁻¹ * ∫ _θ in I2pi, (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on
              (integrableOn_of_bdd hIoo_fin hm_θ
                (C := 2) (fun θ => by
                  have hnn : 0 ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e x y θ :=
                    mul_nonneg (by positivity)
                      (setIntegral_nonneg_of_ae (Eventually.of_forall fun y =>
                        Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 (apex e x y θ)).1))
                  exact abs_le.mpr ⟨by linarith, h1 θ⟩))
              (integrableOn_const (hs := hIoo_fin)) measurableSet_Ioo fun θ _ => h1 θ) (by positivity)
        _ = 2 := by rw [setIntegral_const, smul_eq_mul, hvol_I2pi, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    -- Bound `(π Rcurr²)⁻¹ * ∫ x in Bcurr, ZQ e x ≤ 225 * ε_prev` for every edge `e ∈ edges.toFinset`.
    have hZQ_bd : ∀ e ∈ Graham.Spindle.edges.toFinset,
        (Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, ZQ e x ≤ 225 * ε_prev := by
      intro e he
      have hunit : ‖Graham.Spindle.vertices e.2 - Graham.Spindle.vertices e.1‖ = 1 := by
        rw [norm_sub_rev]; exact Graham.Spindle.unit e (List.mem_toFinset.mp he)
      -- Swap `∫ x` with `∫ θ` and `∫ y`:
      let g_xθ : ℂ × ℝ → ℝ := fun q => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e q.1 y q.2)
      have hg_xθ_m : Measurable g_xθ :=
        measurable_const.mul ((hindQ_joint_m e).stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
      have hg_xθ_int : Integrable g_xθ ((volume.restrict Bcurr).prod (volume.restrict I2pi)) :=
        ⟨hg_xθ_m.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => (hindQ_01 _).1)))]
          calc (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, indQ (apex e q.1 y q.2)
              ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ _y in BA, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint_q_BA e q.1 q.2)
                  (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                  fun y _ => (hindQ_01 _).2) (by positivity)
            _ = 1 := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
                volume_ball_complex_toReal 0 hAi_pos, inv_mul_cancel₀ (by positivity)])⟩
      have hswap1 : ∫ x in Bcurr, ZQ e x = (2 * Real.pi)⁻¹ * ∫ θ in I2pi, ∫ x in Bcurr, g_xθ (x, θ) := by
        dsimp only [ZQ]; rw [integral_const_mul, MeasureTheory.integral_integral_swap hg_xθ_int]
      -- For each fixed `θ`, bound `∫ x in Bcurr, g_xθ (x, θ) ≤ volume.real (Bprev ∩ BadQPrev)`!
      have hinner_θ : ∀ θ ∈ I2pi, ∫ x in Bcurr, g_xθ (x, θ) ≤ volume.real (Bprev ∩ BadQPrev) := by
        intro θ _
        have hxy_m : Measurable (fun p : ℂ × ℂ => indQ (apex e p.1 p.2 θ)) :=
          hindQ_m.comp (((measurable_fst.add measurable_snd).add measurable_const).add measurable_const)
        have hxy_int : Integrable (fun p : ℂ × ℂ => indQ (apex e p.1 p.2 θ))
            ((volume.restrict Bcurr).prod (volume.restrict BA)) :=
          ⟨hxy_m.aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs]
              have h := hindQ_01 (apex e p.1 p.2 θ)
              exact abs_le.mpr ⟨by linarith [h.1], h.2⟩)⟩
        have hswap2 : ∫ x in Bcurr, g_xθ (x, θ) =
            (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, ∫ x in Bcurr, indQ (apex e x y θ) := by
          dsimp only [g_xθ]; rw [integral_const_mul, MeasureTheory.integral_integral_swap hxy_int]
        rw [hswap2]
        have hinner_y : ∀ y ∈ BA, ∫ x in Bcurr, indQ (apex e x y θ) ≤ volume.real (Bprev ∩ BadQPrev) := by
          intro y hy
          let off : ℂ := y + rotV e.1 θ + Complex.I * (S.H n : ℂ) * rotT e θ
          have hoff_norm : ‖off‖ ≤ 2 * S.H n := by
            have hy_lt : ‖y‖ < Ai := by simpa [BA, Metric.mem_ball, dist_zero_right] using hy
            have hv_le : ‖rotV e.1 θ‖ ≤ 2 := by
              dsimp only [rotV]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
              exact spindle_vertex_norm_le e.1
            have ht_eq : ‖rotT e θ‖ = 1 := by
              dsimp only [rotT]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, hunit]
            calc ‖off‖ ≤ ‖y + rotV e.1 θ‖ + ‖Complex.I * (S.H n : ℂ) * rotT e θ‖ := norm_add_le _ _
              _ ≤ (‖y‖ + ‖rotV e.1 θ‖) + (‖Complex.I‖ * ‖(S.H n : ℂ)‖ * ‖rotT e θ‖) := by
                  rw [norm_mul, norm_mul]; linarith [norm_add_le y (rotV e.1 θ)]
              _ = ‖y‖ + ‖rotV e.1 θ‖ + S.H n := by
                  rw [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hH.le, ht_eq]; ring
              _ ≤ Ai + 2 + S.H n := by linarith
              _ ≤ 2 * S.H n := by linarith
          have hsub : (fun x => x + off) '' Bcurr ⊆ Bprev := by
            rintro _ ⟨x, hx, rfl⟩
            change x + off ∈ Bprev; dsimp only [Bprev, Rprev]; rw [Metric.mem_ball, dist_zero_right]
            have hx_lt : ‖x‖ < Rcurr := by simpa [Bcurr, Metric.mem_ball, dist_zero_right] using hx
            calc ‖x + off‖ ≤ ‖x‖ + ‖off‖ := norm_add_le _ _
              _ < Rcurr + 2 * S.H n := by linarith
              _ = (15 - 2 * ((i - 1 : ℕ) : ℝ)) * S.H n := by dsimp only [Rcurr]; rw [hcoeff_prev]; ring
          have hcv : ∫ x in Bcurr, indQ (apex e x y θ) = ∫ z in (fun x => x + off) '' Bcurr, indQ z := by
            have heq_f : ∀ x, indQ (apex e x y θ) = indQ (x + off) := fun x => by
              dsimp only [apex, off]; congr 1; ring
            simp_rw [heq_f]
            have h := (measurePreserving_add_right volume off).setIntegral_preimage_emb
              (measurableEmbedding_addRight off) indQ ((fun x => x + off) '' Bcurr)
            rwa [Set.preimage_image_eq _ (add_left_injective off)] at h
          rw [hcv]
          calc ∫ z in (fun x => x + off) '' Bcurr, indQ z
              ≤ ∫ z in Bprev, indQ z :=
                setIntegral_mono_set (integrableOn_of_bdd measure_ball_lt_top.ne hindQ_m (C := 1)
                  (fun z => abs_le.mpr ⟨by linarith [(hindQ_01 z).1], (hindQ_01 z).2⟩))
                  (Eventually.of_forall fun z => (hindQ_01 z).1) (Eventually.of_forall fun z hz => hsub hz)
            _ = volume.real (Bprev ∩ BadQPrev) := by
                dsimp only [indQ]; rw [setIntegral_indicator hBadQPrev_m, setIntegral_const, smul_eq_mul, mul_one]
        calc (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, ∫ x in Bcurr, indQ (apex e x y θ)
            ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ _y in BA, volume.real (Bprev ∩ BadQPrev) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_on hxy_int.integral_prod_right
                (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet hinner_y)
                (by positivity)
          _ = volume.real (Bprev ∩ BadQPrev) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 hAi_pos,
                ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hvol_prev_le : volume.real (Bprev ∩ BadQPrev) / (Real.pi * Rprev ^ 2) < ε_prev := by
        have hsub_col : Bprev ∩ BadQPrev ⊆ {x ∈ Bprev | ∃ c : Fin 3, qAvg (S.H n) S.α (S.c n) (i - 1) k_mid c x < 3 / 7 - ε_prev} :=
          fun z ⟨hzB, hzQ⟩ => ⟨hzB, col, hzQ⟩
        have hle := measureReal_mono (μ := (volume : Measure ℂ)) hsub_col
          (lt_of_le_of_lt (measure_mono (μ := (volume : Measure ℂ)) (t := Bprev) (fun _ h => h.1))
            (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := (0 : ℂ)) (r := Rprev))).ne
        have hdiv := div_le_div_of_nonneg_right hle (show 0 ≤ Real.pi * Rprev ^ 2 by positivity)
        exact lt_of_le_of_lt hdiv hn_prev
      have hratio_le : Rprev ^ 2 / Rcurr ^ 2 ≤ 225 := by
        have hRprev_le : Rprev ≤ 15 * S.H n := by
          dsimp only [Rprev]; rw [hcoeff_prev]; nlinarith
        have hRcurr_ge : S.H n ≤ Rcurr := by
          dsimp only [Rcurr]; nlinarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Rprev - 15 * Rcurr)]
      calc (Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, ZQ e x
          = (Real.pi * Rcurr ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in I2pi, ∫ x in Bcurr, g_xθ (x, θ)) := by rw [hswap1]
        _ ≤ (Real.pi * Rcurr ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ _θ in I2pi, volume.real (Bprev ∩ BadQPrev)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            exact setIntegral_mono_on hg_xθ_int.integral_prod_right
              (integrableOn_const (hs := hIoo_fin)) measurableSet_Ioo hinner_θ
        _ = (Rprev ^ 2 / Rcurr ^ 2) * (volume.real (Bprev ∩ BadQPrev) / (Real.pi * Rprev ^ 2)) := by
            rw [setIntegral_const, smul_eq_mul, hvol_I2pi]
            have hRp : Rprev ≠ 0 := hRprev_pos.ne'
            have hRc : Rcurr ≠ 0 := hRcurr_pos.ne'
            field_simp [Real.pi_ne_zero, hRc, hRp]
        _ ≤ 225 * ε_prev :=
            mul_le_mul hratio_le hvol_prev_le.le (div_nonneg measureReal_nonneg (by positivity)) (by norm_num)
    -- Bound `(π Rcurr²)⁻¹ * ∫ x in Bcurr, ZPhi e x ≤ 900 * (δ² * γ² / 500000)` for every edge `e ∈ edges.toFinset`.
    have hZPhi_bd : ∀ e ∈ Graham.Spindle.edges.toFinset,
        (Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, ZPhi e x ≤ 900 * (δ ^ 2 * γ ^ 2 / 500000) := by
      intro e he
      have hunit : ‖Graham.Spindle.vertices e.2 - Graham.Spindle.vertices e.1‖ = 1 := by
        rw [norm_sub_rev]; exact Graham.Spindle.unit e (List.mem_toFinset.mp he)
      let g_xθ : ℂ × ℝ → ℝ := fun q => (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e q.1 y q.2
      have hg_xθ_m : Measurable g_xθ :=
        measurable_const.mul ((hphiE_joint_m e).stronglyMeasurable.integral_prod_right' (ν := volume.restrict BA)).measurable
      have hg_xθ_int : Integrable g_xθ ((volume.restrict Bcurr).prod (volume.restrict I2pi)) :=
        ⟨hg_xθ_m.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)))]
          calc (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, phiE e q.1 y q.2
              ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ _y in BA, (2 : ℝ) :=
                mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint_p_BA e q.1 q.2)
                  (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                  fun y _ => Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _)) (by positivity)
            _ = 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real,
                volume_ball_complex_toReal 0 hAi_pos, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])⟩
      have hswap1 : ∫ x in Bcurr, ZPhi e x = (2 * Real.pi)⁻¹ * ∫ θ in I2pi, ∫ x in Bcurr, g_xθ (x, θ) := by
        dsimp only [ZPhi]; rw [integral_const_mul, MeasureTheory.integral_integral_swap hg_xθ_int]
      let F_dir : ℂ → ℝ := fun u =>
        ∫ z in B30, Phi (h_fn z) (h_fn (z + u)) (q_prev (z + Complex.I * (S.H n : ℂ) * u))
      have hinner_θ : ∀ θ ∈ I2pi, ∫ x in Bcurr, g_xθ (x, θ) ≤ F_dir (rotT e θ) := by
        intro θ _
        have hxy_m : Measurable (fun p : ℂ × ℂ => phiE e p.1 p.2 θ) :=
          Phi_continuous.measurable.comp
            ((hh_m.comp ((measurable_fst.add measurable_snd).add measurable_const)).prodMk
             ((hh_m.comp ((measurable_fst.add measurable_snd).add measurable_const)).prodMk
              (hq_m.comp (((measurable_fst.add measurable_snd).add measurable_const).add measurable_const))))
        have hxy_int : Integrable (fun p : ℂ × ℂ => phiE e p.1 p.2 θ)
            ((volume.restrict Bcurr).prod (volume.restrict BA)) :=
          ⟨hxy_m.aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := 2) (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)]
              exact Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _))⟩
        have hswap2 : ∫ x in Bcurr, g_xθ (x, θ) =
            (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, ∫ x in Bcurr, phiE e x y θ := by
          dsimp only [g_xθ]; rw [integral_const_mul, MeasureTheory.integral_integral_swap hxy_int]
        rw [hswap2]
        have hinner_y : ∀ y ∈ BA, ∫ x in Bcurr, phiE e x y θ ≤ F_dir (rotT e θ) := by
          intro y hy
          let off : ℂ := y + rotV e.1 θ
          have hsub : (fun x => x + off) '' Bcurr ⊆ B30 := by
            rintro _ ⟨x, hx, rfl⟩
            change x + off ∈ B30; dsimp only [B30]; rw [Metric.mem_ball, dist_zero_right]
            have hx_lt : ‖x‖ < Rcurr := by simpa [Bcurr, Metric.mem_ball, dist_zero_right] using hx
            have hy_lt : ‖y‖ < Ai := by simpa [BA, Metric.mem_ball, dist_zero_right] using hy
            have hv_le : ‖rotV e.1 θ‖ ≤ 2 := by
              dsimp only [rotV]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
              exact spindle_vertex_norm_le e.1
            have hRcurr_le : Rcurr ≤ 13 * S.H n := by dsimp only [Rcurr]; nlinarith
            calc ‖x + off‖ ≤ ‖x‖ + ‖off‖ := norm_add_le _ _
              _ ≤ ‖x‖ + (‖y‖ + ‖rotV e.1 θ‖) := by linarith [norm_add_le y (rotV e.1 θ)]
              _ < 13 * S.H n + (Ai + 2) := by linarith
              _ ≤ 30 * S.H n := by linarith
          have heq_f : ∀ x, phiE e x y θ =
              Phi (h_fn (x + off)) (h_fn ((x + off) + rotT e θ))
                  (q_prev ((x + off) + Complex.I * (S.H n : ℂ) * rotT e θ)) := fun x => by
            dsimp only [phiE, apex, off, rotV, rotT]; congr 2 <;> ring
          have hcv : ∫ x in Bcurr, phiE e x y θ =
              ∫ z in (fun x => x + off) '' Bcurr,
                Phi (h_fn z) (h_fn (z + rotT e θ)) (q_prev (z + Complex.I * (S.H n : ℂ) * rotT e θ)) := by
            simp_rw [heq_f]
            have h := (measurePreserving_add_right volume off).setIntegral_preimage_emb
              (measurableEmbedding_addRight off)
              (fun z => Phi (h_fn z) (h_fn (z + rotT e θ)) (q_prev (z + Complex.I * (S.H n : ℂ) * rotT e θ)))
              ((fun x => x + off) '' Bcurr)
            rwa [Set.preimage_image_eq _ (add_left_injective off)] at h
          rw [hcv]
          exact setIntegral_mono_set
            (integrableOn_of_bdd measure_ball_lt_top.ne
              (Phi_continuous.measurable.comp
                (hh_m.prodMk ((hh_m.comp (measurable_id.add measurable_const)).prodMk
                  (hq_m.comp (measurable_id.add measurable_const)))))
              (C := 2) (fun z => by
                rw [abs_of_nonneg (Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)]
                exact Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _)))
            (Eventually.of_forall fun _ => Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)
            (Eventually.of_forall fun z hz => hsub hz)
        calc (Real.pi * Ai ^ 2)⁻¹ * ∫ y in BA, ∫ x in Bcurr, phiE e x y θ
            ≤ (Real.pi * Ai ^ 2)⁻¹ * ∫ _y in BA, F_dir (rotT e θ) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_on hxy_int.integral_prod_right
                (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet hinner_y)
                (by positivity)
          _ = F_dir (rotT e θ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 hAi_pos,
                ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hFdir_int : IntegrableOn (fun θ : ℝ => F_dir (rotT e θ)) I2pi volume := by
        have hm : Measurable (fun θ : ℝ => F_dir (rotT e θ)) := by
          have hj : Measurable (fun p : ℝ × ℂ =>
              Phi (h_fn p.2) (h_fn (p.2 + rotT e p.1)) (q_prev (p.2 + Complex.I * (S.H n : ℂ) * rotT e p.1))) :=
            Phi_continuous.measurable.comp
              ((hh_m.comp measurable_snd).prodMk
               ((hh_m.comp (measurable_snd.add ((hrotT_m e).comp measurable_fst))).prodMk
                (hq_m.comp (measurable_snd.add (measurable_const.mul ((hrotT_m e).comp measurable_fst))))))
          exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict B30)).measurable
        refine integrableOn_of_bdd hIoo_fin hm (C := 2 * (Real.pi * (30 * S.H n) ^ 2)) fun θ => by
          rw [abs_of_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1))]
          calc F_dir (rotT e θ) ≤ ∫ _z in B30, (2 : ℝ) :=
                setIntegral_mono_on (integrableOn_of_bdd measure_ball_lt_top.ne
                  (Phi_continuous.measurable.comp
                    (hh_m.prodMk ((hh_m.comp (measurable_id.add measurable_const)).prodMk
                      (hq_m.comp (measurable_id.add measurable_const)))))
                  (C := 2) (fun z => by
                    rw [abs_of_nonneg (Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)]
                    exact Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _)))
                  (integrableOn_const (hs := measure_ball_lt_top.ne)) Metric.isOpen_ball.measurableSet
                  fun _ _ => Phi_le_two (hh_01 _) (hh_01 _) (hq_01 _)
            _ = 2 * (Real.pi * (30 * S.H n) ^ 2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, volume_ball_complex_toReal 0 (by positivity)]; ring
      have hrot_eq : ∫ θ in I2pi, F_dir (rotT e θ) =
          ∫ θ in I2pi, F_dir (Complex.exp (Complex.I * (θ : ℂ))) := by
        have hcomm : ∀ θ : ℝ, rotT e θ = (Graham.Spindle.vertices e.2 - Graham.Spindle.vertices e.1) *
            Complex.exp (Complex.I * (θ : ℂ)) := fun θ => by dsimp only [rotT]; ring
        simp_rw [hcomm]
        exact setIntegral_Ioo_two_pi_mul_unit hunit
      have hratio_le : (30 * S.H n) ^ 2 / Rcurr ^ 2 ≤ 900 := by
        have hRcurr_ge : S.H n ≤ Rcurr := by dsimp only [Rcurr]; nlinarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Rcurr - S.H n)]
      calc (Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, ZPhi e x
          = (Real.pi * Rcurr ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in I2pi, ∫ x in Bcurr, g_xθ (x, θ)) := by rw [hswap1]
        _ ≤ (Real.pi * Rcurr ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in I2pi, F_dir (rotT e θ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (setIntegral_mono_on hg_xθ_int.integral_prod_right hFdir_int measurableSet_Ioo hinner_θ)
              (by positivity)) (by positivity)
        _ = (Real.pi * Rcurr ^ 2)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in I2pi, F_dir (Complex.exp (Complex.I * (θ : ℂ)))) := by
            rw [hrot_eq]
        _ = ((30 * S.H n) ^ 2 / Rcurr ^ 2) *
              ((1 / (Real.pi * (30 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
                ∫ θ in I2pi, F_dir (Complex.exp (Complex.I * (θ : ℂ)))) := by
            field_simp [Real.pi_ne_zero, hRcurr_pos.ne', hH.ne']
        _ ≤ 900 * (δ ^ 2 * γ ^ 2 / 500000) := by
            have hnn : 0 ≤ (1 / (Real.pi * (30 * S.H n) ^ 2)) * (1 / (2 * Real.pi)) *
                ∫ θ in I2pi, F_dir (Complex.exp (Complex.I * (θ : ℂ))) :=
              mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
                setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1)))
            exact mul_le_mul hratio_le (hn_eq7 col).le hnn (by norm_num)
    -- Markov on `BadB := {x ∈ Bcurr | 2/7 + δ < b_fn x}` using `hb_le_Z`!
    let BadB : Set ℂ := {x ∈ Bcurr | 2 / 7 + δ < b_fn x}
    have hBadB_m : MeasurableSet BadB :=
      Metric.isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hb_m)
    have hZ_int : IntegrableOn Z Bcurr volume :=
      integrable_finsetSum _ fun e _ => (hZQ_int e).add ((hZPhi_int e).const_mul _)
    have hZ_nn : ∀ x, 0 ≤ Z x := fun x => Finset.sum_nonneg fun e _ =>
      add_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
          mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => (hindQ_01 _).1)))))
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
          mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ =>
            Phi_nonneg (hh_01 _).1 (hh_01 _).1 (hq_01 _).1))))))
    have hmarkov : (δ / 2) * volume.real BadB ≤ ∫ x in Bcurr, Z x := by
      have h1 : (δ / 2) * volume.real BadB = ∫ _ in BadB, (δ / 2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      calc ∫ _ in BadB, (δ / 2 : ℝ)
          ≤ ∫ x in BadB, Z x :=
            setIntegral_mono_on
              (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top).ne))
              (IntegrableOn.mono_set hZ_int (fun _ h => h.1)) hBadB_m fun x ⟨hxB, hxgt⟩ => by
                have := hb_le_Z x hxB; linarith
        _ ≤ ∫ x in Bcurr, Z x :=
            setIntegral_mono_set hZ_int (Eventually.of_forall hZ_nn) (Eventually.of_forall fun _ h => h.1)
    have hint_Z : (Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, Z x ≤
        11 * (225 * ε_prev + (1 / γ ^ 2) * (900 * (δ ^ 2 * γ ^ 2 / 500000))) := by
      have hcard_edges : Graham.Spindle.edges.toFinset.card ≤ 11 := by decide
      have hint_Ze : ∀ e ∈ Graham.Spindle.edges.toFinset,
          IntegrableOn (fun x => ZQ e x + (1 / γ ^ 2) * ZPhi e x) Bcurr volume := fun e _ =>
        Integrable.add (hZQ_int e) ((hZPhi_int e).const_mul _)
      dsimp only [Z]
      rw [integral_finsetSum _ hint_Ze, Finset.mul_sum]
      calc ∑ e ∈ Graham.Spindle.edges.toFinset,
            (Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, (ZQ e x + (1 / γ ^ 2) * ZPhi e x)
          = ∑ e ∈ Graham.Spindle.edges.toFinset,
              (((Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, ZQ e x) +
               (1 / γ ^ 2) * ((Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, ZPhi e x)) :=
            Finset.sum_congr rfl fun e _ => by
              rw [integral_add (hZQ_int e) ((hZPhi_int e).const_mul (1 / γ ^ 2)),
                integral_const_mul (1 / γ ^ 2)]; ring
        _ ≤ ∑ _e ∈ Graham.Spindle.edges.toFinset,
              (225 * ε_prev + (1 / γ ^ 2) * (900 * (δ ^ 2 * γ ^ 2 / 500000))) :=
            Finset.sum_le_sum fun e he => add_le_add (hZQ_bd e he)
              (mul_le_mul_of_nonneg_left (hZPhi_bd e he) (show (0 : ℝ) ≤ 1 / γ ^ 2 by positivity))
        _ = (Graham.Spindle.edges.toFinset.card : ℝ) *
              (225 * ε_prev + (1 / γ ^ 2) * (900 * (δ ^ 2 * γ ^ 2 / 500000))) := by
            simp [Finset.sum_const]; ring
        _ ≤ 11 * (225 * ε_prev + (1 / γ ^ 2) * (900 * (δ ^ 2 * γ ^ 2 / 500000))) := by
            have hc : (Graham.Spindle.edges.toFinset.card : ℝ) ≤ 11 := by exact_mod_cast hcard_edges
            exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hsimp_rhs : (1 / γ ^ 2) * (900 * (δ ^ 2 * γ ^ 2 / 500000)) = 900 * δ ^ 2 / 500000 := by
      field_simp [hγ.ne']
    have hdiv_le : volume.real BadB / (Real.pi * Rcurr ^ 2) ≤
        (2 / δ) * (11 * (225 * (δ ^ 2 / 50000) + 900 * δ ^ 2 / 500000)) := by
      have h1 : volume.real BadB ≤ (2 / δ) * ∫ x in Bcurr, Z x := by
        have := mul_le_mul_of_nonneg_left hmarkov (show (0 : ℝ) ≤ 2 / δ by positivity)
        have hcan : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
        linarith [show (2 / δ) * ((δ / 2) * volume.real BadB) = volume.real BadB by rw [← mul_assoc, hcan, one_mul]]
      calc volume.real BadB / (Real.pi * Rcurr ^ 2)
          = (Real.pi * Rcurr ^ 2)⁻¹ * volume.real BadB := by rw [div_eq_inv_mul]
        _ ≤ (Real.pi * Rcurr ^ 2)⁻¹ * ((2 / δ) * ∫ x in Bcurr, Z x) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 / δ) * ((Real.pi * Rcurr ^ 2)⁻¹ * ∫ x in Bcurr, Z x) := by ring
        _ ≤ (2 / δ) * (11 * (225 * ε_prev + (1 / γ ^ 2) * (900 * (δ ^ 2 * γ ^ 2 / 500000)))) :=
            mul_le_mul_of_nonneg_left hint_Z (by positivity)
        _ = (2 / δ) * (11 * (225 * ε_prev + 900 * δ ^ 2 / 500000)) := by rw [hsimp_rhs]
        _ ≤ (2 / δ) * (11 * (225 * (δ ^ 2 / 50000) + 900 * δ ^ 2 / 500000)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
            linarith [mul_le_mul_of_nonneg_left hεp_sq (by norm_num : (0 : ℝ) ≤ 225)]
    have hnum : (2 / δ) * (11 * (225 * (δ ^ 2 / 50000) + 900 * δ ^ 2 / 500000)) < δ / 3 := by
      have heq : (2 / δ) * (11 * (225 * (δ ^ 2 / 50000) + 900 * δ ^ 2 / 500000)) = (693 / 5000) * δ := by
        field_simp [hδ.ne']; ring
      rw [heq]; linarith
    exact lt_of_le_of_lt hdiv_le hnum
  -- Part B: From `bAvg i k_mid col x ≤ 2/7 + δ` for all `col`, deduce `qAvg i k col x ≥ 3/7 - ε`!
  let Target : Set ℂ := {x ∈ Bcurr | ∃ col : Fin 3, qAvg (S.H n) S.α (S.c n) i k col x < 3 / 7 - ε}
  let BadB_col : Fin 3 → Set ℂ := fun col => {x ∈ Bcurr | 2 / 7 + δ < bAvg (S.H n) S.α (S.c n) i k_mid col x}
  have hsub : Target ⊆ ⋃ col : Fin 3, BadB_col col := by
    intro x ⟨hxB, col, hq_lt⟩
    by_contra hnot
    simp only [Set.mem_iUnion, BadB_col, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    -- Integrate `lK_ge_one_sub_gK_sum` over `B(x, Ai)`!
    have hpt : ∀ z : ℂ,
        1 - δ - ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z) ≤
        lK k (pAvg (S.H n) S.α (S.c n) i col z) := fun z =>
      lK_ge_one_sub_gK_sum hδ hδ1 hkk'
        (fun d => (pAvg_mem_Icc hH1 (S.hc_meas n) i d z).1)
        (sum_pAvg hH1 (S.hc_meas n) i z) col
    have hdisk_le :
        diskAvg Ai (fun z => 1 - δ - ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z)) x ≤
        qAvg (S.H n) S.α (S.c n) i k col x := by
      have hm_lhs : Measurable (fun z => 1 - δ - ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z)) :=
        measurable_const.sub (Finset.measurable_sum _ fun d _ =>
          (gK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) i d))
      have hm_rhs : Measurable (fun z => lK k (pAvg (S.H n) S.α (S.c n) i col z)) :=
        (lK_continuous k).measurable.comp (pAvg_measurable (S.hc_meas n) i col)
      refine diskAvg_mono hAi_pos (M := 4) hm_lhs hm_rhs
        (fun z => by
          have hs0 : 0 ≤ ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z) :=
            Finset.sum_nonneg fun d _ => (gK_mem_Icc k_mid _).1
          have hs2 : ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z) ≤ 2 := by
            calc _ ≤ ∑ _d ∈ Finset.univ.erase col, (1 : ℝ) := Finset.sum_le_sum fun d _ => (gK_mem_Icc k_mid _).2
              _ = 2 := by simp [Finset.card_erase_of_mem]
          exact abs_le.mpr ⟨by linarith [hδ1], by linarith [hδ]⟩)
        (fun z => by
          have hl := lK_mem_Icc k (pAvg (S.H n) S.α (S.c n) i col z)
          exact abs_le.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩)
        hpt x
    have hdisk_eq :
        diskAvg Ai (fun z => 1 - δ - ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z)) x =
        1 - δ - ∑ d ∈ Finset.univ.erase col, bAvg (S.H n) S.α (S.c n) i k_mid d x := by
      have hint_c : IntegrableOn (fun _y : ℂ => (1 - δ : ℝ)) BA volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hint_s : IntegrableOn (fun y => ∑ d ∈ Finset.univ.erase col,
          gK k_mid (pAvg (S.H n) S.α (S.c n) i d (x + y))) BA volume :=
        integrable_finsetSum _ fun d _ => by
          have hmd : Measurable (fun y : ℂ => gK k_mid (pAvg (S.H n) S.α (S.c n) i d (x + y))) :=
            ((gK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) i d)).comp
              (measurable_const.add measurable_id)
          exact integrableOn_of_bdd measure_ball_lt_top.ne hmd
            (C := 1) (fun y => by
              have hg := gK_mem_Icc k_mid (pAvg (S.H n) S.α (S.c n) i d (x + y))
              exact abs_le.mpr ⟨by linarith [hg.1], hg.2⟩)
      have heq1 : diskAvg Ai (fun z => 1 - δ - ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z)) x =
          diskAvg Ai (fun _ => 1 - δ) x -
          diskAvg Ai (fun z => ∑ d ∈ Finset.univ.erase col, gK k_mid (pAvg (S.H n) S.α (S.c n) i d z)) x := by
        unfold diskAvg; rw [← mul_sub, ← integral_sub hint_c hint_s]
      have hsum_avg := diskAvg_finsetSum (Finset.univ.erase col) (r := Ai) (M := 1)
        (f := fun d z => gK k_mid (pAvg (S.H n) S.α (S.c n) i d z))
        (fun d _ => (gK_continuous k_mid).measurable.comp (pAvg_measurable (S.hc_meas n) i d))
        (fun d _ z => by
          have hg := gK_mem_Icc k_mid (pAvg (S.H n) S.α (S.c n) i d z)
          exact abs_le.mpr ⟨by linarith [hg.1], hg.2⟩) x
      rw [heq1, diskAvg_const hAi_pos, hsum_avg]
      rfl
    rw [hdisk_eq] at hdisk_le
    have hsum_b : ∑ d ∈ Finset.univ.erase col, bAvg (S.H n) S.α (S.c n) i k_mid d x ≤ 2 * (2 / 7 + δ) := by
      calc _ ≤ ∑ _d ∈ Finset.univ.erase col, (2 / 7 + δ) := Finset.sum_le_sum fun d _ => hnot d hxB
        _ = 2 * (2 / 7 + δ) := by simp [Finset.card_erase_of_mem]; ring
    have hδ_le : δ ≤ ε / 10 := min_le_left _ _
    linarith
  have hU_fin : volume (⋃ col : Fin 3, BadB_col col) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (t := Bcurr) (Set.iUnion_subset fun _ _ h => h.1)) measure_ball_lt_top).ne
  have hmeas_le : volume.real Target ≤ ∑ col : Fin 3, volume.real (BadB_col col) :=
    le_trans (measureReal_mono hsub hU_fin) (measureReal_iUnion_fintype_le _)
  have hden_pos : 0 < Real.pi * Rcurr ^ 2 := by positivity
  calc volume.real Target / (Real.pi * Rcurr ^ 2)
      ≤ (∑ col : Fin 3, volume.real (BadB_col col)) / (Real.pi * Rcurr ^ 2) :=
        div_le_div_of_nonneg_right hmeas_le hden_pos.le
    _ = ∑ col : Fin 3, volume.real (BadB_col col) / (Real.pi * Rcurr ^ 2) := Finset.sum_div _ _ _
    _ < ∑ _col : Fin 3, (δ / 3) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun col _ => hb_bound col
    _ = δ := by simp [Finset.sum_const]; ring
    _ ≤ ε / 10 := min_le_left _ _
    _ < ε := by linarith

#print axioms InitialScaleSeq.stepProp_succ

/-- Level 7 conclusion on `B_1 = B(0, H)`: `q₇` is `≥ 3/7 - ε` off a small set in `B(0, H)`. -/
theorem InitialScaleSeq.stepProp_seven (S : InitialScaleSeq) : S.StepProp 7 := by
  have h0 := S.stepProp_zero
  have h1 := S.stepProp_succ (i := 1) (by omega) (by omega) h0
  have h2 := S.stepProp_succ (i := 2) (by omega) (by omega) h1
  have h3 := S.stepProp_succ (i := 3) (by omega) (by omega) h2
  have h4 := S.stepProp_succ (i := 4) (by omega) (by omega) h3
  have h5 := S.stepProp_succ (i := 5) (by omega) (by omega) h4
  exact S.stepProp_succ (i := 7) (by omega) (by omega) (S.stepProp_succ (i := 6) (by omega) (by omega) h5)

#print axioms InitialScaleSeq.stepProp_seven

/-- Final polynomial-scale contradiction:
there cannot exist a sequence of failing radii `s n ∈ [H_n⁻⁵, H_n⁻¹]` and thresholds `δ n → 0`
with proportion `≥ η > 0` in `B(0, H_n)` where some `P_{H_n^(1/10)} (rampL (δ n) ∘ p_{s n}^c) ≤ 2/5`. -/
theorem InitialScaleSeq.contradiction_of_failing_scale (S : InitialScaleSeq)
    {η : ℝ} (hη : 0 < η)
    {s δ : ℕ → ℝ}
    (hs_lo : ∀ n, (S.H n) ^ (-(5 : ℝ)) ≤ s n)
    (hs_hi : ∀ n, s n ≤ (S.H n) ^ (-(1 : ℝ)))
    (hδ_pos : ∀ n, 0 < δ n)
    (hδ_tendsto : Tendsto δ atTop (𝓝 0))
    (hfail : ∀ n, η ≤ volume.real {x ∈ Metric.ball (0 : ℂ) (S.H n) |
      ∃ col : Fin 3, diskAvg ((S.H n) ^ ((1 : ℝ) / 10))
        (fun z => rampL (δ n) (diskAvg (s n) (colorInd (S.c n) col) z)) x ≤ 2 / 5} /
      (Real.pi * (S.H n) ^ 2)) : False := by
  let ε_q : ℝ := min (η / 2) (1 / 100)
  have hεq : 0 < ε_q := by dsimp only [ε_q]; positivity
  obtain ⟨K₀, hK₀10, hK₀⟩ := S.stepProp_seven ε_q hεq
  have hq7 := hK₀ K₀ le_rfl
  let ε_l : ℝ := 1 / (K₀ : ℝ)
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  have hεl_pos : 0 < ε_l := by dsimp only [ε_l]; positivity
  -- Eventually `δ n ≤ ε_l`.
  have hδ_le : ∀ᶠ n in atTop, δ n ≤ ε_l := by
    filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hδ_tendsto) ε_l hεl_pos)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at hn
    exact hn.le
  -- Eventually the scale-comparison error `4 * (s n / H^(1/10)) + 4 * (r₇ / (ε_l * s n)) ≤ 1/100`.
  have herr_small : ∀ᶠ n in atTop,
      4 * (s n / (S.H n) ^ ((1 : ℝ) / 10)) +
      4 * (indRadius (S.H n) S.α 7 / (ε_l * s n)) ≤ 1 / 100 := by
    have h1 : Tendsto (fun n => 4 * ((S.H n) ^ (-((11 : ℝ) / 10)))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 10)).comp S.hH_tendsto).const_mul 4
    have h2 : Tendsto (fun n => (4 / ε_l) * ((S.H n) ^ (-(1 + S.α)))) atTop (𝓝 0) := by
      have hexp : 0 < 1 + S.α := by linarith [S.hα_mem.1]
      simpa using ((tendsto_rpow_neg_atTop hexp).comp S.hH_tendsto).const_mul (4 / ε_l)
    have h1ev := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp h1) (1 / 200) (by norm_num))
    have h2ev := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp h2) (1 / 200) (by norm_num))
    filter_upwards [h1ev, h2ev] with n hn1 hn2
    have hH : 0 < S.H n := by linarith [S.hH_ge n]
    have hs_pos : 0 < s n := lt_of_lt_of_le (Real.rpow_pos_of_pos hH _) (hs_lo n)
    have hterm1 : 4 * (s n / (S.H n) ^ ((1 : ℝ) / 10)) ≤ 4 * ((S.H n) ^ (-((11 : ℝ) / 10))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc s n / (S.H n) ^ ((1 : ℝ) / 10)
          ≤ (S.H n) ^ (-(1 : ℝ)) / (S.H n) ^ ((1 : ℝ) / 10) :=
            div_le_div_of_nonneg_right (hs_hi n) (Real.rpow_pos_of_pos hH _).le
        _ = (S.H n) ^ (-((11 : ℝ) / 10)) := by rw [← Real.rpow_sub hH]; congr 1; norm_num
    have hterm2 : 4 * (indRadius (S.H n) S.α 7 / (ε_l * s n)) ≤ (4 / ε_l) * ((S.H n) ^ (-(1 + S.α))) := by
      have hdiv : indRadius (S.H n) S.α 7 / s n ≤ (S.H n) ^ (-(1 + S.α)) := by
        calc indRadius (S.H n) S.α 7 / s n
            ≤ indRadius (S.H n) S.α 7 / (S.H n) ^ (-(5 : ℝ)) :=
              div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hH _).le (Real.rpow_pos_of_pos hH _) (hs_lo n)
          _ = (S.H n) ^ (-(1 + S.α)) := by
              unfold indRadius; rw [← Real.rpow_sub hH]; congr 1; push_cast; ring
      calc 4 * (indRadius (S.H n) S.α 7 / (ε_l * s n))
          = (4 / ε_l) * (indRadius (S.H n) S.α 7 / s n) := by ring
        _ ≤ (4 / ε_l) * ((S.H n) ^ (-(1 + S.α))) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn1 hn2
    linarith
  obtain ⟨n, hn_q7, hn_δ, hn_err⟩ := (hq7.and (hδ_le.and herr_small)).exists
  have hH : 0 < S.H n := by linarith [S.hH_ge n]
  have hs_pos : 0 < s n := lt_of_lt_of_le (Real.rpow_pos_of_pos hH _) (hs_lo n)
  have hr7_pos : 0 < indRadius (S.H n) S.α 7 := Real.rpow_pos_of_pos hH _
  have hR_pos : 0 < (S.H n) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hH _
  have h15_7 : (15 - 2 * ((7 : ℕ) : ℝ)) * S.H n = S.H n := by push_cast; ring
  rw [h15_7] at hn_q7
  -- Show the failing set is contained in `{x ∈ B(0, H_n) | ∃ col, qAvg 7 K₀ col x < 3/7 - ε_q}`!
  let FailSet : Set ℂ := {x ∈ Metric.ball (0 : ℂ) (S.H n) |
    ∃ col : Fin 3, diskAvg ((S.H n) ^ ((1 : ℝ) / 10))
      (fun z => rampL (δ n) (diskAvg (s n) (colorInd (S.c n) col) z)) x ≤ 2 / 5}
  let GoodComp : Set ℂ := {x ∈ Metric.ball (0 : ℂ) (S.H n) |
    ∃ col : Fin 3, qAvg (S.H n) S.α (S.c n) 7 K₀ col x < 3 / 7 - ε_q}
  have hsub : FailSet ⊆ GoodComp := by
    intro x ⟨hxB, col, hqs_le⟩
    refine ⟨hxB, col, ?_⟩
    have hA7 : outerRadius (S.H n) S.α 7 = (S.H n) ^ ((1 : ℝ) / 10) := by simp [outerRadius]
    have h1 : qAvg (S.H n) S.α (S.c n) 7 K₀ col x ≤
        diskAvg ((S.H n) ^ ((1 : ℝ) / 10)) (fun z => rampL ε_l (pAvg (S.H n) S.α (S.c n) 7 col z)) x := by
      unfold qAvg; rw [hA7]
      have hm1 : Measurable (fun z => lK K₀ (pAvg (S.H n) S.α (S.c n) 7 col z)) :=
        (lK_continuous K₀).measurable.comp (pAvg_measurable (S.hc_meas n) 7 col)
      have hm2 : Measurable (fun z => rampL ε_l (pAvg (S.H n) S.α (S.c n) 7 col z)) :=
        clamp_continuous.measurable.comp ((pAvg_measurable (S.hc_meas n) 7 col).div_const ε_l)
      exact diskAvg_mono hR_pos (M := 1) hm1 hm2
        (fun z => abs_le.mpr ⟨by linarith [(lK_mem_Icc K₀ (pAvg (S.H n) S.α (S.c n) 7 col z)).1],
                              (lK_mem_Icc K₀ (pAvg (S.H n) S.α (S.c n) 7 col z)).2⟩)
        (fun z => abs_le.mpr ⟨by linarith [(rampL_mem_Icc ε_l (pAvg (S.H n) S.α (S.c n) 7 col z)).1],
                              (rampL_mem_Icc ε_l (pAvg (S.H n) S.α (S.c n) 7 col z)).2⟩)
        (fun z => lK_le_rampL (by omega) hεl_pos le_rfl) x
    have h2 := diskAvg_rampL_scale_comparison hr7_pos hs_pos hR_pos hεl_pos
      (Graham.DiskAvg.colorInd_measurable (S.hc_meas n) col)
      (Graham.DiskAvg.colorInd_mem_Icc (S.c n) col) x
    have h3 : diskAvg ((S.H n) ^ ((1 : ℝ) / 10))
        (fun z => rampL ε_l (diskAvg (s n) (colorInd (S.c n) col) z)) x ≤
        diskAvg ((S.H n) ^ ((1 : ℝ) / 10))
          (fun z => rampL (δ n) (diskAvg (s n) (colorInd (S.c n) col) z)) x := by
      have hm1 : Measurable (fun z => rampL ε_l (diskAvg (s n) (colorInd (S.c n) col) z)) :=
        clamp_continuous.measurable.comp
          ((diskAvg_measurable (Graham.DiskAvg.colorInd_measurable (S.hc_meas n) col)).div_const ε_l)
      have hm2 : Measurable (fun z => rampL (δ n) (diskAvg (s n) (colorInd (S.c n) col) z)) :=
        clamp_continuous.measurable.comp
          ((diskAvg_measurable (Graham.DiskAvg.colorInd_measurable (S.hc_meas n) col)).div_const (δ n))
      refine diskAvg_mono hR_pos (M := 1) hm1 hm2
        (fun z => abs_le.mpr ⟨by linarith [(rampL_mem_Icc ε_l (diskAvg (s n) (colorInd (S.c n) col) z)).1],
                              (rampL_mem_Icc ε_l (diskAvg (s n) (colorInd (S.c n) col) z)).2⟩)
        (fun z => abs_le.mpr ⟨by linarith [(rampL_mem_Icc (δ n) (diskAvg (s n) (colorInd (S.c n) col) z)).1],
                              (rampL_mem_Icc (δ n) (diskAvg (s n) (colorInd (S.c n) col) z)).2⟩)
        (fun z => by
          unfold rampL clamp
          have hz_nn : 0 ≤ diskAvg (s n) (colorInd (S.c n) col) z :=
            diskAvg_nonneg hs_pos (fun w => (Graham.DiskAvg.colorInd_mem_Icc (S.c n) col w).1) z
          exact max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_left hz_nn (hδ_pos n) hn_δ))) x
    have hεq_100 : ε_q ≤ 1 / 100 := min_le_right _ _
    change qAvg (S.H n) S.α (S.c n) 7 K₀ col x < 3 / 7 - ε_q
    unfold pAvg at h1
    linarith
  have hle_vol : volume.real FailSet / (Real.pi * (S.H n) ^ 2) ≤
      volume.real GoodComp / (Real.pi * (S.H n) ^ 2) :=
    div_le_div_of_nonneg_right
      (measureReal_mono hsub (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) measure_ball_lt_top).ne)
      (by positivity)
  have hεq_η : ε_q ≤ η / 2 := min_le_left _ _
  linarith [hfail n]

#print axioms InitialScaleSeq.contradiction_of_failing_scale

end Graham.InitialScale
