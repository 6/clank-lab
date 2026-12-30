import Path
import Ramp
import Spindle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Appendices B and F.

This module proves:
1. Analytic properties of `Φ`, the linear ramp masks `l, g, e` (bridged to `TriangleRamp`),
   and compactness transfer of vanishing in mean.
2. `TriangleSpindle.Balanced` on the topological support `μ.support` of any Borel
   probability measure `μ` on a compact second-countable space.
3. Construction of the three compatible `TriangleSpindle.Stage (3/5)` witnesses from
   any limiting one-path probability law satisfying items 1–4, deriving `False` via
   `TriangleSpindle.noPath`.
4. Weak-limit extraction via Prokhorov compactness (`CompactSpace (ProbabilityMeasure PathSpace)`)
   showing that no sequence of finite-`H`, small-`η` one-path laws with vanishing error terms
   can exist.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace Graham.PathLimit

/-! ### 1. The penalty function Φ, compactness transfer, and ramp masks -/

/-- `Φ(a, b, c) = min(a, b, c) (a + b + c - 1)_+`. -/
def Phi (a b c : ℝ) : ℝ :=
  min a (min b c) * max 0 (a + b + c - 1)

theorem Phi_continuous : Continuous (fun p : ℝ × ℝ × ℝ => Phi p.1 p.2.1 p.2.2) := by
  unfold Phi
  fun_prop

theorem Phi_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ Phi a b c := by
  unfold Phi
  exact mul_nonneg (le_min ha (le_min hb hc)) (le_max_left 0 _)

theorem Phi_eq_zero_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Phi a b c = 0 ↔ a = 0 ∨ b = 0 ∨ c = 0 ∨ a + b + c ≤ 1 := by
  unfold Phi
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · rcases min_choice a (min b c) with h1 | h1
      · rw [h1] at h; exact Or.inl h
      · rw [h1] at h
        rcases min_choice b c with h2 | h2
        · rw [h2] at h; exact Or.inr (Or.inl h)
        · rw [h2] at h; exact Or.inr (Or.inr (Or.inl h))
    · have : a + b + c - 1 ≤ 0 := by
        have := le_max_right (0 : ℝ) (a + b + c - 1)
        linarith
      exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl | rfl | rfl | h)
    · left; exact min_eq_left (le_min hb hc)
    · left
      have : min (0 : ℝ) c = 0 := min_eq_left hc
      rw [this]; exact min_eq_right ha
    · left
      have : min b (0 : ℝ) = 0 := min_eq_right hb
      rw [this]; exact min_eq_right ha
    · right; exact max_eq_left (by linarith)

theorem Phi_eq_zero_iff_allowed {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Phi a b c = 0 ↔ TriangleRamp.Allowed 1 a b c := by
  rw [Phi_eq_zero_iff ha hb hc]
  rfl

/-- on `{0, 1}` indicators, `Φ(a, b, c) = 2 a b c`. -/
theorem Phi_indicators {a b c : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    Phi a b c = 2 * a * b * c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num [Phi]

/-- Compactness transfer: if `F ≥ 0` and `G` are
continuous on a compact set `K` and `F = 0 → G ≤ 0` on `K`, then for every `ε > 0`
there is `C ≥ 0` with `G ≤ ε + C * F` throughout `K`. -/
theorem compact_zero_transfer {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x ∈ K, 0 ≤ F x) (himpl : ∀ x ∈ K, F x = 0 → G x ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, G x ≤ ε + C * F x := by
  let S : Set X := K ∩ {x | ε ≤ G x}
  have hS : IsCompact S := hK.inter_right (isClosed_le continuous_const hG)
  rcases S.eq_empty_or_nonempty with hEmpty | hNe
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have hlt : G x < ε := by
      by_contra hge
      push Not at hge
      have : x ∈ S := ⟨hx, hge⟩
      rw [hEmpty] at this
      exact this
    linarith [hF0 x hx]
  · obtain ⟨x₀, hx₀S, hmin⟩ := hS.exists_isMinOn hNe hF.continuousOn
    obtain ⟨x₁, hx₁S, hmax⟩ := hS.exists_isMaxOn hNe hG.continuousOn
    have hm_pos : 0 < F x₀ := by
      have hge := hF0 x₀ hx₀S.1
      rcases hge.eq_or_lt with heq | hlt
      · have hle : ε ≤ G x₀ := hx₀S.2
        have := himpl x₀ hx₀S.1 heq.symm
        linarith
      · exact hlt
    let C : ℝ := max 0 (G x₁ / F x₀)
    refine ⟨C, le_max_left _ _, fun x hx => ?_⟩
    by_cases hGx : ε ≤ G x
    · have hxS : x ∈ S := ⟨hx, hGx⟩
      have hFx : F x₀ ≤ F x := hmin hxS
      have hGx1 : G x ≤ G x₁ := hmax hxS
      have hC : G x₁ / F x₀ ≤ C := le_max_right _ _
      have h1 : G x₁ ≤ C * F x₀ := (div_le_iff₀ hm_pos).mp hC
      have h2 : C * F x₀ ≤ C * F x := mul_le_mul_of_nonneg_left hFx (le_max_left _ _)
      linarith
    · push Not at hGx
      have : 0 ≤ C * F x := mul_nonneg (le_max_left _ _) (hF0 x hx)
      linarith

/-- Clamping to `[0, 1]`. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp_mem_Icc (x : ℝ) : clamp x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clamp_continuous : Continuous clamp := by
  unfold clamp; fun_prop

/-- the three linear ramp masks `l, g, e`. -/
def rampL (δ z : ℝ) : ℝ := clamp (z / δ)
def rampG (δ z : ℝ) : ℝ := clamp ((z - (1 - δ) / 2) / δ)
def rampE (δ z : ℝ) : ℝ := clamp ((z - (1 - δ)) / δ)

theorem rampL_mem_Icc (δ z : ℝ) : rampL δ z ∈ Set.Icc (0 : ℝ) 1 := clamp_mem_Icc _
theorem rampG_mem_Icc (δ z : ℝ) : rampG δ z ∈ Set.Icc (0 : ℝ) 1 := clamp_mem_Icc _
theorem rampE_mem_Icc (δ z : ℝ) : rampE δ z ∈ Set.Icc (0 : ℝ) 1 := clamp_mem_Icc _

theorem rampL_eq_min {δ z : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z) :
    rampL δ z = min 1 (z / δ) := by
  unfold rampL clamp
  exact max_eq_right (le_min (by norm_num) (div_nonneg hz hδ.le))

theorem clip_of_clamp {δ a : ℝ} (hδ : 0 < δ) :
    TriangleRamp.Clip δ a (2 * δ * clamp (a / (2 * δ))) := by
  have h2δ : 0 < 2 * δ := by positivity
  unfold TriangleRamp.Clip clamp
  rcases le_total a 0 with ha0 | ha0
  · have h1 : a / (2 * δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha0 h2δ.le
    have h2 : min 1 (a / (2 * δ)) = a / (2 * δ) := min_eq_right (by linarith)
    rw [h2, max_eq_left h1]
    exact ⟨by positivity, by linarith, Or.inl ⟨ha0, by ring⟩⟩
  · rcases le_total a (2 * δ) with ha1 | ha1
    · have h0 : 0 ≤ a / (2 * δ) := div_nonneg ha0 h2δ.le
      have h1 : a / (2 * δ) ≤ 1 := (div_le_one h2δ).mpr ha1
      rw [min_eq_right h1, max_eq_right h0]
      have eq : 2 * δ * (a / (2 * δ)) = a := mul_div_cancel₀ a h2δ.ne'
      rw [eq]
      exact ⟨ha0, ha1, Or.inr (Or.inl rfl)⟩
    · have h1 : 1 ≤ a / (2 * δ) := (one_le_div h2δ).mpr ha1
      rw [min_eq_left h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨by linarith, by linarith, Or.inr (Or.inr ⟨ha1, by ring⟩)⟩

theorem clip_rampL {δ z : ℝ} (hδ : 0 < δ) :
    TriangleRamp.Clip δ (2 * z) (2 * δ * rampL δ z) := by
  have h : 2 * z / (2 * δ) = z / δ := by field_simp
  simpa [rampL, h] using clip_of_clamp (a := 2 * z) hδ

theorem clip_rampG {δ z : ℝ} (hδ : 0 < δ) :
    TriangleRamp.Clip δ (2 * z - (1 - δ)) (2 * δ * rampG δ z) := by
  have h : (2 * z - (1 - δ)) / (2 * δ) = (z - (1 - δ) / 2) / δ := by field_simp
  simpa [rampG, h] using clip_of_clamp (a := 2 * z - (1 - δ)) hδ

theorem clip_rampE {δ z : ℝ} (hδ : 0 < δ) :
    TriangleRamp.Clip δ (2 * z - (2 - 2 * δ)) (2 * δ * rampE δ z) := by
  have h : (2 * z - (2 - 2 * δ)) / (2 * δ) = (z - (1 - δ)) / δ := by field_simp
  simpa [rampE, h] using clip_of_clamp (a := 2 * z - (2 - 2 * δ)) hδ

/-- `(g, g, l)` preserves `Φ = 0`. -/
theorem Phi_ramp_ggl {δ a b c : ℝ} (hδ : 0 < δ) (hsmall : 6 * δ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hPhi : Phi a b c = 0) :
    Phi (rampG δ a) (rampG δ b) (rampL δ c) = 0 := by
  have hall : TriangleRamp.Allowed 1 a b c := (Phi_eq_zero_iff_allowed ha hb hc).mp hPhi
  have h2 := TriangleRamp.two hδ hsmall hall (clip_rampG hδ) (clip_rampG hδ) (clip_rampL hδ)
  rw [Phi_eq_zero_iff (rampG_mem_Icc δ a).1 (rampG_mem_Icc δ b).1 (rampL_mem_Icc δ c).1]
  have h2δ : 0 < 2 * δ := by positivity
  rcases h2 with h | h | h | h
  · left; exact (mul_eq_zero.mp h).resolve_left h2δ.ne'
  · right; left; exact (mul_eq_zero.mp h).resolve_left h2δ.ne'
  · right; right; left; exact (mul_eq_zero.mp h).resolve_left h2δ.ne'
  · right; right; right; nlinarith

/-- `(e, l, l)` preserves `Φ = 0`. -/
theorem Phi_ramp_ell {δ a b c : ℝ} (hδ : 0 < δ) (hsmall : 6 * δ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hPhi : Phi a b c = 0) :
    Phi (rampE δ a) (rampL δ b) (rampL δ c) = 0 := by
  have hall : TriangleRamp.Allowed 1 a b c := (Phi_eq_zero_iff_allowed ha hb hc).mp hPhi
  have h1 := TriangleRamp.one hδ hsmall hall (clip_rampE hδ) (clip_rampL hδ) (clip_rampL hδ)
  rw [Phi_eq_zero_iff (rampE_mem_Icc δ a).1 (rampL_mem_Icc δ b).1 (rampL_mem_Icc δ c).1]
  have h2δ : 0 < 2 * δ := by positivity
  rcases h1 with h | h | h | h
  · left; exact (mul_eq_zero.mp h).resolve_left h2δ.ne'
  · right; left; exact (mul_eq_zero.mp h).resolve_left h2δ.ne'
  · right; right; left; exact (mul_eq_zero.mp h).resolve_left h2δ.ne'
  · right; right; right; nlinarith

/-- pointwise nonnegativity of the slack
`l(a) + g(b) + g(c) - 1 ≥ 0` on the probability simplex. -/
theorem ramp_slack_nonneg {δ a b c : ℝ} (hδ : 0 < δ) (hsum : a + b + c = 1) :
    1 ≤ rampL δ a + rampG δ b + rampG δ c := by
  have hs := TriangleRamp.slack hsum (clip_rampL hδ) (clip_rampG hδ) (clip_rampG hδ)
  nlinarith

/-- pointwise monotonicity `e(a) ≤ g(a)` and
gap bound `g(a) - e(a) ≤ S_b + S_c` on the simplex for `0 < δ < 1/6`. -/
theorem ramp_gap_le {δ a b c : ℝ} (hδ : 0 < δ) (hsmall : 6 * δ < 1) (hsum : a + b + c = 1) :
    rampE δ a ≤ rampG δ a ∧
      rampG δ a - rampE δ a ≤
        (rampL δ b + rampG δ a + rampG δ c - 1) +
        (rampL δ c + rampG δ a + rampG δ b - 1) := by
  have hg := TriangleRamp.gap hδ hsmall hsum
    (clip_rampG hδ) (clip_rampE hδ) (clip_rampL hδ) (clip_rampL hδ) (clip_rampG hδ) (clip_rampG hδ)
  constructor <;> nlinarith

/-! ### 2. Analytic `Balanced` on the support of a Borel probability measure -/

theorem nonempty_support_of_prob {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    Nonempty μ.support :=
  (μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)).to_subtype

section SupportBalanced

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Any continuous observable on a compact second-countable space is `Balanced`
at its expectation when restricted to the topological support `μ.support`. -/
theorem balanced_of_continuous [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) :
    TriangleSpindle.Balanced (fun w : μ.support => f w.1) (∫ x, f x ∂μ) := by
  set m : ℝ := ∫ x, f x ∂μ
  by_cases hall : ∀ w : μ.support, f w.1 = m
  · exact Or.inl hall
  right
  have hint_f : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_m : Integrable (fun _ : X => m) μ := integrable_const m
  constructor
  · by_contra hno
    push Not at hno
    have hge_ae : ∀ᵐ x ∂μ, 0 ≤ f x - m := by
      filter_upwards [μ.support_mem_ae] with x hx
      linarith [hno ⟨x, hx⟩]
    have hzero : ∫ x, (f x - m) ∂μ = 0 := by
      rw [integral_sub hint_f hint_m, integral_const, probReal_univ, one_smul]
      simp [m]
    have hae_eq : (fun x => f x - m) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hge_ae (hint_f.sub hint_m)).mp hzero
    have hae_mem : {x : X | f x = m} ∈ ae μ := by
      filter_upwards [hae_eq] with x hx
      exact sub_eq_zero.mp hx
    have hsub : μ.support ⊆ {x : X | f x = m} :=
      μ.support_subset_of_isClosed (isClosed_eq hf continuous_const) hae_mem
    exact hall (fun w => hsub w.2)
  · by_contra hno
    push Not at hno
    have hge_ae : ∀ᵐ x ∂μ, 0 ≤ m - f x := by
      filter_upwards [μ.support_mem_ae] with x hx
      linarith [hno ⟨x, hx⟩]
    have hzero : ∫ x, (m - f x) ∂μ = 0 := by
      rw [integral_sub hint_m hint_f, integral_const, probReal_univ, one_smul]
      simp [m]
    have hae_eq : (fun x => m - f x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hge_ae (hint_m.sub hint_f)).mp hzero
    have hae_mem : {x : X | f x = m} ∈ ae μ := by
      filter_upwards [hae_eq] with x hx
      exact (sub_eq_zero.mp hx).symm
    have hsub : μ.support ⊆ {x : X | f x = m} :=
      μ.support_subset_of_isClosed (isClosed_eq hf continuous_const) hae_mem
    exact hall (fun w => hsub w.2)

/-- A continuous nonnegative observable with integral `0` vanishes everywhere on `μ.support`. -/
theorem eq_zero_on_support_of_integral_eq_zero (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hint : ∫ x, f x ∂μ = 0) :
    ∀ w : μ.support, f w.1 = 0 := by
  have hint_f : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : f =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn) hint_f).mp hint
  have hsub : μ.support ⊆ {x : X | f x = 0} :=
    μ.support_subset_of_isClosed (isClosed_eq hf continuous_const) hae
  exact fun w => hsub w.2

end SupportBalanced

/-! ### 3. Three-stage one-path state space and `noPath` witnesses -/

/-- The closed unit interval `[0, 1]` as a compact metrizable space. -/
abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

/-- The eleven edges of the Moser spindle, matching `Graham.Spindle.edges`,
with distinguished edge `0 = (0, 1)` along which the one-path experiment descends. -/
def spindleEdge : Fin 11 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]

/-- Compact observable space for the one-path, three-stage experiment:
for each stage `j : Fin 3` and colour `c : Fin 3`, record
- the seven vertex weights `h : Fin 7 → [0, 1]`,
- vertex-0 masked weight `n0 ∈ [0, 1]`,
- vertex-1 masked weight `m1 ∈ [0, 1]`,
- the eleven apex weights `q : Fin 11 → [0, 1]` (with `q 0` on edge `0 → 1`). -/
abbrev StageObs : Type := (Fin 7 → UnitI) × UnitI × UnitI × (Fin 11 → UnitI)
abbrev PathSpace : Type := Fin 3 → Fin 3 → StageObs

instance : BorelSpace UnitI := Subtype.borelSpace _
instance : BorelSpace StageObs := inferInstance
instance : BorelSpace PathSpace := inferInstance

def obsH (ω : PathSpace) (j c : Fin 3) (i : Fin 7) : ℝ := ((ω j c).1 i : ℝ)
def obsN (ω : PathSpace) (j c : Fin 3) : ℝ := ((ω j c).2.1 : ℝ)
def obsM (ω : PathSpace) (j c : Fin 3) : ℝ := ((ω j c).2.2.1 : ℝ)
def obsQ (ω : PathSpace) (j c : Fin 3) (e : Fin 11) : ℝ := ((ω j c).2.2.2 e : ℝ)

lemma obsH_mem (ω : PathSpace) (j c : Fin 3) (i : Fin 7) : obsH ω j c i ∈ Set.Icc (0 : ℝ) 1 :=
  ((ω j c).1 i).2

lemma obsN_mem (ω : PathSpace) (j c : Fin 3) : obsN ω j c ∈ Set.Icc (0 : ℝ) 1 :=
  (ω j c).2.1.2

lemma obsM_mem (ω : PathSpace) (j c : Fin 3) : obsM ω j c ∈ Set.Icc (0 : ℝ) 1 :=
  (ω j c).2.2.1.2

lemma obsQ_mem (ω : PathSpace) (j c : Fin 3) (e : Fin 11) : obsQ ω j c e ∈ Set.Icc (0 : ℝ) 1 :=
  ((ω j c).2.2.2 e).2

lemma continuous_obsH (j c : Fin 3) (i : Fin 7) : Continuous (fun ω : PathSpace => obsH ω j c i) := by
  unfold obsH
  exact continuous_subtype_val.comp ((continuous_apply i).comp
    (continuous_fst.comp ((continuous_apply c).comp (continuous_apply j))))

lemma continuous_obsN (j c : Fin 3) : Continuous (fun ω : PathSpace => obsN ω j c) := by
  unfold obsN
  exact continuous_subtype_val.comp (continuous_fst.comp
    (continuous_snd.comp ((continuous_apply c).comp (continuous_apply j))))

lemma continuous_obsM (j c : Fin 3) : Continuous (fun ω : PathSpace => obsM ω j c) := by
  unfold obsM
  exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp ((continuous_apply c).comp (continuous_apply j)))))

lemma continuous_obsQ (j c : Fin 3) (e : Fin 11) : Continuous (fun ω : PathSpace => obsQ ω j c e) := by
  unfold obsQ
  exact continuous_subtype_val.comp ((continuous_apply e).comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp ((continuous_apply c).comp (continuous_apply j))))))

/-- Convert an outcome `ω : PathSpace` at stage `j` and colour `c` into a `TriangleSpindle.Trial ℝ`. -/
def toTrial (j c : Fin 3) (ω : PathSpace) : TriangleSpindle.Trial ℝ where
  a := obsH ω j c 0
  b := obsH ω j c 1
  n := obsN ω j c
  m := obsM ω j c
  q := obsQ ω j c 0
  s := obsH ω j c 0 + obsH ω j c 1 + obsH ω j c 2 + obsH ω j c 3 +
       obsH ω j c 4 + obsH ω j c 5 + obsH ω j c 6

lemma edge_of_Phi_eq_zero {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 < q)
    (hPhi : Phi u v q = 0) :
    TriangleSpindle.Edge (1 - q) u v := by
  rw [Phi_eq_zero_iff hu hv hq.le] at hPhi
  unfold TriangleSpindle.Edge
  rcases hPhi with rfl | rfl | hq0 | hsum
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · linarith
  · exact Or.inr (Or.inr (by linarith))

lemma edge_mono {t₁ t₂ u v : ℝ} (ht : t₁ ≤ t₂) (h : TriangleSpindle.Edge t₁ u v) :
    TriangleSpindle.Edge t₂ u v := by
  unfold TriangleSpindle.Edge at *
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (le_trans h ht))

/-- Closed limiting law for the one-path, three-stage experiment (Appendix B). -/
structure LimitingPathLaw (μ : Measure PathSpace) [IsProbabilityMeasure μ] where
  M : Fin 3 → Fin 3 → ℝ
  Q : Fin 4 → Fin 3 → ℝ
  root_bad : ∃ c0 : Fin 3, Q 0 c0 ≤ 2 / 5
  edge_hh : ∀ (j c : Fin 3) (e : Fin 11),
    ∀ᵐ ω ∂μ, Phi (obsH ω j c (spindleEdge e).1) (obsH ω j c (spindleEdge e).2) (obsQ ω j c e) = 0
  edge_nm : ∀ (j c : Fin 3),
    ∀ᵐ ω ∂μ, Phi (obsN ω j c) (obsM ω j c) (obsQ ω j c 0) = 0
  q_lower : ∀ (j c : Fin 3) (e : Fin 11),
    ∀ᵐ ω ∂μ, (2 : ℝ) / 5 ≤ obsQ ω j c e
  n_le_a : ∀ (j c : Fin 3),
    ∀ᵐ ω ∂μ, obsN ω j c ≤ obsH ω j c 0
  mean_h : ∀ (j c : Fin 3) (i : Fin 7),
    ∫ ω, obsH ω j c i ∂μ = M j c
  mean_m : ∀ (j c : Fin 3),
    ∫ ω, obsM ω j c ∂μ = Q ⟨j.1, by omega⟩ c
  mean_q : ∀ (j c : Fin 3),
    ∫ ω, obsQ ω j c 0 ∂μ = Q ⟨j.1 + 1, by omega⟩ c
  slack_nonneg : ∀ (j c : Fin 3),
    Q ⟨j.1, by omega⟩ c + (∑ b ∈ Finset.univ.erase c, M j b) ≥ 1
  gap_bound : ∀ (j c : Fin 3),
    ∫ ω, (obsH ω j c 0 - obsN ω j c) ∂μ ≤
      Q ⟨j.1, by omega⟩ 0 + Q ⟨j.1, by omega⟩ 1 + Q ⟨j.1, by omega⟩ 2 +
      2 * (M j 0 + M j 1 + M j 2) - 3

/-- Every point in `μ.support` satisfies `TriangleSpindle.Trial.OK` at `t = 3/5`. -/
theorem LimitingPathLaw.trial_ok {μ : Measure PathSpace} [IsProbabilityMeasure μ]
    (L : LimitingPathLaw μ) (j c : Fin 3) (w : μ.support) :
    (toTrial j c w.1).OK (3 / 5) := by
  have hPhi_hh : ∀ e : Fin 11,
      Phi (obsH w.1 j c (spindleEdge e).1) (obsH w.1 j c (spindleEdge e).2) (obsQ w.1 j c e) = 0 := by
    intro e
    have hcont : Continuous (fun ω : PathSpace =>
        Phi (obsH ω j c (spindleEdge e).1) (obsH ω j c (spindleEdge e).2) (obsQ ω j c e)) :=
      Phi_continuous.comp ((continuous_obsH j c _).prodMk
        ((continuous_obsH j c _).prodMk (continuous_obsQ j c e)))
    exact μ.support_subset_of_isClosed (isClosed_eq hcont continuous_const) (L.edge_hh j c e) w.2
  have hPhi_nm : Phi (obsN w.1 j c) (obsM w.1 j c) (obsQ w.1 j c 0) = 0 := by
    have hcont : Continuous (fun ω : PathSpace =>
        Phi (obsN ω j c) (obsM ω j c) (obsQ ω j c 0)) :=
      Phi_continuous.comp ((continuous_obsN j c).prodMk
        ((continuous_obsM j c).prodMk (continuous_obsQ j c 0)))
    exact μ.support_subset_of_isClosed (isClosed_eq hcont continuous_const) (L.edge_nm j c) w.2
  have hq_ge : ∀ e : Fin 11, (2 : ℝ) / 5 ≤ obsQ w.1 j c e := by
    intro e
    exact μ.support_subset_of_isClosed
      (isClosed_le continuous_const (continuous_obsQ j c e)) (L.q_lower j c e) w.2
  have hn_le : obsN w.1 j c ≤ obsH w.1 j c 0 :=
    μ.support_subset_of_isClosed
      (isClosed_le (continuous_obsN j c) (continuous_obsH j c 0)) (L.n_le_a j c) w.2
  have hedge : ∀ e : Fin 11,
      TriangleSpindle.Edge (1 - obsQ w.1 j c e)
        (obsH w.1 j c (spindleEdge e).1) (obsH w.1 j c (spindleEdge e).2) := by
    intro e
    exact edge_of_Phi_eq_zero (obsH_mem w.1 j c _).1 (obsH_mem w.1 j c _).1
      (by linarith [hq_ge e]) (hPhi_hh e)
  have hedge35 : ∀ e : Fin 11,
      TriangleSpindle.Edge (3 / 5)
        (obsH w.1 j c (spindleEdge e).1) (obsH w.1 j c (spindleEdge e).2) := by
    intro e
    exact edge_mono (by linarith [hq_ge e]) (hedge e)
  have hnm_edge : TriangleSpindle.Edge (1 - obsQ w.1 j c 0) (obsN w.1 j c) (obsM w.1 j c) :=
    edge_of_Phi_eq_zero (obsN_mem w.1 j c).1 (obsM_mem w.1 j c).1
      (by linarith [hq_ge 0]) hPhi_nm
  refine ⟨by norm_num, hn_le, by dsimp only [toTrial]; linarith [hq_ge 0], hedge 0, hnm_edge,
    obsH w.1 j c 2, obsH w.1 j c 3, obsH w.1 j c 4, obsH w.1 j c 5, obsH w.1 j c 6,
    rfl, (obsH_mem w.1 j c 0).2, (obsH_mem w.1 j c 1).2, (obsH_mem w.1 j c 2).2,
    (obsH_mem w.1 j c 3).2, (obsH_mem w.1 j c 4).2, (obsH_mem w.1 j c 5).2,
    (obsH_mem w.1 j c 6).2,
    hedge35 1, hedge35 2, hedge35 3, hedge35 4, hedge35 5,
    hedge35 6, hedge35 7, hedge35 8, hedge35 9, hedge35 10⟩

/-- Construct `TriangleSpindle.Step` at stage `j` and colour `c` from a `LimitingPathLaw`. -/
theorem LimitingPathLaw.step {μ : Measure PathSpace} [IsProbabilityMeasure μ]
    (L : LimitingPathLaw μ) (j c : Fin 3) :
    TriangleSpindle.Step (3 / 5) (L.M j c) (L.Q ⟨j.1, by omega⟩ c) (L.Q ⟨j.1 + 1, by omega⟩ c)
      (L.Q ⟨j.1, by omega⟩ 0 + L.Q ⟨j.1, by omega⟩ 1 + L.Q ⟨j.1, by omega⟩ 2 +
       2 * (L.M j 0 + L.M j 1 + L.M j 2) - 3) := by
  let r : ℝ := ∫ ω, (obsH ω j c 0 - obsN ω j c) ∂μ
  refine ⟨μ.support, nonempty_support_of_prob μ, fun w => toTrial j c w.1, r,
    fun w => L.trial_ok j c w, L.gap_bound j c, ?_, ?_, ?_, ?_⟩
  · -- Balanced (10 * s) (70 * M)
    have hcont : Continuous (fun ω : PathSpace => 10 * (toTrial j c ω).s) := by
      unfold toTrial
      exact continuous_const.mul ((((((continuous_obsH j c 0).add (continuous_obsH j c 1)).add
        (continuous_obsH j c 2)).add (continuous_obsH j c 3)).add
        (continuous_obsH j c 4)).add (continuous_obsH j c 5) |>.add (continuous_obsH j c 6))
    have hint_h : ∀ i : Fin 7, Integrable (fun ω : PathSpace => obsH ω j c i) μ := fun i =>
      (continuous_obsH j c i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmean : ∫ ω, 10 * (toTrial j c ω).s ∂μ = 70 * L.M j c := by
      have hsum : (fun ω : PathSpace => (toTrial j c ω).s) =
          fun ω => ∑ i : Fin 7, obsH ω j c i := by
        ext ω
        simp only [toTrial, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        norm_num
        ring
      rw [integral_const_mul, hsum, integral_finsetSum _ (fun i _ => hint_h i)]
      simp only [L.mean_h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← hmean]
    exact balanced_of_continuous μ hcont
  · -- Balanced (5 * q) (5 * N)
    have hcont : Continuous (fun ω : PathSpace => 5 * (toTrial j c ω).q) :=
      continuous_const.mul (continuous_obsQ j c 0)
    have hmean : ∫ ω, 5 * (toTrial j c ω).q ∂μ = 5 * L.Q ⟨j.1 + 1, by omega⟩ c := by
      dsimp only [toTrial]
      rw [integral_const_mul, L.mean_q j c]
    rw [← hmean]
    exact balanced_of_continuous μ hcont
  · -- Balanced (10 * m) (10 * Q)
    have hcont : Continuous (fun ω : PathSpace => 10 * (toTrial j c ω).m) :=
      continuous_const.mul (continuous_obsM j c)
    have hmean : ∫ ω, 10 * (toTrial j c ω).m ∂μ = 10 * L.Q ⟨j.1, by omega⟩ c := by
      dsimp only [toTrial]
      rw [integral_const_mul, L.mean_m j c]
    rw [← hmean]
    exact balanced_of_continuous μ hcont
  · -- Balanced (n - a) (-r)
    have hcont : Continuous (fun ω : PathSpace => (toTrial j c ω).n - (toTrial j c ω).a) :=
      (continuous_obsN j c).sub (continuous_obsH j c 0)
    have hmean : ∫ ω, ((toTrial j c ω).n - (toTrial j c ω).a) ∂μ = -r := by
      dsimp only [toTrial, r]
      rw [← integral_neg]
      congr 1; ext ω; ring
    rw [← hmean]
    exact balanced_of_continuous μ hcont

/-- Construct `TriangleSpindle.Stage` at stage `j` under any colour permutation `π`. -/
theorem LimitingPathLaw.stage {μ : Measure PathSpace} [IsProbabilityMeasure μ]
    (L : LimitingPathLaw μ) (π : Equiv.Perm (Fin 3)) (j : Fin 3) :
    TriangleSpindle.Stage (3 / 5)
      (L.Q ⟨j.1, by omega⟩ (π 0)) (L.Q ⟨j.1, by omega⟩ (π 1)) (L.Q ⟨j.1, by omega⟩ (π 2))
      (L.Q ⟨j.1 + 1, by omega⟩ (π 0)) (L.Q ⟨j.1 + 1, by omega⟩ (π 1)) (L.Q ⟨j.1 + 1, by omega⟩ (π 2)) := by
  have hsum_eq (f : Fin 3 → ℝ) : f (π 0) + f (π 1) + f (π 2) = f 0 + f 1 + f 2 := by
    have h1 : ∑ c : Fin 3, f (π c) = ∑ c : Fin 3, f c := Equiv.sum_comp π f
    simpa [Fin.sum_univ_three] using h1
  have herase (k : Fin 3) (f : Fin 3 → ℝ) :
      ∑ b ∈ Finset.univ.erase (π k), f b =
        ∑ i ∈ Finset.univ.erase k, f (π i) := by
    have hsum : ∑ i : Fin 3, f (π i) = ∑ b : Fin 3, f b := Equiv.sum_comp π f
    have h1 : f (π k) + ∑ b ∈ Finset.univ.erase (π k), f b = ∑ b : Fin 3, f b :=
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ (π k))
    have h2 : f (π k) + ∑ i ∈ Finset.univ.erase k, f (π i) = ∑ i : Fin 3, f (π i) :=
      Finset.add_sum_erase Finset.univ (fun i => f (π i)) (Finset.mem_univ k)
    linarith
  have hs0 : L.Q ⟨j.1, by omega⟩ (π 0) + L.M j (π 1) + L.M j (π 2) ≥ 1 := by
    have h := L.slack_nonneg j (π 0)
    rw [herase 0 (L.M j)] at h
    have he : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [he, Finset.sum_pair (by decide)] at h
    linarith
  have hs1 : L.Q ⟨j.1, by omega⟩ (π 1) + L.M j (π 0) + L.M j (π 2) ≥ 1 := by
    have h := L.slack_nonneg j (π 1)
    rw [herase 1 (L.M j)] at h
    have he : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [he, Finset.sum_pair (by decide)] at h
    linarith
  have hs2 : L.Q ⟨j.1, by omega⟩ (π 2) + L.M j (π 0) + L.M j (π 1) ≥ 1 := by
    have h := L.slack_nonneg j (π 2)
    rw [herase 2 (L.M j)] at h
    have he : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [he, Finset.sum_pair (by decide)] at h
    linarith
  have hL :
      L.Q ⟨j.1, by omega⟩ 0 + L.Q ⟨j.1, by omega⟩ 1 + L.Q ⟨j.1, by omega⟩ 2 +
        2 * (L.M j 0 + L.M j 1 + L.M j 2) - 3 =
      L.Q ⟨j.1, by omega⟩ (π 0) + L.Q ⟨j.1, by omega⟩ (π 1) + L.Q ⟨j.1, by omega⟩ (π 2) +
        2 * (L.M j (π 0) + L.M j (π 1) + L.M j (π 2)) - 3 := by
    rw [hsum_eq (L.Q ⟨j.1, by omega⟩), hsum_eq (L.M j)]
  refine ⟨L.M j (π 0), L.M j (π 1), L.M j (π 2),
    L.Q ⟨j.1, by omega⟩ (π 0) + L.Q ⟨j.1, by omega⟩ (π 1) + L.Q ⟨j.1, by omega⟩ (π 2) +
      2 * (L.M j (π 0) + L.M j (π 1) + L.M j (π 2)) - 3,
    hs0, hs1, hs2, rfl, ?_, ?_, ?_⟩
  · rw [← hL]; exact L.step j (π 0)
  · rw [← hL]; exact L.step j (π 1)
  · rw [← hL]; exact L.step j (π 2)

/-- no limiting probability law can satisfy items 1–4. -/
theorem LimitingPathLaw.contradiction {μ : Measure PathSpace} [IsProbabilityMeasure μ]
    (L : LimitingPathLaw μ) : False := by
  obtain ⟨c0, hc0⟩ := L.root_bad
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 c0
  have h0 := L.stage π 0
  have h1 := L.stage π 1
  have h2 := L.stage π 2
  have hbad : 5 * L.Q 0 (π 0) ≤ 2 := by
    simp only [π, Equiv.swap_apply_left]
    linarith
  exact TriangleSpindle.noPath h0 h1 h2 hbad

/-! ### 4. Prokhorov weak-limit extraction from finite-`H`, small-`η` sequences -/

/-- A sequence of approximate one-path laws `(μ_n, M_n, Q_n)` whose errors vanish as `n → ∞`.
This directly captures the diagonal limit (first `H → ∞`, then `η → 0`) in Appendix B. -/
structure ApproxPathSeq where
  μ : ℕ → ProbabilityMeasure PathSpace
  M : ℕ → Fin 3 → Fin 3 → UnitI
  Q : ℕ → Fin 4 → Fin 3 → UnitI
  c0 : Fin 3
  root_bad : ∀ᶠ n in atTop, (Q n 0 c0 : ℝ) ≤ 2 / 5 + (1 / (n + 1 : ℝ))
  edge_hh_tendsto : ∀ (j c : Fin 3) (e : Fin 11),
    Tendsto (fun n => ∫ ω, Phi (obsH ω j c (spindleEdge e).1)
      (obsH ω j c (spindleEdge e).2) (obsQ ω j c e) ∂(μ n : Measure PathSpace))
      atTop (𝓝 0)
  edge_nm_tendsto : ∀ (j c : Fin 3),
    Tendsto (fun n => ∫ ω, Phi (obsN ω j c) (obsM ω j c) (obsQ ω j c 0)
      ∂(μ n : Measure PathSpace)) atTop (𝓝 0)
  q_deficit_tendsto : ∀ (j c : Fin 3) (e : Fin 11),
    Tendsto (fun n => ∫ ω, max 0 ((2 : ℝ) / 5 - obsQ ω j c e)
      ∂(μ n : Measure PathSpace)) atTop (𝓝 0)
  n_excess_tendsto : ∀ (j c : Fin 3),
    Tendsto (fun n => ∫ ω, max 0 (obsN ω j c - obsH ω j c 0)
      ∂(μ n : Measure PathSpace)) atTop (𝓝 0)
  mean_h_tendsto : ∀ (j c : Fin 3) (i : Fin 7),
    Tendsto (fun n => (∫ ω, obsH ω j c i ∂(μ n : Measure PathSpace)) - (M n j c : ℝ))
      atTop (𝓝 0)
  mean_m_tendsto : ∀ (j c : Fin 3),
    Tendsto (fun n => (∫ ω, obsM ω j c ∂(μ n : Measure PathSpace)) - (Q n ⟨j.1, by omega⟩ c : ℝ))
      atTop (𝓝 0)
  mean_q_tendsto : ∀ (j c : Fin 3),
    Tendsto (fun n => (∫ ω, obsQ ω j c 0 ∂(μ n : Measure PathSpace)) -
      (Q n ⟨j.1 + 1, by omega⟩ c : ℝ)) atTop (𝓝 0)
  slack_tendsto : ∀ (j c : Fin 3),
    Tendsto (fun n => max 0 (1 - ((Q n ⟨j.1, by omega⟩ c : ℝ) +
      ∑ b ∈ Finset.univ.erase c, (M n j b : ℝ)))) atTop (𝓝 0)
  gap_tendsto : ∀ (j c : Fin 3),
    Tendsto (fun n => max 0 ((∫ ω, (obsH ω j c 0 - obsN ω j c) ∂(μ n : Measure PathSpace)) -
      ((Q n ⟨j.1, by omega⟩ 0 : ℝ) + (Q n ⟨j.1, by omega⟩ 1 : ℝ) + (Q n ⟨j.1, by omega⟩ 2 : ℝ) +
       2 * ((M n j 0 : ℝ) + (M n j 1 : ℝ) + (M n j 2 : ℝ)) - 3))) atTop (𝓝 0)

/-- Clean cluster-point uniqueness in a `T2Space`: if `a` is a cluster point of `x`
and `F ∘ x → L` for continuous `F`, then `F a = L`. -/
lemma eq_of_mapClusterPt_of_tendsto {α : Type*} [TopologicalSpace α]
    {x : ℕ → α} {a : α} (hclust : MapClusterPt a atTop x)
    {F : α → ℝ} (hF : Continuous F) {L : ℝ} (htend : Tendsto (fun n => F (x n)) atTop (𝓝 L)) :
    F a = L := by
  have h1 : ClusterPt (F a) (map (fun n => F (x n)) atTop) :=
    hclust.map hF.continuousAt tendsto_map
  have h2 : ClusterPt (F a) (𝓝 L) := h1.mono htend
  exact eq_of_nhds_neBot h2

/-- If `a` is a cluster point of `x` and `F (x n) ≤ g n` eventually with `g n → L`, then `F a ≤ L`. -/
lemma le_of_mapClusterPt_of_eventually_le {α : Type*} [TopologicalSpace α]
    {x : ℕ → α} {a : α} (hclust : MapClusterPt a atTop x)
    {F : α → ℝ} (hF : Continuous F) {g : ℕ → ℝ} {L : ℝ}
    (hle : ∀ᶠ n in atTop, F (x n) ≤ g n) (hg : Tendsto g atTop (𝓝 L)) :
    F a ≤ L := by
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (F a - L) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hU : {y : α | L + ε < F y} ∈ 𝓝 a :=
    (isOpen_lt continuous_const hF).mem_nhds (show L + ε < F a by dsimp only [ε]; linarith)
  have hfreq : ∃ᶠ n in atTop, L + ε < F (x n) :=
    (mapClusterPt_iff_frequently.mp hclust) _ hU
  have hev : ∀ᶠ n in atTop, g n < L + ε :=
    hg.eventually (Iio_mem_nhds (by linarith))
  have hboth : ∃ᶠ n in atTop, L + ε < F (x n) ∧ F (x n) ≤ g n ∧ g n < L + ε :=
    hfreq.and_eventually (hle.and hev)
  obtain ⟨n, h1, h2, h3⟩ := hboth.exists
  linarith

/-- Compact product state space for the Prokhorov extraction in `ApproxPathSeq.contradiction`. -/
abbrev ApproxState : Type :=
  ProbabilityMeasure PathSpace × (Fin 3 → Fin 3 → UnitI) × (Fin 4 → Fin 3 → UnitI)

/-- Prokhorov weak-limit contradiction: no sequence of approximate one-path laws with
vanishing errors can exist. -/
theorem ApproxPathSeq.contradiction (S : ApproxPathSeq) : False := by
  let seq : ℕ → ApproxState := fun n => (S.μ n, S.M n, S.Q n)
  obtain ⟨⟨μ₀, M₀, Q₀⟩, _, hclust⟩ :=
    isCompact_univ.exists_mapClusterPt (f := atTop) (u := seq) (by simp)
  have hcont_int (f : PathSpace → ℝ) (hf : Continuous f) :
      Continuous (fun st : ApproxState => ∫ ω, f ω ∂(st.1 : Measure PathSpace)) := by
    let g : C(PathSpace, ℝ) := ⟨f, hf⟩
    have hc : Continuous (fun μ : ProbabilityMeasure PathSpace => ∫ ω, g ω ∂(μ : Measure PathSpace)) :=
      (ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mp continuous_id) g
    exact hc.comp continuous_fst
  have hcont_M (j c : Fin 3) : Continuous (fun st : ApproxState => (st.2.1 j c : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply c).comp
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
  have hcont_Q (j : Fin 4) (c : Fin 3) : Continuous (fun st : ApproxState => (st.2.2 j c : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply c).comp
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd)))
  have hroot : (Q₀ 0 S.c0 : ℝ) ≤ 2 / 5 := by
    have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / 5 + 1 / (n + 1 : ℝ)) atTop (𝓝 (2 / 5)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    exact le_of_mapClusterPt_of_eventually_le hclust (hcont_Q 0 S.c0) S.root_bad hinv
  have hedge_hh : ∀ (j c : Fin 3) (e : Fin 11),
      ∀ᵐ ω ∂(μ₀ : Measure PathSpace),
        Phi (obsH ω j c (spindleEdge e).1) (obsH ω j c (spindleEdge e).2) (obsQ ω j c e) = 0 := by
    intro j c e
    let f : PathSpace → ℝ := fun ω =>
      Phi (obsH ω j c (spindleEdge e).1) (obsH ω j c (spindleEdge e).2) (obsQ ω j c e)
    have hf : Continuous f :=
      Phi_continuous.comp ((continuous_obsH j c _).prodMk
        ((continuous_obsH j c _).prodMk (continuous_obsQ j c e)))
    have h0 : ∫ ω, f ω ∂(μ₀ : Measure PathSpace) = 0 :=
      eq_of_mapClusterPt_of_tendsto hclust (hcont_int f hf) (S.edge_hh_tendsto j c e)
    have hnn : ∀ ω, 0 ≤ f ω := fun ω =>
      Phi_nonneg (obsH_mem ω j c _).1 (obsH_mem ω j c _).1 (obsQ_mem ω j c e).1
    have hsupp := eq_zero_on_support_of_integral_eq_zero (μ₀ : Measure PathSpace) hf hnn h0
    filter_upwards [(μ₀ : Measure PathSpace).support_mem_ae] with ω hω using hsupp ⟨ω, hω⟩
  have hedge_nm : ∀ (j c : Fin 3),
      ∀ᵐ ω ∂(μ₀ : Measure PathSpace), Phi (obsN ω j c) (obsM ω j c) (obsQ ω j c 0) = 0 := by
    intro j c
    let f : PathSpace → ℝ := fun ω => Phi (obsN ω j c) (obsM ω j c) (obsQ ω j c 0)
    have hf : Continuous f :=
      Phi_continuous.comp ((continuous_obsN j c).prodMk
        ((continuous_obsM j c).prodMk (continuous_obsQ j c 0)))
    have h0 : ∫ ω, f ω ∂(μ₀ : Measure PathSpace) = 0 :=
      eq_of_mapClusterPt_of_tendsto hclust (hcont_int f hf) (S.edge_nm_tendsto j c)
    have hnn : ∀ ω, 0 ≤ f ω := fun ω =>
      Phi_nonneg (obsN_mem ω j c).1 (obsM_mem ω j c).1 (obsQ_mem ω j c 0).1
    have hsupp := eq_zero_on_support_of_integral_eq_zero (μ₀ : Measure PathSpace) hf hnn h0
    filter_upwards [(μ₀ : Measure PathSpace).support_mem_ae] with ω hω using hsupp ⟨ω, hω⟩
  have hq_lower : ∀ (j c : Fin 3) (e : Fin 11),
      ∀ᵐ ω ∂(μ₀ : Measure PathSpace), (2 : ℝ) / 5 ≤ obsQ ω j c e := by
    intro j c e
    let f : PathSpace → ℝ := fun ω => max 0 ((2 : ℝ) / 5 - obsQ ω j c e)
    have hf : Continuous f := continuous_const.max (continuous_const.sub (continuous_obsQ j c e))
    have h0 : ∫ ω, f ω ∂(μ₀ : Measure PathSpace) = 0 :=
      eq_of_mapClusterPt_of_tendsto hclust (hcont_int f hf) (S.q_deficit_tendsto j c e)
    have hsupp := eq_zero_on_support_of_integral_eq_zero (μ₀ : Measure PathSpace) hf
      (fun _ => le_max_left _ _) h0
    filter_upwards [(μ₀ : Measure PathSpace).support_mem_ae] with ω hω
    have := hsupp ⟨ω, hω⟩
    have hle : (2 : ℝ) / 5 - obsQ ω j c e ≤ 0 := by
      have := le_max_right (0 : ℝ) ((2 : ℝ) / 5 - obsQ ω j c e)
      linarith
    linarith
  have hn_le_a : ∀ (j c : Fin 3),
      ∀ᵐ ω ∂(μ₀ : Measure PathSpace), obsN ω j c ≤ obsH ω j c 0 := by
    intro j c
    let f : PathSpace → ℝ := fun ω => max 0 (obsN ω j c - obsH ω j c 0)
    have hf : Continuous f := continuous_const.max ((continuous_obsN j c).sub (continuous_obsH j c 0))
    have h0 : ∫ ω, f ω ∂(μ₀ : Measure PathSpace) = 0 :=
      eq_of_mapClusterPt_of_tendsto hclust (hcont_int f hf) (S.n_excess_tendsto j c)
    have hsupp := eq_zero_on_support_of_integral_eq_zero (μ₀ : Measure PathSpace) hf
      (fun _ => le_max_left _ _) h0
    filter_upwards [(μ₀ : Measure PathSpace).support_mem_ae] with ω hω
    have := hsupp ⟨ω, hω⟩
    have hle : obsN ω j c - obsH ω j c 0 ≤ 0 := by
      have := le_max_right (0 : ℝ) (obsN ω j c - obsH ω j c 0)
      linarith
    linarith
  have hmean_h : ∀ (j c : Fin 3) (i : Fin 7),
      ∫ ω, obsH ω j c i ∂(μ₀ : Measure PathSpace) = (M₀ j c : ℝ) := by
    intro j c i
    have h0 := eq_of_mapClusterPt_of_tendsto hclust
      ((hcont_int _ (continuous_obsH j c i)).sub (hcont_M j c))
      (S.mean_h_tendsto j c i)
    simp only [Pi.sub_apply] at h0
    linarith
  have hmean_m : ∀ (j c : Fin 3),
      ∫ ω, obsM ω j c ∂(μ₀ : Measure PathSpace) = (Q₀ ⟨j.1, by omega⟩ c : ℝ) := by
    intro j c
    have h0 := eq_of_mapClusterPt_of_tendsto hclust
      ((hcont_int _ (continuous_obsM j c)).sub (hcont_Q ⟨j.1, by omega⟩ c))
      (S.mean_m_tendsto j c)
    simp only [Pi.sub_apply] at h0
    linarith
  have hmean_q : ∀ (j c : Fin 3),
      ∫ ω, obsQ ω j c 0 ∂(μ₀ : Measure PathSpace) = (Q₀ ⟨j.1 + 1, by omega⟩ c : ℝ) := by
    intro j c
    have h0 := eq_of_mapClusterPt_of_tendsto hclust
      ((hcont_int _ (continuous_obsQ j c 0)).sub (hcont_Q ⟨j.1 + 1, by omega⟩ c))
      (S.mean_q_tendsto j c)
    simp only [Pi.sub_apply] at h0
    linarith
  have hslack : ∀ (j c : Fin 3),
      (Q₀ ⟨j.1, by omega⟩ c : ℝ) + (∑ b ∈ Finset.univ.erase c, (M₀ j b : ℝ)) ≥ 1 := by
    intro j c
    have hcont_s : Continuous (fun st : ApproxState =>
        max 0 (1 - ((st.2.2 ⟨j.1, by omega⟩ c : ℝ) +
          ∑ b ∈ Finset.univ.erase c, (st.2.1 j b : ℝ)))) := by
      refine continuous_const.max (continuous_const.sub ((hcont_Q ⟨j.1, by omega⟩ c).add ?_))
      exact continuous_finsetSum _ (fun b _ => hcont_M j b)
    have h0 := eq_of_mapClusterPt_of_tendsto hclust hcont_s (S.slack_tendsto j c)
    have hle := le_max_right (0 : ℝ) (1 - ((Q₀ ⟨j.1, by omega⟩ c : ℝ) +
      ∑ b ∈ Finset.univ.erase c, (M₀ j b : ℝ)))
    linarith
  have hgap : ∀ (j c : Fin 3),
      ∫ ω, (obsH ω j c 0 - obsN ω j c) ∂(μ₀ : Measure PathSpace) ≤
        (Q₀ ⟨j.1, by omega⟩ 0 : ℝ) + (Q₀ ⟨j.1, by omega⟩ 1 : ℝ) + (Q₀ ⟨j.1, by omega⟩ 2 : ℝ) +
        2 * ((M₀ j 0 : ℝ) + (M₀ j 1 : ℝ) + (M₀ j 2 : ℝ)) - 3 := by
    intro j c
    have hcont_g : Continuous (fun st : ApproxState =>
        max 0 ((∫ ω, (obsH ω j c 0 - obsN ω j c) ∂(st.1 : Measure PathSpace)) -
          ((st.2.2 ⟨j.1, by omega⟩ 0 : ℝ) + (st.2.2 ⟨j.1, by omega⟩ 1 : ℝ) +
           (st.2.2 ⟨j.1, by omega⟩ 2 : ℝ) +
           2 * ((st.2.1 j 0 : ℝ) + (st.2.1 j 1 : ℝ) + (st.2.1 j 2 : ℝ)) - 3))) := by
      refine continuous_const.max ((hcont_int _ ((continuous_obsH j c 0).sub (continuous_obsN j c))).sub ?_)
      exact ((((hcont_Q ⟨j.1, by omega⟩ 0).add (hcont_Q ⟨j.1, by omega⟩ 1)).add
        (hcont_Q ⟨j.1, by omega⟩ 2)).add (continuous_const.mul
        (((hcont_M j 0).add (hcont_M j 1)).add (hcont_M j 2)))).sub continuous_const
    have h0 := eq_of_mapClusterPt_of_tendsto hclust hcont_g (S.gap_tendsto j c)
    have hle := le_max_right (0 : ℝ)
      ((∫ ω, (obsH ω j c 0 - obsN ω j c) ∂(μ₀ : Measure PathSpace)) -
        ((Q₀ ⟨j.1, by omega⟩ 0 : ℝ) + (Q₀ ⟨j.1, by omega⟩ 1 : ℝ) + (Q₀ ⟨j.1, by omega⟩ 2 : ℝ) +
         2 * ((M₀ j 0 : ℝ) + (M₀ j 1 : ℝ) + (M₀ j 2 : ℝ)) - 3))
    linarith
  let L : LimitingPathLaw (μ₀ : Measure PathSpace) := {
    M := fun j c => (M₀ j c : ℝ)
    Q := fun j c => (Q₀ j c : ℝ)
    root_bad := ⟨S.c0, hroot⟩
    edge_hh := hedge_hh
    edge_nm := hedge_nm
    q_lower := hq_lower
    n_le_a := hn_le_a
    mean_h := hmean_h
    mean_m := hmean_m
    mean_q := hmean_q
    slack_nonneg := hslack
    gap_bound := hgap
  }
  exact L.contradiction

/-- sequence contradiction to uniform threshold `h₀ ≥ 1`. -/
theorem exists_threshold_of_no_counterexample_seq (P : ℝ → Prop)
    (hno : ¬ ∃ H : ℕ → ℝ, (∀ n : ℕ, (n + 1 : ℝ) < H n) ∧ ∀ n, ¬ P (H n)) :
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ h : ℝ, h₀ < h → P h := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ x : ℝ, (n + 1 : ℝ) < x ∧ ¬ P x := fun n =>
    h (n + 1) (by linarith)
  choose H hH hP using hex
  exact hno ⟨H, hH, hP⟩

#print axioms Phi_ramp_ggl
#print axioms Phi_ramp_ell
#print axioms ramp_slack_nonneg
#print axioms ramp_gap_le
#print axioms compact_zero_transfer
#print axioms balanced_of_continuous
#print axioms LimitingPathLaw.contradiction
#print axioms ApproxPathSeq.contradiction
#print axioms exists_threshold_of_no_counterexample_seq

end Graham.PathLimit
