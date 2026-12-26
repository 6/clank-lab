import Scottish110.Profile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

/-! The singular plug over a disc, and the exact half-turn. -/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

open scoped ContDiff
open Real Set Filter Topology

namespace Scottish110

lemma comp2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ → ℝ}
    (h : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) {g k : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ fun x => f (g x) (k x) := h.comp (hg.prodMk hk)

/-- Level function of the disc `a² + b² < R`. -/
noncomputable def uu (R e a b : ℝ) : ℝ := (a ^ 2 + b ^ 2 - R) / e

/-- Radial speed divided by the radius. -/
noncomputable def AA (R e a b z : ℝ) : ℝ := e * uv (uu R e a b) z / (2 * (a ^ 2 + b ^ 2))

/-- Swirl. -/
noncomputable def ww (σ u z : ℝ) : ℝ := 1 / 4 * beta u * we u z + σ * bb u z

/-- The singular plug field, on `0 ≤ t ≤ 6`. -/
noncomputable def SF (R e σ : ℝ) (w : P) : P :=
  (w.1 * AA R e w.1 w.2.1 (w.2.2 - 3) - w.2.1 * ww σ (uu R e w.1 w.2.1) (w.2.2 - 3),
    w.2.1 * AA R e w.1 w.2.1 (w.2.2 - 3) + w.1 * ww σ (uu R e w.1 w.2.1) (w.2.2 - 3),
    zv (uu R e w.1 w.2.1) (w.2.2 - 3))

/-- Rotation. -/
noncomputable def rot (θ : ℝ) (w : Pl) : Pl :=
  (w.1 * cos θ - w.2 * sin θ, w.1 * sin θ + w.2 * cos θ)

lemma rot_rot (θ φ : ℝ) (w : Pl) : rot φ (rot θ w) = rot (θ + φ) w := by
  simp only [rot, cos_add, sin_add]; ext <;> simp only <;> ring

lemma rot_sq (θ : ℝ) (w : Pl) : (rot θ w).1 ^ 2 + (rot θ w).2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  simp only [rot]; linear_combination (w.1 ^ 2 + w.2 ^ 2) * sin_sq_add_cos_sq θ

lemma uu_rot (R e θ : ℝ) (w : Pl) : uu R e (rot θ w).1 (rot θ w).2 = uu R e w.1 w.2 := by
  simp only [uu, rot_sq]

section
variable {R e : ℝ} (he : 0 < e) (hR : 2 * e ≤ R)
include he hR

lemma uu_center {a b : ℝ} (h : a ^ 2 + b ^ 2 < e) : uu R e a b < -1 := by
  rw [uu, div_lt_iff₀ he]; linarith

lemma uv_center {a b z : ℝ} (h : a ^ 2 + b ^ 2 < e) : uv (uu R e a b) z = 0 :=
  uv_hi (by nlinarith [uu_center he hR h, sq_nonneg z])

lemma AA_mul (a b z : ℝ) : AA R e a b z * (a ^ 2 + b ^ 2) = e * uv (uu R e a b) z / 2 := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · rw [h, uv_center he hR (by linarith)]; simp
  · rw [AA]; field_simp

lemma AA_smooth : ContDiff ℝ ∞ fun w : P => AA R e w.1 w.2.1 (w.2.2 - 3) := by
  have h1 : ContDiff ℝ ∞ fun w : P => uv (uu R e w.1 w.2.1) (w.2.2 - 3) := by
    have c : ContDiff ℝ ∞ fun w : P => ((uu R e w.1 w.2.1, w.2.2 - 3) : ℝ × ℝ) := by
      unfold uu; fun_prop
    exact uv_smooth.comp c
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases h : w.1 ^ 2 + w.2.1 ^ 2 = 0
  · have c : Continuous fun w : P => w.1 ^ 2 + w.2.1 ^ 2 := by fun_prop
    have := c.continuousAt.eventually_lt (continuousAt_const (y := e))
      (show w.1 ^ 2 + w.2.1 ^ 2 < e by rw [h]; exact he)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [this] with q hq
    rw [AA, uv_center he hR hq]; simp
  · unfold AA
    exact ContDiffAt.div (contDiffAt_const.mul h1.contDiffAt) (by fun_prop) (by simpa using h)

omit he hR in
lemma ww_smooth (σ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => ww σ p.1 p.2 := by
  unfold ww
  have := we_smooth; have := bb_smooth; have := beta_smooth
  fun_prop

omit he hR in
lemma comp_uu {f : ℝ → ℝ → ℝ} (h : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) :
    ContDiff ℝ ∞ fun w : P => f (uu R e w.1 w.2.1) (w.2.2 - 3) := by
  have c : ContDiff ℝ ∞ fun w : P => ((uu R e w.1 w.2.1, w.2.2 - 3) : ℝ × ℝ) := by
    unfold uu; fun_prop
  exact h.comp c

lemma SF_smooth (σ : ℝ) : ContDiff ℝ ∞ (SF R e σ) := by
  have h1 := AA_smooth he hR
  have h2 : ContDiff ℝ ∞ fun w : P => ww σ (uu R e w.1 w.2.1) (w.2.2 - 3) := comp_uu (ww_smooth σ)
  have h3 : ContDiff ℝ ∞ fun w : P => zv (uu R e w.1 w.2.1) (w.2.2 - 3) := comp_uu zv_smooth
  unfold SF
  exact ((contDiff_fst.mul h1).sub ((by fun_prop : ContDiff ℝ ∞ fun w : P => w.2.1).mul h2)).prodMk
    ((((by fun_prop : ContDiff ℝ ∞ fun w : P => w.2.1).mul h1).add (contDiff_fst.mul h2)).prodMk h3)

lemma SF_ne {σ : ℝ} (hσ : σ ≠ 0) (w : P) : SF R e σ w ≠ 0 := by
  intro h
  simp only [SF, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  set u := uu R e w.1 w.2.1 with hu
  set z := w.2.2 - 3
  have h4 : gg (u ^ 2 + z ^ 2) = 0 := le_antisymm (h3 ▸ zv_nonneg u z) (gg_nn u z)
  have h5 : u ^ 2 + z ^ 2 = 0 := by
    by_contra h6
    exact (gg_pos (lt_of_le_of_ne (by positivity) (Ne.symm h6))).ne' h4
  have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg z]
  have hz0 : z = 0 := by nlinarith [sq_nonneg u, sq_nonneg z]
  have hρ : w.1 ^ 2 + w.2.1 ^ 2 = R := by
    rw [hu, uu, div_eq_zero_iff] at hu0
    rcases hu0 with h | h <;> linarith
  have hw : ww σ u z = σ := by
    have : we u z = 0 := by rw [hu0, hz0]; simp [we, mm_mid]
    rw [ww, this, hu0, hz0, bb, smoothTransition.zero_of_nonpos (by norm_num)]; ring
  rw [hw] at h1 h2
  have : σ * R = 0 := by rw [← hρ]; linear_combination w.1 * h2 - w.2.1 * h1
  rcases mul_eq_zero.1 this with h | h
  · exact hσ h
  · linarith

lemma SF_out {σ : ℝ} {w : P} (h : R + 2 * e ≤ w.1 ^ 2 + w.2.1 ^ 2 ∨ w.2.2 ≤ 0 ∨ 6 ≤ w.2.2) :
    SF R e σ w = (0, 0, 1) := by
  set u := uu R e w.1 w.2.1 with hu
  set z := w.2.2 - 3 with hz
  have key : 1 ≤ u ^ 2 + z ^ 2 ∧ beta u * we u z = 0 := by
    rcases h with h | h
    · have : 2 ≤ u := by rw [hu, uu, le_div_iff₀ he]; linarith
      exact ⟨by nlinarith [sq_nonneg z], by rw [beta_hi this, zero_mul]⟩
    · have h9 : 9 ≤ z ^ 2 := by rcases h with h | h <;> nlinarith
      have : 2 < |z| := by
        by_contra hc; push Not at hc
        nlinarith [sq_abs z, abs_nonneg z]
      exact ⟨by nlinarith [sq_nonneg u], by rw [we_out this, mul_zero]⟩
  have hA : AA R e w.1 w.2.1 z = 0 := by rw [AA, uv_hi key.1]; simp
  have hw : ww σ u z = 0 := by
    rw [ww, bb_out key.1, mul_assoc, key.2]; ring
  simp only [SF, ← hu, ← hz, hA, hw, zv_hi key.1]; simp

lemma AAN (a b z : ℝ) : AA R e a b z =
    -(e * ((a ^ 2 + b ^ 2 - R) / e) * z * deriv gg (((a ^ 2 + b ^ 2 - R) / e) ^ 2 + z ^ 2)) /
      (a ^ 2 + b ^ 2) := by
  simp only [AA, uv, uu]
  by_cases h : a ^ 2 + b ^ 2 = 0
  · rw [h]; simp
  · field_simp

omit hR in
lemma dN (z ρ : ℝ) : HasDerivAt
    (fun ρ => -(e * ((ρ - R) / e) * z * deriv gg (((ρ - R) / e) ^ 2 + z ^ 2)))
    (-(z * deriv gg (((ρ - R) / e) ^ 2 + z ^ 2)) -
      2 * ((ρ - R) / e) ^ 2 * z * deriv (deriv gg) (((ρ - R) / e) ^ 2 + z ^ 2)) ρ := by
  have c : HasDerivAt (deriv gg) _ (((ρ - R) / e) ^ 2 + z ^ 2) :=
    ((dgg_smooth.differentiable (by simp)) _).hasDerivAt
  have d : HasDerivAt (fun ρ : ℝ => (ρ - R) / e) (1 / e) ρ :=
    ((hasDerivAt_id' ρ).sub_const R).div_const e
  have d2 := (d.fun_pow 2).add_const (z ^ 2)
  have := (((d.const_mul e).mul_const z).fun_mul (HasDerivAt.comp ρ c d2)).fun_neg
  refine this.congr_deriv ?_
  simp only [Function.comp]
  push_cast
  field_simp; ring

omit he hR in
lemma dzv (u z : ℝ) : HasDerivAt (fun z => zv u z) (2 * z * deriv gg (u ^ 2 + z ^ 2) +
    4 * u ^ 2 * z * deriv (deriv gg) (u ^ 2 + z ^ 2)) z := by
  have c0 : HasDerivAt gg _ (u ^ 2 + z ^ 2) :=
    ((gg_smooth.differentiable (by simp)) _).hasDerivAt
  have c1 : HasDerivAt (deriv gg) _ (u ^ 2 + z ^ 2) :=
    ((dgg_smooth.differentiable (by simp)) _).hasDerivAt
  have d2 := ((hasDerivAt_id' z).fun_pow 2).const_add (u ^ 2)
  have := (HasDerivAt.comp z c0 d2).fun_add ((HasDerivAt.comp z c1 d2).const_mul (2 * u ^ 2))
  refine this.congr_deriv ?_
  push_cast; ring

omit he hR in
/-- Divergence of a field with rotational symmetry about the axis. -/
lemma radial_div {V : P → P} (hV : ContDiff ℝ ∞ V) {f g h : ℝ → ℝ → ℝ}
    (hf : ∀ a b t, V (a, b, t) = (a * f (a ^ 2 + b ^ 2) t - b * g (a ^ 2 + b ^ 2) t,
      b * f (a ^ 2 + b ^ 2) t + a * g (a ^ 2 + b ^ 2) t, h (a ^ 2 + b ^ 2) t)) {a b t f' g' h' : ℝ}
    (df : HasDerivAt (fun ρ => f ρ t) f' (a ^ 2 + b ^ 2))
    (dg : HasDerivAt (fun ρ => g ρ t) g' (a ^ 2 + b ^ 2))
    (dh : HasDerivAt (fun t => h (a ^ 2 + b ^ 2) t) h' t) :
    div V (a, b, t) = 2 * f (a ^ 2 + b ^ 2) t + 2 * (a ^ 2 + b ^ 2) * f' + h' := by
  have ra : HasDerivAt (fun r : ℝ => r ^ 2 + b ^ 2) (2 * a) a := by
    simpa using ((hasDerivAt_id' a).fun_pow 2).add_const (b ^ 2)
  have rb : HasDerivAt (fun r : ℝ => a ^ 2 + r ^ 2) (2 * b) b := by
    simpa using ((hasDerivAt_id' b).fun_pow 2).const_add (a ^ 2)
  have b1 := shift_deriv (((hasDerivAt_id' a).fun_mul (HasDerivAt.comp a df ra)).fun_sub
    ((HasDerivAt.comp a dg ra).const_mul b))
  have b2 := shift_deriv (((hasDerivAt_id' b).fun_mul (HasDerivAt.comp b df rb)).fun_add
    ((HasDerivAt.comp b dg rb).const_mul a))
  have b3 := shift_deriv dh
  simp only [Function.comp] at b1 b2
  have k1 : (fun r => (V (a + r, b, t)).1) = _ := funext fun r => by rw [hf]
  have k2 : (fun r => (V (a, b + r, t)).2.1) = _ := funext fun r => by rw [hf]
  have k3 : (fun r => (V (a, b, t + r)).2.2) = _ := funext fun r => by rw [hf]
  rw [div_eq (differentiableAt_of hV _) (k1 ▸ b1) (k2 ▸ b2) (k3 ▸ b3)]
  ring

lemma SF_div_aux (σ : ℝ) {w : P} (h0 : w.1 ^ 2 + w.2.1 ^ 2 ≠ 0) : div (SF R e σ) w = 0 := by
  obtain ⟨a, b, t⟩ := w
  simp only at h0
  have h2 : ContDiff ℝ ∞ fun ρ : ℝ => ww σ ((ρ - R) / e) (t - 3) :=
    comp2 (f := ww σ) (ww_smooth σ) (by fun_prop) contDiff_const
  have key := radial_div (SF_smooth he hR σ)
    (f := fun ρ t => -(e * ((ρ - R) / e) * (t - 3) * deriv gg (((ρ - R) / e) ^ 2 + (t - 3) ^ 2)) / ρ)
    (g := fun ρ t => ww σ ((ρ - R) / e) (t - 3)) (h := fun ρ t => zv ((ρ - R) / e) (t - 3))
    (a := a) (b := b) (t := t)
    (fun a b t => by simp only [SF, AAN he hR]; rfl)
    ((dN he (t - 3) (a ^ 2 + b ^ 2)).fun_div (hasDerivAt_id' _) h0)
    (h2.differentiable (by simp) _).hasDerivAt
    ((dzv ((a ^ 2 + b ^ 2 - R) / e) (t - 3)).comp_sub_const t 3)
  rw [key]
  field_simp
  ring

lemma SF_div (σ : ℝ) (w : P) : div (SF R e σ) w = 0 := by
  have c : Continuous fun w => div (SF R e σ) w := by
    have h1 : Continuous (fderiv ℝ (SF R e σ)) :=
      (SF_smooth he hR σ).continuous_fderiv (by simp)
    unfold div
    fun_prop
  have hd : Dense {w : P | w.1 ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage isOpenMap_fst
  have := Continuous.ext_on hd c (continuous_const (y := (0 : ℝ))) fun w hw =>
    SF_div_aux he hR σ (by
      have : 0 < w.1 ^ 2 := by have : w.1 ≠ 0 := hw; positivity
      nlinarith [sq_nonneg w.2.1])
  exact congrFun this w

/-- The planar part of an orbit. -/
lemma SF_planar {σ : ℝ} {η : ℝ → P} (hη : Sol (SF R e σ) η) :
    Planar (fun t => uu R e (η t).1 (η t).2.1) (fun t => (η t).2.2 - 3) := by
  constructor
  · intro t
    obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
    have := (((d1.fun_pow 2).fun_add (d2.fun_pow 2)).sub_const R).div_const e
    refine this.congr_deriv ?_
    have h := AA_mul he hR (η t).1 (η t).2.1 ((η t).2.2 - 3)
    rw [div_eq_iff he.ne']
    simp only [SF]; push_cast
    linear_combination 2 * h
  · intro t
    exact (hasDerivAt_comps (hη t)).2.2.sub_const 3

lemma SF_rho {σ : ℝ} {η : ℝ → P} (hη : Sol (SF R e σ) η) (t : ℝ) :
    HasDerivAt (fun t => (η t).1 ^ 2 + (η t).2.1 ^ 2)
      (2 * AA R e (η t).1 (η t).2.1 ((η t).2.2 - 3) * ((η t).1 ^ 2 + (η t).2.1 ^ 2)) t := by
  obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
  refine ((d1.fun_pow 2).fun_add (d2.fun_pow 2)).congr_deriv ?_
  simp only [SF]; push_cast; ring

/-- Rotated back by its angle, an orbit that returns to its radius has not moved. -/
lemma SF_angle {σ : ℝ} {η : ℝ → P} (hη : Sol (SF R e σ) η) {θ : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ww σ (uu R e (η t).1 (η t).2.1) ((η t).2.2 - 3)) t) {t₀ t₁ : ℝ}
    (h0 : θ t₀ = 0) (hu : uu R e (η t₁).1 (η t₁).2.1 = uu R e (η t₀).1 (η t₀).2.1) :
    pl (η t₁) = rot (θ t₁) (pl (η t₀)) := by
  have hp := SF_planar he hR hη
  set A := fun t => AA R e (η t).1 (η t).2.1 ((η t).2.2 - 3) with hA
  set ρ := fun t => (η t).1 ^ 2 + (η t).2.1 ^ 2 with hρ
  have dρ : ∀ t, HasDerivAt ρ (2 * A t * ρ t) t := SF_rho he hR hη
  set p := fun t => (η t).1 * cos (θ t) + (η t).2.1 * sin (θ t) with hpdef
  set q := fun t => -(η t).1 * sin (θ t) + (η t).2.1 * cos (θ t) with hqdef
  have dp : ∀ t, HasDerivAt p (A t * p t) t := fun t => by
    obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
    refine ((d1.fun_mul (hθ t).cos).fun_add (d2.fun_mul (hθ t).sin)).congr_deriv ?_
    simp only [SF, hA, hpdef]; ring
  have dq : ∀ t, HasDerivAt q (A t * q t) t := fun t => by
    obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
    refine ((d1.fun_neg.fun_mul (hθ t).sin).fun_add (d2.fun_mul (hθ t).cos)).congr_deriv ?_
    simp only [SF, hA, hqdef]; ring
  have hsum : ∀ t, p t ^ 2 + q t ^ 2 = ρ t := fun t => by
    simp only [hpdef, hqdef, hρ]
    linear_combination ((η t).1 ^ 2 + (η t).2.1 ^ 2) * sin_sq_add_cos_sq (θ t)
  have hρu : ∀ t, ρ t = R + e * uu R e (η t).1 (η t).2.1 := fun t => by
    simp only [hρ, uu]; field_simp; ring
  have hends : ρ t₁ = ρ t₀ := by rw [hρu, hρu, hu]
  have claim : ∀ f : ℝ → ℝ, (∀ t, HasDerivAt f (A t * f t) t) → (∀ t, f t ^ 2 ≤ ρ t) →
      f t₁ = f t₀ := by
    intro f df hf
    rcases le_total 1 |uu R e (η t₀).1 (η t₀).2.1| with h1 | h1
    · have cu := hp.const_of_one_le h1
      have hA0 : ∀ t, A t * f t = 0 := fun t => by
        have h2 := (dρ t).unique (by
          have : ρ = fun _ => ρ t₀ := funext fun s => by rw [hρu, hρu, cu s]
          rw [this]; exact hasDerivAt_const _ _)
        rcases mul_eq_zero.1 h2 with h3 | h3
        · have : A t = 0 := by linarith
          rw [this, zero_mul]
        · have := hf t
          rw [h3] at this
          have : f t = 0 := by nlinarith [sq_nonneg (f t)]
          rw [this, mul_zero]
      exact is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
        (fun t => by rw [(df t).deriv, hA0 t]) t₁ t₀
    · have hpos : ∀ t, 0 < ρ t := fun t => by
        have h2 : -1 ≤ uu R e (η t).1 (η t).2.1 := by
          by_contra hc; push Not at hc
          have h3 : 1 ≤ |uu R e (η t).1 (η t).2.1| := by
            rw [abs_of_neg (by linarith)]; linarith
          have h4 := hp.const_of_one_le (s := t) h3 t₀
          rw [h4, abs_of_neg (by linarith)] at h1
          linarith
        rw [hρu]; nlinarith
      have ds : ∀ t, HasDerivAt (fun t => f t / √(ρ t)) 0 t := fun t => by
        have s0 := Real.sqrt_pos.2 (hpos t)
        have s1 := Real.sq_sqrt (hpos t).le
        refine ((df t).fun_div ((dρ t).sqrt (hpos t).ne') s0.ne').congr_deriv ?_
        rw [div_eq_zero_iff]; left
        field_simp
        rw [s1]; ring
      have := is_const_of_deriv_eq_zero (fun t => (ds t).differentiableAt)
        (fun t => (ds t).deriv) t₁ t₀
      simp only [hends] at this
      have s0 := (Real.sqrt_pos.2 (hpos t₀)).ne'
      field_simp at this
      exact this
  have e1 := claim p dp fun t => by nlinarith [hsum t, sq_nonneg (q t)]
  have e2 := claim q dq fun t => by nlinarith [hsum t, sq_nonneg (p t)]
  simp only [hpdef, hqdef, h0, cos_zero, sin_zero] at e1 e2
  have cs := sin_sq_add_cos_sq (θ t₁)
  refine Prod.ext ?_ ?_ <;> simp only [pl, rot]
  · linear_combination cos (θ t₁) * e1 - sin (θ t₁) * e2 - (η t₁).1 * cs
  · linear_combination sin (θ t₁) * e1 + cos (θ t₁) * e2 - (η t₁).2.1 * cs

set_option maxHeartbeats 2000000 in
/-- The singular plug turns the circle at level `u ≠ 0` by an explicit angle plus `σ I`. -/
theorem SF_slab {σ : ℝ} (hσ : σ ≠ 0) : Slab 6 {w : Pl | w.1 ^ 2 + w.2 ^ 2 < R + 2 * e}
    (fun w w' => uu R e w.1 w.2 ≠ 0 ∧ ∃ I, Pass (uu R e w.1 w.2) I ∧
      w' = rot (1 / 2 * beta (uu R e w.1 w.2) * arctan (2 / uu R e w.1 w.2) + σ * I) w)
    (SF R e σ) := by
  refine ⟨by norm_num, ?_, SF_smooth he hR σ, SF_ne he hR hσ, SF_div he hR σ, ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : Pl)) (r := R + 2 * e + 1)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    simp only [mem_ofPred_eq] at hw
    constructor <;> rw [Real.norm_eq_abs] <;> refine abs_le_of_sq_le_sq ?_ (by linarith) <;>
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  · intro w hw
    refine SF_out he hR ?_
    simpa [pl] using hw
  · intro η hη t₀ h0 h1
    have hp := SF_planar he hR hη
    set u := fun t => uu R e (η t).1 (η t).2.1 with hu
    set z := fun t => (η t).2.2 - 3 with hz
    have hz' : ∀ t, (η t).2.2 = z t + 3 := fun t => by simp [hz]
    have hm := hp.mono
    simp only [hz'] at h0 h1 ⊢
    have low : ∀ t ≥ t₀, 0 ≤ z t + 3 := fun t ht => by linarith [hm ht]
    -- leaving the slab
    have leave : ∀ c > 0, (∀ t ≥ t₀, c ≤ gg (u t ^ 2 + z t ^ 2)) →
        ∃ t₁ ≥ t₀, (∀ t ∈ Icc t₀ t₁, 0 ≤ z t + 3 ∧ z t + 3 ≤ 6) ∧ z t₁ = 3 := by
      intro c hc hg
      obtain ⟨t₁, a, b⟩ := hp.exits hc hg (H := 3) (by linarith)
      exact ⟨t₁, a, fun t ht => ⟨low t ht.1, by linarith [hm ht.2]⟩, b⟩
    by_cases hu0 : u t₀ = 0
    · rcases le_or_gt (z t₀) 0 with h2 | h2
      · exact Or.inl fun t ht => ⟨low t ht, by linarith [hp.trapped hu0 h2 t ht]⟩
      · obtain ⟨t₁, a, b, c⟩ := leave _ (gg_pos (by positivity : 0 < z t₀ ^ 2)) fun t ht =>
          gg_mono (by nlinarith [hm ht, sq_nonneg (u t)])
        exact Or.inr ⟨t₁, a, b, by linarith, fun h5 => by linarith⟩
    · obtain ⟨c, hc, hg⟩ := hp.lower hu0
      obtain ⟨t₁, a, b, h3⟩ := leave c hc fun t _ => hg t
      refine Or.inr ⟨t₁, a, b, by linarith, fun h5 => ?_⟩
      have z0 : z t₀ = -3 := by linarith
      have hune : ∀ t, u t ≠ 0 := fun t h => hu0 (hp.zero_iff t t₀ h)
      have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (hp.du t).continuousAt
      have cz : Continuous z := continuous_iff_continuousAt.2 fun t => (hp.dz t).continuousAt
      have cb : Continuous fun t => bb (u t) (z t) :=
        (show Continuous fun p : ℝ × ℝ => bb p.1 p.2 from bb_smooth.continuous).comp
          (cu.prodMk cz)
      set I := fun t => ∫ s in t₀..t, bb (u s) (z s) with hI
      have dI : ∀ t, HasDerivAt I (bb (u t) (z t)) t := fun t =>
        (cb.integral_hasStrictDerivAt t₀ t).hasDerivAt
      have I0 : I t₀ = 0 := by simp [hI]
      have hends : u t₁ = u t₀ := by
        have := hp.psi t₁ t₀
        rwa [h3, z0, gg_hi (by nlinarith [sq_nonneg (u t₁)]),
          gg_hi (by nlinarith [sq_nonneg (u t₀)]), mul_one, mul_one] at this
      refine ⟨hu0, I t₁, ⟨t₁ - t₀, fun s => (u (t₀ + s), z (t₀ + s), I (t₀ + s)), by linarith,
        fun s _ => ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact hasDerivAt_mk ((hp.du (t₀ + s)).comp_const_add t₀ s)
          ((hp.dz (t₀ + s)).comp_const_add t₀ s) ((dI (t₀ + s)).comp_const_add t₀ s)
      · simp only [add_zero, z0, I0]; rfl
      · simp only [add_sub_cancel]; exact h3
      · simp only [add_sub_cancel]
      · set θ := fun t => 1 / 4 * beta (u t₀) *
          (arctan (mm (z t) / u t) - arctan (mm (z t₀) / u t₀)) + σ * I t with hθ
        have dθ : ∀ t, HasDerivAt θ (ww σ (u t) (z t)) t := fun t => by
          refine (((hp.darctan t (hune t)).sub_const _).const_mul _ |>.fun_add
            ((dI t).const_mul σ)).congr_deriv ?_
          rw [ww, hp.beta_eq t t₀]
        have := SF_angle he hR hη dθ (t₀ := t₀) (t₁ := t₁) (by simp [hθ, I0]) hends
        rw [this]
        congr 1
        simp only [hθ]
        rw [h3, z0, hends, mm_hi (by norm_num), mm_lo (by norm_num), neg_div, arctan_neg]
        change _ = 1 / 2 * beta (u t₀) * arctan (2 / u t₀) + σ * I t₁
        ring

end

/-- A smooth twist. -/
theorem twist {R e : ℝ} (he : 0 < e) (hR : 2 * e ≤ R) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ u, 2 ≤ u → F u = 0) : Real {w : Pl | w.1 ^ 2 + w.2 ^ 2 < R + 2 * e}
    fun w w' => w' = rot (F (uu R e w.1 w.2)) w := by
  set n := deriv smoothTransition with hn
  have ns : ContDiff ℝ ∞ n := (contDiff_infty_iff_deriv.1 st_smooth).2
  have nst : ∀ t, HasDerivAt smoothTransition (n t) t := fun t =>
    ((st_smooth.differentiable (by simp)) t).hasDerivAt
  have n0 : ∀ t, t ≤ 0 → n t = 0 := fun t ht => IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun y => by
      rw [smoothTransition.zero_of_nonpos ht]; exact smoothTransition.nonneg y)
  have n1 : ∀ t, 1 ≤ t → n t = 0 := fun t ht => IsLocalMax.deriv_eq_zero
    (Eventually.of_forall fun y => by
      rw [smoothTransition.one_of_one_le ht]; exact smoothTransition.le_one y)
  set Y : P → P := fun w => (-(w.2.1 * (F (uu R e w.1 w.2.1) * n w.2.2)),
    w.1 * (F (uu R e w.1 w.2.1) * n w.2.2), 1) with hY
  have hu : ContDiff ℝ ∞ fun w : P => uu R e w.1 w.2.1 := by unfold uu; fun_prop
  have hs : ContDiff ℝ ∞ Y := by
    have h1 : ContDiff ℝ ∞ fun w : P => F (uu R e w.1 w.2.1) := hF.comp hu
    fun_prop
  refine ⟨1, Y, one_pos, (SF_slab he hR one_ne_zero).bdd, hs, ?_, ?_, ?_, ?_⟩
  · intro w hw; simp [hY] at hw
  · intro w
    have dF : ∀ u, HasDerivAt F (deriv F u) u := fun u =>
      ((hF.differentiable (by simp)) u).hasDerivAt
    have ra : HasDerivAt (fun r : ℝ => uu R e (w.1 + r) w.2.1) (2 * w.1 / e) 0 := by
      have := (((shift_deriv (hasDerivAt_id w.1)).fun_pow 2).add_const (w.2.1 ^ 2)
        |>.sub_const R).div_const e
      simpa [uu] using this
    have rb : HasDerivAt (fun r : ℝ => uu R e w.1 (w.2.1 + r)) (2 * w.2.1 / e) 0 := by
      have := (((shift_deriv (hasDerivAt_id w.2.1)).fun_pow 2).const_add (w.1 ^ 2)
        |>.sub_const R).div_const e
      simpa [uu] using this
    have ca := HasDerivAt.comp (0 : ℝ) (by simpa using dF (uu R e w.1 w.2.1) :
      HasDerivAt F (deriv F (uu R e w.1 w.2.1)) (uu R e (w.1 + 0) w.2.1)) ra
    have cb := HasDerivAt.comp (0 : ℝ) (by simpa using dF (uu R e w.1 w.2.1) :
      HasDerivAt F (deriv F (uu R e w.1 w.2.1)) (uu R e w.1 (w.2.1 + 0))) rb
    have b1 := ((ca.mul_const (n w.2.2)).const_mul w.2.1).fun_neg
    have b2 := (cb.mul_const (n w.2.2)).const_mul w.1
    rw [div_eq (differentiableAt_of hs w) b1 b2 (hasDerivAt_const _ _)]
    ring
  · intro w hw
    have : F (uu R e w.1 w.2.1) * n w.2.2 = 0 := by
      rcases hw with h | h | h
      · rw [h0, zero_mul]
        rw [uu, le_div_iff₀ he]
        simp only [pl, mem_ofPred_eq, not_lt] at h; linarith
      · rw [n0 _ h, mul_zero]
      · rw [n1 _ h, mul_zero]
    simp only [hY, this, mul_zero, neg_zero]
  · intro η hη t₀ a0 a1
    have dz : ∀ t, HasDerivAt (fun t => (η t).2.2) 1 t := fun t => (hasDerivAt_comps (hη t)).2.2
    have hz : ∀ t, (η t).2.2 = (η t₀).2.2 + (t - t₀) := fun t => by
      have := is_const_of_deriv_eq_zero (f := fun t => (η t).2.2 - t)
        (fun t => ((dz t).fun_sub (hasDerivAt_id t)).differentiableAt)
        (fun t => by rw [((dz t).fun_sub (hasDerivAt_id' t)).deriv]; ring) t t₀
      linarith
    have hρ : ∀ t, uu R e (η t).1 (η t).2.1 = uu R e (η t₀).1 (η t₀).2.1 := fun t => by
      have d : ∀ t, HasDerivAt (fun t => (η t).1 ^ 2 + (η t).2.1 ^ 2) 0 t := fun t => by
        obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
        refine ((d1.fun_pow 2).fun_add (d2.fun_pow 2)).congr_deriv ?_
        simp only [hY]; push_cast; ring
      have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
        (fun t => (d t).deriv) t t₀
      rw [uu, uu, this]
    refine Or.inr ⟨t₀ + (1 - (η t₀).2.2), by linarith, fun t ht => ?_, by rw [hz]; ring,
      fun h5 => ?_⟩
    · rw [hz]; constructor <;> linarith [ht.1, ht.2]
    · set f := F (uu R e (η t₀).1 (η t₀).2.1) with hf
      set θ := fun t => f * smoothTransition (η t).2.2 with hθ
      have dθ : ∀ t, HasDerivAt θ (f * n (η t).2.2) t := fun t => by
        have := ((nst (η t).2.2).comp t (dz t)).const_mul f
        rw [mul_one] at this; exact this
      set t₁ := t₀ + (1 - (η t₀).2.2)
      have e1 := is_const_of_deriv_eq_zero
        (f := fun t => (η t).1 * cos (θ t) + (η t).2.1 * sin (θ t))
        (fun t => by
          obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
          exact ((d1.fun_mul (dθ t).cos).fun_add (d2.fun_mul (dθ t).sin)).differentiableAt)
        (fun t => by
          obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
          rw [((d1.fun_mul (dθ t).cos).fun_add (d2.fun_mul (dθ t).sin)).deriv]
          simp only [hY, hρ t, ← hf]; ring) t₁ t₀
      have e2 := is_const_of_deriv_eq_zero
        (f := fun t => -(η t).1 * sin (θ t) + (η t).2.1 * cos (θ t))
        (fun t => by
          obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
          exact ((d1.fun_neg.fun_mul (dθ t).sin).fun_add (d2.fun_mul (dθ t).cos)).differentiableAt)
        (fun t => by
          obtain ⟨d1, d2, -⟩ := hasDerivAt_comps (hη t)
          rw [((d1.fun_neg.fun_mul (dθ t).sin).fun_add (d2.fun_mul (dθ t).cos)).deriv]
          simp only [hY, hρ t, ← hf]; ring) t₁ t₀
      have hz1 : (η t₁).2.2 = 1 := by rw [hz]; simp only [t₁]; ring
      have t1 : θ t₁ = f := by simp [hθ, hz1]
      have t0 : θ t₀ = 0 := by simp [hθ, h5]
      simp only [t1, t0, cos_zero, sin_zero] at e1 e2
      have cs := sin_sq_add_cos_sq f
      change pl (η t₁) = rot f (pl (η t₀))
      refine Prod.ext ?_ ?_ <;> simp only [pl, rot]
      · linear_combination cos f * e1 - sin f * e2 - (η t₁).1 * cs
      · linear_combination sin f * e1 + cos f * e2 - (η t₁).2.1 * cs

/-- **The exact half-turn of a disc**: an orbit that leaves went from a
point inside to its opposite, or from a point outside to itself; none that enters on the circle leaves. -/
theorem half_turn {R e : ℝ} (he : 0 < e) (hR : 2 * e ≤ R) :
    Real {w : Pl | w.1 ^ 2 + w.2 ^ 2 < R + 2 * e}
    fun w w' => (w.1 ^ 2 + w.2 ^ 2 < R ∧ w' = (-w.1, -w.2)) ∨ (R < w.1 ^ 2 + w.2 ^ 2 ∧ w' = w) := by
  set F : ℝ → ℝ := fun u => beta u * (-(π / 2) + arctan (u / 2)) - π * smoothTransition (-u - 1)
    with hF
  have Fs : ContDiff ℝ ∞ F := by
    have := beta_smooth; have := st_smooth
    have h1 : ContDiff ℝ ∞ fun u : ℝ => arctan (u / 2) := by
      exact contDiff_arctan.comp (by fun_prop)
    fun_prop
  have F0 : ∀ u, 2 ≤ u → F u = 0 := fun u hu => by
    simp only [hF]
    rw [beta_hi hu, smoothTransition.zero_of_nonpos (by linarith)]; ring
  have h := (Real.comp ⟨_, _, SF_slab he hR (one_ne_zero (α := ℝ))⟩
    ⟨_, _, SF_slab he hR (neg_ne_zero.2 (one_ne_zero (α := ℝ)))⟩).comp (twist he hR Fs F0)
  refine h.mono subset_rfl (SF_slab he hR one_ne_zero).bdd ?_
  rintro w w' ⟨v, ⟨v', ⟨u0, I, hI, rfl⟩, -, J, hJ, rfl⟩, rfl⟩
  simp only [uu_rot] at hJ ⊢
  have := hI.unique hJ
  subst this
  rw [rot_rot, rot_rot]
  set u := uu R e w.1 w.2 with hu
  have hρ : w.1 ^ 2 + w.2 ^ 2 = R + e * u := by rw [hu, uu]; field_simp; ring
  rcases lt_or_gt_of_ne u0 with h1 | h1
  · left
    refine ⟨by rw [hρ]; nlinarith, ?_⟩
    have ha : arctan (2 / u) = -(π / 2) - arctan (u / 2) := by
      rw [← arctan_inv_of_neg (by linarith : u / 2 < 0), inv_div]
    have hθ : 1 / 2 * beta u * arctan (2 / u) + 1 * I +
        (1 / 2 * beta u * arctan (2 / u) + -1 * I + F u) = -π := by
      simp only [hF]; rw [ha, beta, smoothTransition.zero_of_nonpos (by linarith : u - 1 ≤ 0)]
      ring
    rw [hθ]; simp [rot]
  · right
    refine ⟨by rw [hρ]; nlinarith, ?_⟩
    have ha : arctan (2 / u) = π / 2 - arctan (u / 2) := by
      rw [← arctan_inv_of_pos (by linarith : 0 < u / 2), inv_div]
    have hθ : 1 / 2 * beta u * arctan (2 / u) + 1 * I +
        (1 / 2 * beta u * arctan (2 / u) + -1 * I + F u) = 0 := by
      simp only [hF]; rw [ha, smoothTransition.zero_of_nonpos (by linarith : -u - 1 ≤ 0)]
      ring
    rw [hθ]; simp [rot]

end Scottish110
