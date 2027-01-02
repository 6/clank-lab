import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary radial density

Subtract the comparison parabola, use concavity to bound the remainder from below,
and integrate the resulting majorant using an affine rescaling of arcsine.
All powers in the density use real exponents. The comparison only uses interior
values, so zeros at either endpoint are allowed.
-/

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Real Topology

namespace Planar.Binary

/-- A lower bound by the parabola with the same curvature bound and zero endpoints. -/
theorem parabola_le {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hc : 0 < c) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b))
    (h₂ : ∀ x ∈ Ioo a b, deriv (deriv f) x ≤ -2 * c)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) {u : ℝ} (hu : u ∈ Icc a b) :
    c * ((u - a) * (b - u)) ≤ f u := by
  let q := fun x : ℝ => c * ((x - a) * (b - x))
  let q' := fun x : ℝ => c * (a + b - 2 * x)
  have dq (x : ℝ) : HasDerivAt q (q' x) x := by
    convert (((hasDerivAt_id' x).sub_const a).mul
      ((hasDerivAt_id' x).const_sub b)).const_mul c using 1
    dsimp [q']
    ring
  have ddq (x : ℝ) : HasDerivAt q' (-2 * c) x := by
    convert (((hasDerivAt_id' x).const_mul 2).const_sub (a + b)).const_mul c using 1
    ring
  have hconc : ConcaveOn ℝ (Icc a b) (fun x => f x - q x) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => deriv f x - q' x)
      (f'' := fun x => deriv (deriv f) x - -2 * c) (convex_Icc a b)
      (hf.sub (continuous_iff_continuousAt.mpr fun x => (dq x).continuousAt).continuousOn) ?_ ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (((hd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.sub
        (dq x)).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hn : deriv (deriv f) x < 0 := (h₂ x hx).trans_lt (by linarith)
      exact ((differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt.sub
        (ddq x)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => sub_nonpos.mpr (h₂ x hx)
  have hm := hconc.min_le_of_mem_Icc (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hu
  exact sub_nonneg.mp ((le_min (by simpa [q] using ha) (by simpa [q] using hb)).trans hm)

/-- The comparison integral, with no regularization at either endpoint. -/
theorem parabola_integral {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    IntervalIntegrable (fun u => (c * ((u - a) * (b - u))) ^ (-(1 / 2 : ℝ))) volume a b ∧
    (∫ u in a..b, (c * ((u - a) * (b - u))) ^ (-(1 / 2 : ℝ))) = π / √c := by
  let t := fun x : ℝ => (2 * x - a - b) / (b - a)
  let F := fun x : ℝ => Real.arcsin (t x) / √c
  let g := fun x : ℝ => (c * ((x - a) * (b - x))) ^ (-(1 / 2 : ℝ))
  have hba := sub_pos.mpr hab
  have ht : Continuous t :=
    (((continuous_const.mul continuous_id').sub continuous_const).sub continuous_const).div_const _
  have hF : ContinuousOn F (Icc a b) :=
    ((Real.continuous_arcsin.comp ht).div_const _).continuousOn
  have dF : ∀ x ∈ Ioo a b, HasDerivAt F (g x) x := by
    intro x hx
    have hxa := sub_pos.mpr hx.1
    have hbx := sub_pos.mpr hx.2
    have hp := mul_pos hxa hbx
    have hl : -1 < t x := (lt_div_iff₀ hba).mpr (by linarith)
    have hr : t x < 1 := (div_lt_iff₀ hba).mpr (by linarith)
    have dt : HasDerivAt t (2 / (b - a)) x := by
      simpa only [one_mul, mul_one] using
        (((((hasDerivAt_id' x).const_mul 2).sub_const a).sub_const b).div_const (b - a))
    have hs : √(1 - t x ^ 2) = 2 * √((x - a) * (b - x)) / (b - a) := by
      have he : 1 - t x ^ 2 = 2 ^ 2 * ((x - a) * (b - x)) / (b - a) ^ 2 := by
        dsimp [t]
        field_simp
        ring
      rw [he, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hba.le]
    convert ((Real.hasDerivAt_arcsin hl.ne' hr.ne).comp x dt).div_const (√c) using 1
    · rfl
    dsimp [g]
    rw [Real.rpow_neg (mul_pos hc hp).le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc.le, hs]
    have hs₁ := Real.sqrt_pos_of_pos hp
    have hs₂ := Real.sqrt_pos_of_pos hc
    field_simp
  have hint : IntervalIntegrable g volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hF dF ?_)
    intro x hx
    exact (Real.rpow_pos_of_pos (mul_pos hc
      (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))) _).le
  refine ⟨hint,
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF dF hint).trans ?_⟩
  have ta : t a = -1 := (div_eq_iff hba.ne').mpr (by ring)
  have tb : t b = 1 := (div_eq_iff hba.ne').mpr (by ring)
  dsimp [F]
  rw [ta, tb, Real.arcsin_neg_one, Real.arcsin_one]
  ring

/-- Radial density estimate. Only the open interval needs differentiability.
The bound on the second derivative forces the derivative to be differentiable there,
since Lean defines the derivative to be zero where it does not exist. -/
theorem radial_density {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hc : 0 < c) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b))
    (h₂ : ∀ u ∈ Ioo a b, deriv (deriv f) u ≤ -2 * c)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    IntervalIntegrable (fun u => f u ^ (-(1 / 2 : ℝ))) volume a b ∧
    (∫ u in a..b, f u ^ (-(1 / 2 : ℝ))) ≤ π / √c := by
  let g := fun x : ℝ => (c * ((x - a) * (b - x))) ^ (-(1 / 2 : ℝ))
  have hq (x : ℝ) (hx : x ∈ Ioo a b) : 0 < c * ((x - a) * (b - x)) :=
    mul_pos hc (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hl (x : ℝ) (hx : x ∈ Ioo a b) :=
    parabola_le hab hc hf hd h₂ ha hb (Ioo_subset_Icc_self hx)
  have hp (x : ℝ) (hx : x ∈ Ioo a b) : 0 < f x := (hq x hx).trans_le (hl x hx)
  have hle (x : ℝ) (hx : x ∈ Ioo a b) : f x ^ (-(1 / 2 : ℝ)) ≤ g x :=
    Real.rpow_le_rpow_of_nonpos (hq x hx) (hl x hx) (by norm_num)
  obtain ⟨hg, he⟩ := parabola_integral hab hc
  have hi : IntervalIntegrable (fun u => f u ^ (-(1 / 2 : ℝ))) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hg ⊢
    have hm : ContinuousOn (fun u => f u ^ (-(1 / 2 : ℝ))) (Ioo a b) :=
      (hf.mono Ioo_subset_Icc_self).rpow_const fun x hx => Or.inl (hp x hx).ne'
    refine Integrable.mono' hg (hm.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (hp x hx) _).le]
    exact hle x hx
  exact ⟨hi, (intervalIntegral.integral_mono_on_of_le_Ioo hab.le hi hg hle).trans_eq he⟩

/-- The radial profile after the change of variable `u = r²`. -/
noncomputable def profile (k α j : ℝ) (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  k * u ^ (1 - α / 2) + u * E u - j ^ 2

/-- Magnitude of the unperturbed second derivative at `u = 1` for
`k > 0` and `0 < α < 2`. -/
noncomputable def curvatureScale (k α : ℝ) : ℝ := k * (1 - α / 2) * (α / 2)

theorem curvatureScale_pos {k α : ℝ} (hk : 0 < k) (hα : 0 < α) (hα₂ : α < 2) :
    0 < curvatureScale k α :=
  mul_pos (mul_pos hk (by linarith)) (by linarith)

private theorem profile_hasDerivAt {k α j u : ℝ} {E : ℝ → ℝ} (hu : 0 < u)
    (hE : DifferentiableAt ℝ (fun v => v * E v) u) :
    HasDerivAt (profile k α j E)
      (k * ((1 - α / 2) * u ^ (1 - α / 2 - 1)) + deriv (fun v => v * E v) u) u :=
  (((Real.hasDerivAt_rpow_const (p := 1 - α / 2) (Or.inl hu.ne')).const_mul k).add
    hE.hasDerivAt).sub_const (j ^ 2)

/-- Exact curvature. Smoothness is imposed only on the product `v * E v` near `u`. -/
theorem profile_deriv_two {k α j u : ℝ} {E : ℝ → ℝ} (hu : 0 < u)
    (hE : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ (fun w => w * E w) v)
    (hdE : DifferentiableAt ℝ (deriv (fun v => v * E v)) u) :
    deriv (deriv (profile k α j E)) u =
      -(curvatureScale k α * u ^ (-1 - α / 2)) + deriv (deriv (fun v => v * E v)) u := by
  have he : deriv (profile k α j E) =ᶠ[𝓝 u]
      fun v => k * ((1 - α / 2) * v ^ (1 - α / 2 - 1)) + deriv (fun w => w * E w) v := by
    filter_upwards [lt_mem_nhds hu, hE] with v hv hvE
    exact (profile_hasDerivAt hv hvE).deriv
  have hm := ((Real.hasDerivAt_rpow_const (p := 1 - α / 2 - 1)
    (Or.inl hu.ne')).const_mul (1 - α / 2)).const_mul k
  rw [he.deriv_eq, deriv_fun_add hm.differentiableAt hdE, hm.deriv,
    show 1 - α / 2 - 1 - 1 = -1 - α / 2 by ring]
  unfold curvatureScale
  ring

/-- On `0 < u ≤ 1`, a perturbation contributing at most half the main curvature
leaves a uniform negative upper bound, with `c = curvatureScale k α / 4`. -/
theorem profile_curvature {k α j u : ℝ} {E : ℝ → ℝ}
    (hk : 0 < k) (hα : 0 < α) (hα₂ : α < 2) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hE : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ (fun w => w * E w) v)
    (hdE : DifferentiableAt ℝ (deriv (fun v => v * E v)) u)
    (hpert : deriv (deriv (fun v => v * E v)) u ≤ curvatureScale k α * u ^ (-1 - α / 2) / 2) :
    deriv (deriv (profile k α j E)) u ≤ -2 * (curvatureScale k α / 4) := by
  rw [profile_deriv_two hu hE hdE]
  have hpow : 1 ≤ u ^ (-1 - α / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu₁ (by linarith)
  linarith [mul_le_mul_of_nonneg_left hpow (curvatureScale_pos hk hα hα₂).le]

/-- The density estimate specialized to the perturbed profile. The interval may start
at zero. Only continuity of the perturbation product is needed at the endpoints. -/
theorem profile_density {a b k α j : ℝ} {E : ℝ → ℝ}
    (ha₀ : 0 ≤ a) (hab : a < b) (hb₁ : b ≤ 1)
    (hk : 0 < k) (hα : 0 < α) (hα₂ : α < 2)
    (hcont : ContinuousOn (fun v => v * E v) (Icc a b))
    (hE : DifferentiableOn ℝ (fun v => v * E v) (Ioo a b))
    (hdE : DifferentiableOn ℝ (deriv (fun v => v * E v)) (Ioo a b))
    (hpert : ∀ u ∈ Ioo a b, deriv (deriv (fun v => v * E v)) u ≤
      curvatureScale k α * u ^ (-1 - α / 2) / 2)
    (ha : 0 ≤ profile k α j E a) (hb : 0 ≤ profile k α j E b) :
    IntervalIntegrable (fun u => profile k α j E u ^ (-(1 / 2 : ℝ))) volume a b ∧
    (∫ u in a..b, profile k α j E u ^ (-(1 / 2 : ℝ))) ≤
      π / √(curvatureScale k α / 4) := by
  have hc := div_pos (curvatureScale_pos hk hα hα₂) (by norm_num : (0 : ℝ) < 4)
  have hdiff (u : ℝ) (hu : u ∈ Ioo a b) :=
    (hE u hu).differentiableAt (isOpen_Ioo.mem_nhds hu)
  refine radial_density hab hc ?_ ?_ ?_ ha hb
  · have hp := Real.continuous_rpow_const (show 0 ≤ 1 - α / 2 by linarith)
    exact ((continuous_const.mul hp).continuousOn.add hcont).sub continuousOn_const
  · intro u hu
    exact (profile_hasDerivAt (ha₀.trans_lt hu.1)
      (hdiff u hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    exact profile_curvature hk hα hα₂ (ha₀.trans_lt hu.1) (hu.2.le.trans hb₁)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv => hdiff v hv)
      ((hdE u hu).differentiableAt (isOpen_Ioo.mem_nhds hu)) (hpert u hu)

end Planar.Binary
