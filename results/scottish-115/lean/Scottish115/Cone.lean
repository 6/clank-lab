import Scottish115.Curves
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Topology Filter Module
open scoped ContDiff
namespace Scottish115.Ribbon
open Hopf

abbrev D₂ := EuclideanSpace ℝ (Fin 2)
abbrev X := ℝ × D₂
abbrev Cone := X × ℝ

def strip (g : ℝ → V) (x : X) : V :=
  g x.1 + x.2 0 • (Complex.I • deriv g x.1) + x.2 1 • (Complex.I • g x.1)

def cone (g : ℝ → V) (y : Cone) : V := y.2 • strip g y.1

@[simp] theorem strip_zero (g : ℝ → V) (t : ℝ) : strip g (t,0) = g t := by simp [strip]

variable {g : ℝ → V}

theorem smooth_strip (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (strip g) := by
  have hd := (contDiff_infty_iff_deriv.mp h).2
  have hp (i : Fin 2) : ContDiff ℝ ∞ (fun x : X => x.2 i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) i).contDiff.comp contDiff_snd
  unfold strip
  fun_prop

theorem smooth_cone (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (cone g) :=
  contDiff_snd.smul ((smooth_strip h).comp contDiff_fst)

/-- The derivative of the thickening with an extra real radial variable,
computed by restricting to a line. -/
theorem dcone (h : ContDiff ℝ ∞ g) (t : ℝ) (v : Cone) :
    fderiv ℝ (cone g) ((t,0),1) v =
      v.1.1 • deriv g t + v.1.2 0 • (Complex.I • deriv g t) +
        v.1.2 1 • (Complex.I • g t) + v.2 • g t := by
  let y : Cone := ((t,0),1)
  let γ := fun s : ℝ => y + s • v
  have γ₀ : γ 0 = y := by simp [γ]
  have line : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have der := (((smooth_cone h).differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 line
  rw [γ₀] at der
  have dt : HasDerivAt (fun s => (γ s).1.1) v.1.1 0 := by
    simpa [γ, y] using (((hasDerivAt_id' (0:ℝ)).mul_const v.1.1).const_add t)
  have dr : HasDerivAt (fun s => (γ s).2) v.2 0 := by
    simpa [γ,y] using (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add 1)
  have dx (i : Fin 2) : HasDerivAt (fun s => (γ s).1.2 i) (v.1.2 i) 0 := by
    simpa [γ,y] using ((hasDerivAt_id' (0:ℝ)).mul_const (v.1.2 i))
  have dg := ((h.differentiable (by simp) _).hasDerivAt.scomp 0 dt)
  have d' := (((contDiff_infty_iff_deriv.mp h).2.differentiable (by simp) _).hasDerivAt.scomp 0 dt)
  have de := dr.smul ((dg.add ((dx 0).smul (d'.const_smul Complex.I))).add
    ((dx 1).smul (dg.const_smul Complex.I)))
  have e := der.unique de
  simpa [γ₀,y, Function.comp_def] using e


private theorem indep {x y : V} (hx : x ≠ 0) (hy : ∀ c : ℂ, y ≠ c • x)
    {a b : ℂ} (h : a • y + b • x = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_add] at h
    exact ⟨ha, (smul_eq_zero.mp h).resolve_right hx⟩
  apply (hy (a⁻¹ * -b) _).elim
  rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left h, inv_smul_smul₀ ha]

private theorem coords_zero {a b : ℝ} (h : (a:ℂ) + b * Complex.I = 0) : a = 0 ∧ b = 0 := by
  exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

private theorem combine (a b : ℝ) (x : V) :
    ((a:ℂ) + b * Complex.I) • x = a • x + b • (Complex.I • x) := by
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem cone_inj (h : ContDiff ℝ ∞ g) (t : ℝ) (hn : g t ≠ 0)
    (hi : ∀ c : ℂ, deriv g t ≠ c • g t) :
    Function.Injective (fderiv ℝ (cone g) ((t,0),1)) := by
  have ker (v : Cone) (he : fderiv ℝ (cone g) ((t,0),1) v = 0) : v = 0 := by
    rw [dcone h, add_assoc (_ + _), add_comm (_ • (Complex.I • g t)),
      ← combine, ← combine] at he
    obtain ⟨h₁,h₂⟩ := indep hn hi he
    obtain ⟨hv,ha⟩ := coords_zero h₁
    obtain ⟨hr,hb⟩ := coords_zero h₂
    exact Prod.ext (Prod.ext hv (PiLp.ext (Fin.forall_fin_two.mpr ⟨ha,hb⟩))) hr
  intro v w he
  exact sub_eq_zero.mp (ker (v-w) (by rw [map_sub, he, sub_self]))

theorem cone_homeo (h : ContDiff ℝ ∞ g) (t : ℝ) (hn : g t ≠ 0)
    (hi : ∀ c : ℂ, deriv g t ≠ c • g t) :
    ∃ e : OpenPartialHomeomorph Cone V, (e : Cone → V) = cone g ∧
      ((t,0),1) ∈ e.source := by
  let y : Cone := ((t,0),1)
  let f := fderiv ℝ (cone g) y
  have eq : finrank ℝ Cone = finrank ℝ V := by
    simp [finrank_prod, rankV, finrank_euclideanSpace]
  let F := (LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap
    (cone_inj h t hn hi) eq).toContinuousLinearEquiv
  have df : HasFDerivAt (cone g) (F : Cone →L[ℝ] V) y :=
    ((smooth_cone h).differentiable (by simp) y).hasFDerivAt
  have H := (smooth_cone h).contDiffAt (x := y)
  exact ⟨H.toOpenPartialHomeomorph _ df (by simp), rfl,
    H.mem_toOpenPartialHomeomorph_source df (by simp)⟩

end Scottish115.Ribbon
