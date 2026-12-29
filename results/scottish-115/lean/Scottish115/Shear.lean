import Scottish115.Steering
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness

/-! Shears preserve increasingly coarse finite subgroups of the common
phase action. The remaining symmetry rules out a locally constant driving
function except at a pole. -/

noncomputable section
open Set Complex Filter Topology
namespace Scottish115.Hopf

def drive (k : ℕ) (x : M) : ℝ := ((z x)^k).re

theorem cont_drive (k : ℕ) : Continuous (drive k) := continuous_re.comp (cont_z.pow k)

def shear (k : ℕ) (L : ℝ) : M ≃ₜ M where
  toFun x := twist (L * drive k x) x
  invFun x := twist (-(L * drive k x)) x
  left_inv x := by
    change twist (-(L * drive k x)) (twist (L * drive k x) x) = x
    rw [← twist_add, neg_add_cancel, twist_zero]
  right_inv x := by
    change twist (L * drive k x) (twist (-(L * drive k x)) x) = x
    rw [← twist_add, add_neg_cancel, twist_zero]
  continuous_toFun := cont_twist (continuous_const.mul (cont_drive k)) continuous_id
  continuous_invFun := cont_twist (continuous_const.mul (cont_drive k)).neg continuous_id

theorem shear_apply (k : ℕ) (L : ℝ) (x : M) :
    shear k L x = twist (L * drive k x) x := rfl

structure Stage (H : M ≃ₜ M) (k : ℕ) : Prop where
  comm : ∀ s : ℝ, phase s ^ k = 1 → ∀ x, H (rot s x) = rot s (H x)
  az : ∀ x t, AnalyticAt ℝ (fun u => z (H (rot u x))) t
  aw : ∀ x t, AnalyticAt ℝ (fun u => w (H (rot u x))) t

theorem analytic_phase (t : ℝ) : AnalyticAt ℝ phase t := by
  have h : AnalyticAt ℝ (fun u : ℝ => (u:ℂ) * (2 * (Real.pi:ℂ) * I)) t :=
    (ofRealCLM.analyticAt _).mul analyticAt_const
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h

theorem start (k : ℕ) : Stage (Homeomorph.refl M) k where
  comm _ _ _ := rfl
  az _ t := (analytic_phase t).mul analyticAt_const
  aw _ t := (analytic_phase t).mul analyticAt_const

variable {H : M ≃ₜ M} {k : ℕ}

theorem Stage.mixed (h : Stage H k) : Stage (H.trans mixing) k where
  comm s hs x := by
    change mix (H (rot s x)) = rot s (mix (H x))
    rw [h.comm s hs, mix_rot]
  az x t := ((h.az x t).add (h.aw x t)).div_const
  aw x t := ((h.az x t).sub (h.aw x t)).div_const

theorem Stage.analytic_drive {n : ℕ} (h : Stage H n) (k : ℕ) (x : M) (t : ℝ) :
    AnalyticAt ℝ (fun u => drive k (H (rot u x))) t :=
  (reCLM.analyticAt _).comp ((h.az x t).pow k)

theorem Stage.sheared (h : Stage H (k*4)) (L : ℝ) : Stage (H.trans (shear k L)) k where
  comm s hs x := by
    have hs' : phase s ^ (k*4) = 1 := by rw [pow_mul, hs, one_pow]
    have hd (y : M) : drive k (rot s y) = drive k y := by simp [drive, mul_pow, hs]
    simp only [Homeomorph.trans_apply, shear_apply, h.comm s hs', hd, twist_rot]
  az x t := h.az x t
  aw x t := by
    have ha : AnalyticAt ℝ (fun u => L * drive k (H (rot u x))) t :=
      analyticAt_const.mul (h.analytic_drive k x t)
    exact ((analytic_phase _).comp ha).mul (h.aw x t)

/-- Local constancy on a time interval forces the first coordinate to be
zero there. The factor four gives both real and imaginary parts. -/
theorem Stage.varies (h : Stage H (k*4)) (hk : 0 < k) (x : M) (t : ℝ)
    (hz : z (H (rot t x)) ≠ 0) :
    ∃ᶠ u in 𝓝 t, drive k (H (rot u x)) ≠ drive k (H (rot t x)) := by
  intro hno
  have he : (fun u => drive k (H (rot u x))) =ᶠ[𝓝 t] fun _ => drive k (H (rot t x)) := by
    simpa [Filter.EventuallyEq] using hno
  have han : AnalyticOnNhd ℝ (fun u => drive k (H (rot u x))) univ :=
    fun u _ => h.analytic_drive k x u
  have hall := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ t) he
  let a := z (H (rot t x))^k
  have quarter (u : ℝ) (hu : phase u ^ 4 = 1) : (phase u * a).re = a.re := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h₁ : phase (u/k) ^ k = phase u := by rw [phase_pow, mul_div_cancel₀ _ hk'.ne']
    have h₂ : phase (u/k) ^ (k*4) = 1 := by rw [pow_mul, h₁, hu]
    have hv := hall (mem_univ (u/k+t))
    simp only [rot_add, h.comm _ h₂, drive, rot_z, mul_pow, h₁] at hv
    exact hv
  have hre := quarter (1/2) (by rw [phase_half]; norm_num)
  have him := quarter (1/4) (by rw [phase_quarter]; norm_num [show (4:ℕ) = 2*2 by decide, pow_mul])
  rw [phase_half, neg_one_mul, neg_re] at hre
  rw [phase_quarter, I_mul_re] at him
  have hn : a ≠ 0 := pow_ne_zero _ hz
  exact hn (Complex.ext (by simp; linarith) (by simp; linarith))

end Scottish115.Hopf
