import Scottish115.Local

noncomputable section
open Set Topology Filter
namespace Scottish115.Ribbon
open Hopf
variable {p q : S3} {T : S3 ≃ₜ S3} {Q : ℕ} {B : Base p q T Q}

namespace Curves
variable (C : Curves B)

theorem shift_deriv (m : Mark p q) (t : ℝ) (j : ℤ) :
    deriv (C.g m) (t+j) = phase (B.θ*j) • deriv (C.g m) t := by
  have h (x) := ((C.smooth m).differentiable (by simp) x).hasDerivAt
  have d : HasDerivAt (fun u => C.g m (u+j)) (deriv (C.g m) (t+j)) t := by
    simpa [Function.comp_def] using ((h _).scomp t ((hasDerivAt_id' t).add_const (j:ℝ)))
  simp only [C.shift] at d
  exact d.unique ((h t).const_smul (phase (B.θ*j)))

theorem shift_strip (m : Mark p q) (t : ℝ) (u : D₂) (j : ℤ) :
    strip (C.g m) (t+j,u) = phase (B.θ*j) • strip (C.g m) (t,u) := by
  simp only [strip,C.shift_deriv,C.shift,smul_add]
  rw [smul_comm Complex.I (phase _), smul_comm Complex.I (phase _),
      smul_comm (u 0) (phase _), smul_comm (u 1) (phase _)]

theorem periodic_strip (m : Mark p q) {s t : ℝ} (h : Modulo Q s t) (u : D₂) :
    strip (C.g m) (s,u) = strip (C.g m) (t,u) := by
  obtain ⟨j,rfl⟩ := h
  have h₁ := C.shift_strip m t u (j * (Q:ℤ))
  simpa only [Int.cast_mul, Int.cast_natCast, B.per, one_smul] using h₁

def chart (m : Mark p q) (t : ℝ) (u : D₂) := diskMap (C.g m) (t,u)

theorem periodic (m : Mark p q) {s t : ℝ} (h : Modulo Q s t) (u : D₂) :
    C.chart m s u = C.chart m t u := congrArg rad (C.periodic_strip m h u)

@[simp] theorem at_zero (m : Mark p q) (t : ℝ) :
    C.chart m t 0 = rad (C.g m t) := by simp [chart,diskMap]

theorem core_sep {m n : Mark p q} {s t : ℝ} (h : C.chart m s 0 = C.chart n t 0) :
    m = n ∧ Modulo Q s t := by
  rw [C.at_zero,C.at_zero] at h
  obtain ⟨r,hr,he⟩ := rad_ray (C.ne m s) (C.ne n t) h
  exact C.sep m n s t r hr he

theorem core_cont (m : Mark p q) (t : ℝ) :
    ContinuousAt (diskMap (C.g m)) (t,0) :=
  (rad_cont (v := strip (C.g m) (t,0)) (by simpa using C.ne m t)).comp
    (smooth_strip (C.smooth m)).continuous.continuousAt

end Curves
end Scottish115.Ribbon
