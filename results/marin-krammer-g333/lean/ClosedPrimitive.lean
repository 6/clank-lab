import BallPrimitive

/- Convert equality of directional derivatives
   into the symmetry needed for the Fréchet derivative of the primitive. -/
namespace Marin.Paths
noncomputable section
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [ProperSpace E] in
lemma line_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} {L : E →L[ℝ] Y} {x : E} (h : HasFDerivAt f L x) (v : E) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (L v) 0 := by
  have d : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact h.comp_hasDerivAt_of_eq 0 d (by simp)

theorem closed_primitive {c : E} {ρ : ℝ} {f : E → E →L[ℝ] ℂ}
    (hf : ContDiffOn ℝ 1 f (ball c ρ))
    (hs : ∀ x ∈ ball c ρ, ∀ v w : E, ∃ D : ℂ,
      HasDerivAt (fun s : ℝ => f (x + s • v) w) D 0 ∧
      HasDerivAt (fun s : ℝ => f (x + s • w) v) D 0) :
    ContDiffOn ℝ 1 (ballPrim c f) (ball c ρ) ∧
      ∀ x ∈ ball c ρ, HasFDerivAt (ballPrim c f) (f x) x := by
  have sym (x) (hx : x ∈ ball c ρ) (v w : E) :
      fderiv ℝ f x v w = fderiv ℝ f x w v := by
    have d := ((hf.differentiableOn le_rfl).differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt
    have eval (a b : E) : HasDerivAt (fun s : ℝ => f (x + s • a) b)
        (fderiv ℝ f x a b) 0 := by
      simpa only [map_zero,add_zero] using
        (line_deriv d a).clm_apply (hasDerivAt_const (0:ℝ) b)
    obtain ⟨_,h,k⟩ := hs x hx v w
    exact ((eval v w).unique h).trans (k.unique (eval w v))
  have d (x) (hx : x ∈ ball c ρ) := ballPrim_deriv hf sym hx
  refine ⟨?_,d⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr
  refine ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr ?_⟩
  exact hf.continuousOn.congr fun x hx => (d x hx).fderiv

#print axioms closed_primitive
end
end Marin.Paths
