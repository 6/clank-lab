import BallTransport

/- Propagate a match of two frames across
   the intersection of their balls along one straight segment. -/
namespace Marin.Paths
open Metric Set Rigidity
open Explicit (Ix Mat)
noncomputable section
set_option maxHeartbeats 450000
local notation "A₀" => PowerSeries ℂ

variable (r : Root) (m : ℂ) {c d x y : V} {ρ σ : ℝ}

private def chordV (x y : V) (t : ℝ) := x + t • (y - x)

private lemma ball_line (reg : ∀ z ∈ ball c ρ, Regular z)
    (hx : x ∈ ball c ρ) (hy : y ∈ ball c ρ) (P : Mat A₀) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    DAt (fun s => ballSeries r m c (chordV x y s) * P)
      (hTimes (omega r m (chordV x y t) (y-x)) * (ballSeries r m c (chordV x y t) * P)) t := by
  have dz : HasDerivAt (chordV x y) (y-x) t := by
    simpa only [one_smul,chordV] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have h : chordV x y t ∈ ball c ρ := by
    have b := blend (convex_ball c ρ) ⟨t,ht⟩ hx hy
    change (1-t) • x + t • y ∈ ball c ρ at b
    rw [sub_smul,one_smul] at b
    rw [chordV,smul_sub,← add_sub_assoc,add_sub_right_comm]
    exact b
  have der : DAt (fun s => ballSeries r m c (chordV x y s))
      (hTimes (omega r m (chordV x y t) (y-x)) * ballSeries r m c (chordV x y t)) t := by
    intro n i j
    cases n with
    | zero =>
      simp only [component_base,ballSeries,Matrix.of_apply,PowerSeries.coeff_mk,ballCoeff]
      exact hasDerivAt_const _ _
    | succ n =>
      rw [component_step,ball_component]
      simp only [ballSeries,Matrix.of_apply,PowerSeries.coeff_mk]
      simpa only [Function.comp_def,frameForm_apply] using
        ((ballCoeff_step r m reg n i j).2 _ h).comp_hasDerivAt t dz
  simpa only [mul_zero,add_zero,mul_assoc] using der.mul (DAt.const P t)

theorem ball_overlap (hc : ∀ z ∈ ball c ρ, Regular z) (hd : ∀ z ∈ ball d σ, Regular z)
    (hx : x ∈ ball c ρ ∩ ball d σ) (hy : y ∈ ball c ρ ∩ ball d σ)
    {P Q : Mat A₀} (start : ballSeries r m c x * P = ballSeries r m d x * Q) :
    ballSeries r m c y * P = ballSeries r m d y * Q := by
  have e := equation_unique (A := fun t => omega r m (chordV x y t) (y-x))
    (U := fun t => ballSeries r m c (chordV x y t) * P)
    (V := fun t => ballSeries r m d (chordV x y t) * Q)
    (ball_line r m hc hx.1 hy.1 P) (ball_line r m hd hx.2 hy.2 Q)
    (by simpa [chordV] using start)
  simpa [chordV] using e

#print axioms ball_overlap
end
end Marin.Paths
