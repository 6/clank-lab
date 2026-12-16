import FrameForm

/- Integrate successive coefficients with zero
   initial data in positive degree. No power series convergence needed. -/
namespace Marin.Paths
open Rigidity
open Explicit (Ix Mat)
open Metric
noncomputable section
set_option maxHeartbeats 350000

variable (r : Root) (m : ℂ) (c : V)

def ballCoeff : ℕ → V → Mat ℂ
  | 0 => fun _ => 1
  | n+1 => fun x => Matrix.of fun i j =>
      ballPrim c (frameForm r m (ballCoeff n) i j) x

theorem ballCoeff_center (n : ℕ) : ballCoeff r m c (n+1) c = 0 := by
  ext i j
  simp [ballCoeff,ballPrim]

variable {c} {ρ : ℝ} (reg : ∀ x ∈ ball c ρ, Regular x)

include reg in
theorem ballCoeff_step (n : ℕ) (i j : Ix) :
    ContDiffOn ℝ 1 (fun x => ballCoeff r m c (n+1) x i j) (ball c ρ) ∧
    ∀ x ∈ ball c ρ, HasFDerivAt (fun y => ballCoeff r m c (n+1) y i j)
      (frameForm r m (ballCoeff r m c n) i j x) x := by
  induction n generalizing i j with
  | zero =>
    simp only [ballCoeff,Matrix.of_apply]
    apply closed_primitive (frameForm_smooth r m reg (F := fun _ => 1) (fun _ _ => contDiffOn_const) i j)
    intro x hx v w
    simp only [frameForm_apply]
    apply closed_step r m (reg x hx) (F := fun _ => 1) (G := 0)
    intro u k l
    simp only [mul_zero,Matrix.zero_apply]
    exact hasDerivAt_const _ _
  | succ n ih =>
    simp only [ballCoeff.eq_2 r m c (n+1), Matrix.of_apply]
    apply closed_primitive (frameForm_smooth r m reg (F := ballCoeff r m c (n+1))
      (fun k l => (ih k l).1) i j)
    intro x hx v w
    simp only [frameForm_apply]
    apply closed_step r m (reg x hx) (F := ballCoeff r m c (n+1)) (G := ballCoeff r m c n x)
    intro u k l
    simpa only [frameForm_apply] using line_deriv ((ih k l).2 x hx) u

#print axioms ballCoeff_center
#print axioms ballCoeff_step
end
end Marin.Paths
