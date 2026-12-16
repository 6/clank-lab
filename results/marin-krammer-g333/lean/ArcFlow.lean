import Picard
import Arrangement
import CircleODE
import Mathlib.Analysis.Calculus.ContDiff.Basic

/- Smooth arcs and their formal fundamental matrices. -/
namespace Marin.Paths
open Explicit (Ix Mat)
open Rigidity Set
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1200000

variable (r : Root) (H : Mirror → Mat ℂ)
local notation "A₀" => PowerSeries ℂ

/-- The logarithmic velocities have continuous extensions. Values of
the extensions off [0,1] are immaterial. -/
def Arc {x y : X} (p : Path x y) (L : Mirror → ℝ → ℂ) : Prop :=
  ∀ a, Continuous (L a) ∧ ∃ f : ℝ → ℂ, (∀ t : I, f t = form r a (p t)) ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (L a t * f t) t

def rate (L : Mirror → ℝ → ℂ) (t : ℝ) : Mat ℂ :=
  Matrix.of fun i j => ∑ a, (L a t / unitH) * H a i j

lemma continuous_rate {x y : X} {p : Path x y} {L} (h : Arc r p L) :
    RegularRate (rate H L) :=
  by
    intro i j
    simp only [rate,Matrix.of_apply]
    exact continuous_finset_sum _ fun a _ => ((h a).1.div_const unitH).mul continuous_const

def velocity (p : Mirror) (t : ℝ) := deriv (formS r p) t / formS r p t

def traceS (p : Mirror) (b t : ℝ) := form r p (turn r 0 (b*t))

lemma smooth_S (p b) : ContDiff ℝ 1 (traceS r p b) := by
  have c : ContDiff ℝ 1 (fun t : ℝ => ((b*t*Real.pi : ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).mul contDiff_const)
  have z := (c.mul (contDiff_const (c := Complex.I))).cexp
  unfold traceS form
  split_ifs <;> simp only [turn,disc,Fin.cases_zero]
  · exact (contDiff_const.add z).sub (contDiff_const.mul (contDiff_const.sub z))
  · exact (contDiff_const.sub z).sub contDiff_const
  · exact (contDiff_const.add z).sub contDiff_const

def halfVelocity (p : Mirror) (t : ℝ) := deriv (traceS r p 1) t / traceS r p 1 t

theorem half_arc : Arc r (half r 0) (halfVelocity r) := by
  intro p
  have nz (t) : traceS r p 1 t ≠ 0 := (complement r _).mp (turn r 0 (1*t)).property p
  have h := smooth_S r p 1
  refine ⟨(h.continuous_deriv le_rfl).div h.continuous nz, traceS r p 1,?_,?_⟩
  · intro t
    simp only [traceS,one_mul]
    rfl
  intro t _
  rw [halfVelocity,div_mul_cancel₀ _ (nz t)]
  exact (h.differentiable le_rfl t).hasDerivAt

theorem full_arc : Arc r (full r 0) (velocity r) := by
  intro p
  have nz (t) : formS r p t ≠ 0 := (complement r _).mp (turn r 0 (2*t)).property p
  have h : ContDiff ℝ 1 (formS r p) := smooth_S r p 2
  refine ⟨(h.continuous_deriv le_rfl).div h.continuous nz, formS r p,fun _ => rfl,?_⟩
  intro t _
  rw [velocity,div_mul_cancel₀ _ (nz t)]
  exact (h.differentiable le_rfl t).hasDerivAt

lemma rate_eq : rate H (velocity r) = connection r H := rfl

def circleFlow := flow (connection r H)

lemma continuous_connection : RegularRate (connection r H) :=
  continuous_rate r H (full_arc r)

theorem circle_all (n t i j) :
    HasDerivAt (fun s => PowerSeries.coeff ℂ (n+1) (circleFlow r H s i j))
      ((connection r H t * Matrix.of fun k l =>
        PowerSeries.coeff ℂ n (circleFlow r H t k l)) i j) t := by
  simp only [circleFlow,coeff_flow]
  exact term_deriv (continuous_connection r H) n t i j

theorem circle_pair (t : ℝ) (i j : Ix) :
    HasDerivAt (fun s => PowerSeries.constantCoeff ℂ (circleFlow r H s i j)) 0 t ∧
    HasDerivAt (fun s => jetOne (circleFlow r H s) i j)
      ((connection r H t * (PowerSeries.constantCoeff ℂ).mapMatrix (circleFlow r H t)) i j) t := by
  constructor
  · simp only [circleFlow,← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_flow,term]
    exact hasDerivAt_const _ _
  · have h := circle_all r H 0 t i j
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact h

theorem circle_of_endpoint (T : Flat r ℂ)
    (h : T.τ (full r 0) = circleFlow r H 1) : OnCircle r T H :=
  ⟨circleFlow r H, initial _, h.symm,fun t _ => circle_pair r H t⟩

#print axioms full_arc
#print axioms circle_all
#print axioms circle_pair
end
end Marin.Paths
