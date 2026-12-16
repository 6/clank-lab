import Cover
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/- Compute logarithmic increments on the
   actual S circle. Scale each form by a nonzero constant at will. -/
namespace Marin.Paths
open Rigidity Complex
noncomputable section
set_option maxHeartbeats 1400000
variable (r : Root)

def form (p : Mirror) (x : X) : ℂ :=
  if p.1 = 0 then x.val.2.2 - phase r p.2 * x.val.2.1
  else if p.1 = 1 then x.val.2.1 - phase r p.2 * x.val.1
  else x.val.2.2 - phase r (-p.2) * x.val.1

lemma form_cont (p) : Continuous (form r p) := by
  unfold form
  split_ifs <;> fun_prop

lemma spread {j} (h : j ≠ (0 : Fin 3)) : ‖1 + phase r j‖ < ‖2 * (1 - phase r j)‖ := by
  let a := phase r j
  have ne : a ≠ 1 := fun e => h (faithful_phase r (show phase r j = phase r 0 from e))
  have ca : a^3 = 1 := phase_cube r j
  have poly : a^2+a+1 = 0 := by
    apply (mul_eq_zero.mp (show (a-1)*(a^2+a+1) = 0 by
      linear_combination ca)).resolve_left (sub_ne_zero.mpr ne)
  have n : ‖a‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg a) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,show a^3 = 1 from phase_cube r j,norm_one,one_pow]
  have v : ‖1-a‖ ^ 2 = 3 := by
    rw [← norm_pow,show (1-a)^2 = -(3*a) by linear_combination poly]
    norm_num [norm_mul,n]
  change ‖1+a‖ < ‖2*(1-a)‖
  norm_num [norm_mul]
  nlinarith [norm_add_le (1:ℂ) a,norm_one (α := ℂ),norm_nonneg (1-a)]

def center (p : Mirror) : ℂ := if p.1 = 0 then 2*(1-phase r p.2) else 2

lemma other {p} (hp : p ≠ gen 0) (t : ℝ) :
    ‖form r p (turn r 0 (2*t)) - center r p‖ < ‖center r p‖ := by
  let z := exp (((2*t*Real.pi : ℝ) : ℂ) * I)
  have nz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  change ‖(if p.1 = 0 then 2+z-phase r p.2*(2-z) else if p.1 = 1
    then 2-z-phase r p.2*0 else 2+z-phase r (-p.2)*0) - center r p‖ < _
  unfold center
  split_ifs with h
  · rw [show 2+z-phase r p.2*(2-z)-2*(1-phase r p.2) =
        (1+phase r p.2)*z by ring,norm_mul,nz,mul_one]
    exact spread r (fun e => hp (Prod.ext h e))
  · simp [sub_eq_add_neg,nz]
  · simp [nz]


def unitH : ℂ := (Real.pi : ℂ) * I
def formS (p : Mirror) (t : ℝ) := form r p (turn r 0 (2*t))
def angle (t : ℝ) : ℂ := ((2*t*Real.pi : ℝ) : ℂ) * I

lemma form_zero : formS r (gen 0) = fun t => 2 * exp (angle t) := by
  funext t
  change 2+exp (angle t) - phase r 0 * (2-exp (angle t)) = _
  rw [show phase r 0 = 1 by rfl]
  ring

def logS (p : Mirror) (t : ℝ) := if p = gen 0 then angle t else
  log (formS r p t / center r p)

lemma safe {p} (hp : p ≠ gen 0) (t : ℝ) :
    center r p ≠ 0 ∧ formS r p t / center r p ∈ slitPlane := by
  have pos : 0 < ‖center r p‖ := lt_of_le_of_lt (norm_nonneg _) (other r hp 0)
  have ne := norm_pos_iff.mp pos
  have h : ‖1 - formS r p t / center r p‖ < 1 := by
    rw [show 1 - formS r p t / center r p = (center r p - formS r p t) / center r p by
      rw [sub_div,div_self ne],norm_div,div_lt_one pos,norm_sub_rev]
    exact other r hp t
  refine ⟨ne,mem_slitPlane_iff.mpr (Or.inl ?_)⟩
  have := re_le_norm (1-formS r p t / center r p)
  rw [sub_re,one_re] at this
  linarith

theorem wind (p) : logS r p 1 - logS r p 0 = if p = gen 0 then 2*unitH else 0 := by
  by_cases hp : p = gen 0
  · simp [logS,hp,angle,unitH,mul_assoc]
  · have endpt : formS r p 1 = formS r p 0 :=
      congrArg (form r p) ((full r 0).target.trans (full r 0).source.symm)
    simp [logS,hp,endpt]

#print axioms wind
end
end Marin.Paths
