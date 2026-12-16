import Covariance
import DiscRec

/- Pull back the nine logarithmic forms to
   d(z)=(0,2-z,2+z). Use z d/dz to cancel the S pole. -/
namespace Marin.Paths
noncomputable section
open Rigidity Complex
open Explicit (Mat)
set_option maxHeartbeats 1200000

variable (r : Root) (m : ℂ)

def ray (t : ℝ) : ℂ := exp (((t * Real.pi : ℝ) : ℂ) * I)

lemma ray_mem (t) : ray t ∈ region := by
  simp only [region,Metric.mem_ball,dist_zero_right,ray,norm_exp_ofReal_mul_I]
  norm_num

lemma ray_deriv (t) : HasDerivAt ray (ray t * unitH) t := by
  simpa only [one_mul] using
    ((((hasDerivAt_id' t).mul_const Real.pi).ofReal_comp).mul_const I).cexp

lemma unitH_ne : unitH ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero

def affineS (p : Mirror) (z : ℂ) := hyperplane r p (disc r 0 z)

def linearS (p : Mirror) : ℂ :=
  if p.1 = 0 then 1 + phase r p.2 else if p.1 = 1 then -1 else 1

lemma affine_formula (p z) : affineS r p z = center r p + linearS r p * z := by
  simp only [affineS,hyperplane,disc,Fin.cases_zero,center,linearS]
  split_ifs <;> ring

lemma affine_regular {z : ℂ} (hz : z ∈ region) (hn : z ≠ 0) :
    Regular (disc r 0 z) := by
  simp only [region,Metric.mem_ball,dist_zero_right] at hz
  refine ⟨sep ?_,sep ?_,?_⟩
  · change ‖(0:ℂ)‖ < ‖2-z‖
    rw [norm_zero,norm_pos_iff,sub_ne_zero]
    rintro rfl
    norm_num at hz
  · change ‖(0:ℂ)‖ < ‖2+z‖
    rw [norm_zero,norm_pos_iff]
    intro e
    rw [eq_neg_of_add_eq_zero_right e] at hz
    norm_num at hz
  change (2-z)^3 ≠ (2+z)^3
  intro e
  have v : z^2 = -12 := by
    apply mul_left_cancel₀ hn
    linear_combination -e/2
  have n := congrArg norm v
  norm_num [norm_pow] at n
  nlinarith [norm_nonneg z]

lemma affine_ne {p} (hp : p ≠ gen 0) {z} (hz : z ∈ region) : affineS r p z ≠ 0 := by
  rcases eq_or_ne z 0 with e|e
  · subst z
    exact fun h => hp ((at_center r 0 p).mp h)
  exact (complement r _).mp (affine_regular r hz e) p

def weightS (p : Mirror) (z : ℂ) : ℂ :=
  if p = gen 0 then 1 else linearS r p * z / affineS r p z

lemma weight_hol (p) : DifferentiableOn ℂ (weightS r p) region := by
  unfold weightS
  by_cases h : p = gen 0
  · simp only [if_pos h]
    exact differentiableOn_const _
  simp only [if_neg h]
  apply ((differentiableOn_const _).mul differentiableOn_id).div _ (fun _ hz => affine_ne r h hz)
  simp_rw [show affineS r p = fun z => center r p + linearS r p * z from funext (affine_formula r p)]
  fun_prop

def discRate (z : ℂ) : Mat ℂ := ∑ p, weightS r p z • residues m p

theorem disc_hol : Hol (discRate r m) := by
  intro i j
  simp only [discRate,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact DifferentiableOn.sum fun p _ => (weight_hol r p).mul (differentiableOn_const _)

theorem disc_residue : discRate r m 0 = residueS m := by
  rw [discRate,Finset.sum_eq_single (gen 0)]
  · simp [weightS,at_zero]
  · intro p _ hp
    simp [weightS,hp]
  · simp

lemma trace_formula (p) : traceS r p 1 = fun t => affineS r p (ray t) := by
  funext t
  rw [traceS,one_mul]
  rfl

lemma trace_ne (p t) : traceS r p 1 t ≠ 0 :=
  (complement r _).mp (turn r 0 (1*t)).property p

lemma ray_weight (p t) : weightS r p (ray t) = halfVelocity r p t / unitH := by
  have d : HasDerivAt (traceS r p 1) (linearS r p * (ray t * unitH)) t := by
    rw [trace_formula]
    simp_rw [affine_formula]
    exact ((ray_deriv t).const_mul _).const_add _
  have ne := trace_ne r p t
  rw [trace_formula] at ne
  rw [halfVelocity,d.deriv,trace_formula,weightS]
  split_ifs with h
  · subst p
    have a : affineS r (gen 0) (ray t) = linearS r (gen 0) * ray t := by
      rw [affine_formula,show center r (gen 0) = 0 by change 2*(1-(1:ℂ)) = 0; ring,zero_add]
    rw [← mul_assoc,← a,mul_div_cancel_left₀ _ ne,div_self unitH_ne]
  field_simp [unitH_ne]
  ring

theorem ray_rate (t) : discRate r m (ray t) = rate (residues m) (halfVelocity r) t := by
  simp only [discRate,rate_sum,ray_weight]

#print axioms disc_hol
#print axioms disc_residue
#print axioms ray_rate
end
end Marin.Paths
