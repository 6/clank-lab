import Setup
import PoissonField
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : ℕ}
noncomputable section

open Classical Sandpile.Packing

open Sandpile.Boxes Sandpile.Hierarchy
open Sandpile.Endpoints Sandpile.Charges
namespace Scale


theorem tilt (z : ℝ≥0) (t : ℝ) (pos : 0 ≤ t) (k : ℕ) :
    (poissonMeasure z).real {m | m < k} ≤ Real.exp (z*Real.exp (-t) - z + k*t) := by
  let y : ℝ≥0 := ⟨z * Real.exp (-t),by positivity⟩
  let f := fun m : ℕ => Real.exp (-t)^m
  have aux : HasSum (fun m : ℕ => Real.exp (-z)*z^m / m.factorial * f m)
      (Real.exp (y-z)) := by
    convert (hasSum_one_poissonMeasure y).mul_left (Real.exp (y-z)) using 1
    · funext m
      rw [mul_div_assoc',← mul_assoc,← Real.exp_add,show (y:ℝ)-z + -y = -z by ring]
      change _ = Real.exp (-z)*((z:ℝ)*Real.exp (-t))^m / _
      rw [mul_pow]; unfold f; ring
    · simp
  have nn (m : ℕ) : 0 ≤ f m := by unfold f; positivity
  have int : Integrable f (poissonMeasure z) := by
    rw [integrable_poissonMeasure_iff]
    simp only [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    exact aux.summable
  have bd := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall nn) int
    (Real.exp (-(k*t)))
  rw [integral_poissonMeasure] at bd
  simp only [smul_eq_mul] at bd
  rw [aux.tsum_eq] at bd
  rw [Real.exp_add,show Real.exp ((k:ℝ)*t) = (Real.exp (-(k*t)))⁻¹ by rw [Real.exp_neg,inv_inv],← div_eq_mul_inv]
  apply le_trans (measureReal_mono (s₂ := {m | Real.exp (-((k:ℝ)*t)) ≤ f m}) ?_)
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact bd
  · intro i hi; unfold f; rw [Set.mem_ofPred_eq,← Real.exp_nat_mul,Real.exp_le_exp]
    have e : (i:ℝ) ≤ k := by exact_mod_cast (show i < k from hi).le
    nlinarith

theorem fact (i : ℕ) : i.factorial ≤ i^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.factorial_succ,pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))

theorem upper_mass {z : ℝ≥0} (hd : 0 < d) (lower : (d:ℝ) ≤ z) (upper : (z:ℝ) ≤ 2*d) :
    prob (12*d) ≤ (poissonMeasure z).real {4*d} := by
  rw [poissonMeasure_real_singleton]
  have ex : prob (4*d) ≤ Real.exp (-z) := by
    apply (prob_cost (show 2*(2*d) ≤ 4*d by omega)).trans
    rw [Real.exp_le_exp]; push_cast; linarith
  have r : prob (8*d) * (↑(4*d).factorial : ℝ) ≤ (z:ℝ)^(4*d) := by
    rw [prob,inv_mul_le_iff₀ (by positivity),show 8*d = 2*(4*d) by omega,pow_mul,← mul_pow]
    have f : (↑(4*d).factorial : ℝ) ≤ (↑(4*d:ℕ):ℝ)^(4*d) := by exact_mod_cast fact (4*d)
    apply f.trans; apply pow_le_pow_left₀ (by positivity)
    push_cast; linarith
  have eq : prob (12*d) = prob (4*d)*prob (8*d) := by
    rw [prob,prob,prob,show 12*d=4*d+8*d by omega,pow_add,mul_inv]
  rw [eq,le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul ex r (mul_nonneg (pp _).le (by positivity)) (Real.exp_pos _).le

theorem tilt_cost {t : ℝ} (tp : 0 ≤ t) (ts : t ≤ 1/8) :
    (1+8*t)*Real.exp (-t) - (1+8*t) ≤ -t*(1+5*t) := by
  have ex : Real.exp (-t) ≤ (1+t)⁻¹ := by
    rw [Real.exp_neg,inv_le_inv₀ (by positivity) (by positivity)]
    linarith [Real.add_one_le_exp t]
  rw [sub_le_iff_le_add]
  apply (mul_le_mul_of_nonneg_left ex (by positivity)).trans
  rw [mul_inv_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ts (sq_nonneg t)]

theorem low_mass {ε : ℝ≥0} (g : Setup ε d) (lt : ε < 1/4) :
    (poissonMeasure (rate ε d)).real {m | m < d+2*g.s} ≤ prob g.P / 2 := by
  let t : ℝ := ε/8
  have tp : 0 ≤ t := by unfold t; positivity
  have ts : t ≤ 1/8 := by
    have l : (ε:ℝ) < 1/4 := by exact_mod_cast lt
    unfold t; linarith
  have e : (rate ε d : ℝ) = (1+8*t)*d := by simp [rate,t]; left; ring
  have k : (↑(d+2*g.s:ℕ):ℝ) ≤ (1+4*t)*d := by
    push_cast; unfold t; linarith [g.middle]
  refine (tilt _ t tp _).trans ?_
  rw [half]
  apply le_trans _ (exp_cost _)
  rw [Real.exp_le_exp,e]; push_cast
  have m : (g.P:ℝ)+1 ≤ t^2*d := g.tail
  have u := mul_le_mul_of_nonneg_right (tilt_cost tp ts) (show (0:ℝ) ≤ d by positivity)
  push_cast at k
  nlinarith [mul_le_mul_of_nonneg_right k tp]

theorem flag_budget {r : ℕ} (hd : 0 < d) (hr : r ≤ d) :
    (r:ℝ)*prob (16*d) ≤ prob (12*d) ∧ (r:ℝ)*prob (16*d) ≤ 1/2 := by
  have e : (r:ℝ) ≤ 2^d := by exact_mod_cast hr.trans ((Nat.le_succ _).trans (low d))
  have l := spend e (show d+12*d ≤ 16*d by omega)
  exact ⟨l,l.trans (by simpa [prob] using anti (show 1 ≤ 12*d by omega))⟩

#print axioms low_mass
#print axioms upper_mass

end Scale
end
end Sandpile.Lattice
