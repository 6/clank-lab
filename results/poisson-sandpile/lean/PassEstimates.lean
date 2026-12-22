import GeometryPlan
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


def prob (m : ℕ) : ℝ := ((2:ℝ)^m)⁻¹

theorem pp (m : ℕ) : 0 < prob m := by unfold prob; positivity
theorem anti {a b : ℕ} (l : a ≤ b) : prob b ≤ prob a := by
  unfold prob; rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact_mod_cast two l
theorem pl (m : ℕ) : prob m ≤ 1 := by simpa [prob] using anti (Nat.zero_le m)
theorem half (m : ℕ) : prob m / 2 = prob (m+1) := by
  rw [prob,prob,pow_succ,mul_inv,div_eq_mul_inv]
theorem raised (a b : ℕ) : prob a ^ b = prob (a*b) := by rw [prob,inv_pow,prob,pow_mul]
theorem spend {a b c : ℕ} {x : ℝ} (hx : x ≤ 2^a) (l : a+c ≤ b) :
    x * prob b ≤ prob c := by
  refine (mul_le_mul_of_nonneg_right hx (pp _).le).trans ?_
  unfold prob; rw [mul_inv_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity),← pow_add]
  exact_mod_cast two (show c+a ≤ b by omega)
theorem exp_cost (a : ℕ) : Real.exp (-(a:ℝ)) ≤ prob a := by
  rw [Real.exp_neg,prob,inv_le_inv₀ (by positivity) (by positivity)]
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [  Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h a
theorem prob_cost {a j : ℕ} (le : 2*j ≤ a) : prob a ≤ Real.exp (-↑j) := by
  apply (anti le).trans
  have h : Real.exp (1/2) ≤ 2 := by
    have k := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at k; exact k
  rw [Real.exp_neg,prob,inv_le_inv₀ (by positivity) (by positivity)]
  have e := pow_le_pow_left₀ (Real.exp_pos _).le h (2*j)
  rw [← Real.exp_nat_mul,show (↑(2*j):ℝ)*(1/2) = j by push_cast; ring] at e
  exact e

namespace Plan
variable (g : Plan d)
def q (j : ℕ) := prob (1000*d*(g.A+g.a j))
def w (j : ℕ) := prob (500*d*g.v j*N (g.v j) d false)
def b (j : ℕ) := 4000*d*(g.A+g.a (j+1))

theorem cost_le {j : ℕ} (hj : 0 < j) (t : Bool) {m k : ℕ}
    (le : (J (g.v j) d t + 5)*d + k ≤ m) :
    g.sc.cost j t (prob m) ≤ prob k := by
  change (7 * (Y (g.v j) (g.h j) t : ℝ))^d * prob m ≤ _
  apply spend _ le
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show g.h j = d by simp [h,hj.ne'],y_eq,pow_add]
  push_cast
  have : (0:ℝ) < 2 ^ J (g.v j) d t := by positivity
  linarith

theorem first_cost {j : ℕ} (hj : 0 < j) :
    g.sc.cost j false (g.q j) ≤ prob (500*d*g.v j) := by
  apply g.cost_le hj
  simp only [v,ite_eq_right hj.ne',J,Bool.false_eq_true,↓reduceIte]
  have := g.large; nlinarith

theorem second_cost {j : ℕ} (hj : 0 < j) :
    g.sc.cost j true (g.w j) ≤ prob (250*d*g.v j*N (g.v j) d false) := by
  apply g.cost_le hj
  have m : d ≤ N (g.v j) d false := by
    apply g.top.trans
    simp only [N,Bool.false_eq_true,↓reduceIte]
    apply two; simp only [v,ite_eq_right hj.ne']; omega
  simp only [J,↓reduceIte]
  have v4 := g.large_v j
  have hd := g.dim
  have := Nat.mul_le_mul_left (d*g.v j) m
  have := Nat.mul_le_mul_left (d*g.v j) hd
  have := Nat.mul_le_mul_left d v4
  nlinarith
#print axioms second_cost

end Plan
end Scale
end
end Sandpile.Lattice
