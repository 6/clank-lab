import PassEstimates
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


namespace Plan
variable (g : Plan d)

theorem sizes {j : ℕ} (hj : 0 < j) :
    g.A+g.a j ≤ g.E j ∧ g.E j ≤ N (g.v j) d true ∧ 16*d*g.n j^d ≤ g.E j := by
  have dim := g.dim
  have lg := g.large
  have a := g.exp_big hj
  refine ⟨by nlinarith,?_,?_⟩
  · simp only [E,N,v,ite_eq_right hj.ne',↓reduceIte]
    apply two; nlinarith
  · simp only [n,E,ite_eq_right hj.ne',add_mul,pow_add,pow_mul]
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_left 16 g.top).trans
    rw [← pow_mul]
    have e := two (show 4+g.A ≤ g.A*d by nlinarith)
    rwa [pow_add] at e

theorem consumed (j : ℕ) : 2*j ≤ 500*d*(g.A+g.a j) := by
  have := g.dim; have := g.trend j; nlinarith

theorem decay {j : ℕ} (hj : 0 < j) :
    g.sc.cost j false (g.q j) ≤ Real.exp (-↑j) ∧
      g.sc.cost j true (g.w j) ≤ Real.exp (-↑j) := by
  have e : g.v j = g.A+g.a j := by simp [v,hj.ne']
  constructor
  · exact (g.first_cost hj).trans (prob_cost (by rw [e]; exact g.consumed _))
  · apply (g.second_cost hj).trans; apply prob_cost
    have m : 2 ≤ N (g.v j) d false := by
      have := g.large_v j
      exact two (show 1 ≤ 2*g.v j by omega)
    have := Nat.mul_le_mul_left (250*d*g.v j) m
    have k := g.consumed j
    rw [← e] at k; nlinarith

theorem promote {j : ℕ} (hj : 0 < j) :
    (g.sc.L j : ℝ)^d * (g.sc.cost j true (g.w j))^(g.sc.N (j,true)) ≤ g.q (j+1)/2 := by
  have ht : g.sc.N (j,true) = N (g.v j) d true := by
    change N (g.v j) (g.h j) true = N (g.v j) d true; rw [show g.h j = d by simp [h,hj.ne']]
  have nn : 0 ≤ g.sc.cost j true (g.w j) :=
    mul_nonneg (by positivity) (pp _).le
  rw [ht,q,half]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn (g.second_cost hj) _)
    (by positivity)).trans
  rw [raised]
  have le : (g.sc.L j:ℝ)^d ≤ 2^(g.E j*d) := by
    change ((↑(2^(g.E j):ℕ)):ℝ)^d ≤ _
    simp [pow_mul]
  apply spend le
  obtain ⟨va,nb,_⟩ := g.sizes hj
  have ns : 4 ≤ N (g.v j) d false := by
    have := g.large_v j
    exact two (show 2 ≤ 2*g.v j by omega)
  have vn : 16 ≤ g.v j * N (g.v j) d false := by
    have := g.large_v j; nlinarith
  have dd : 1 ≤ d*g.E j := Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (Nat.mul_pos (show 0<d by have := g.dim; omega) (by have := g.grow j; omega)))
  have := Nat.mul_le_mul_left (d*g.E j) vn
  have := Nat.mul_le_mul_left (250*d*g.v j*N (g.v j) d false) nb
  have := Nat.mul_le_mul_left d va
  rw [succ]; nlinarith

theorem seed_spend (j : ℕ) :
    (2:ℝ)^d * (g.sc.L j:ℝ)^d * Real.exp (-(g.b j : ℝ)) ≤ g.q (j+1)/2 := by
  apply (mul_le_mul_of_nonneg_left (exp_cost _) (by positivity)).trans
  rw [q,half]
  have le : (2:ℝ)^d*(g.sc.L j:ℝ)^d ≤ 2^(d+g.E j*d) := by
    change _ * ((↑(2^(g.E j):ℕ)):ℝ)^d ≤ _
    simp [pow_mul,pow_add]
  apply spend le
  unfold b; rw [succ]; have := g.large; have := g.dim; nlinarith
#print axioms promote
#print axioms seed_spend

end Plan
end Scale
end
end Sandpile.Lattice
