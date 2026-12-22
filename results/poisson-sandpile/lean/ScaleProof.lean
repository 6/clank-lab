import Promotion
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

structure Start (g : Plan d) (s P : ℕ) : Prop where
  room : 9 ≤ s
  many : 40*d ≤ s*g.B
  first : 4000*d*(g.A+g.B) ≤ 2^d
  defect : g.B*d + (g.A+1)*(s/2) + (1000*d*(g.A+g.B)+1) ≤ P*(s/2)

variable {s P : ℕ}
theorem seed_space {j : ℕ} (hj : 0 < j) :
    g.b j ≤ 2^(g.E j) ∧ 2*(F (g.v j) (g.h j)+2) ≤ g.E j := by
  have hd := g.dim
  have lg := g.large
  have big := g.exp_big hj
  constructor
  · obtain ⟨v,_,_⟩ := g.sizes hj
    have le : g.b j ≤ 2^13 * (2^g.A * g.E j) := by
      unfold b; rw [succ]
      have := Nat.mul_le_mul_left d v
      have := Nat.mul_le_mul_right (g.E j) g.top
      nlinarith
    apply le.trans
    conv_lhs => rhs; rhs; rw [E,ite_eq_right hj.ne']
    rw [← pow_add,← pow_add]; apply two
    nlinarith
  · simp only [F,v,h,ite_eq_right hj.ne']
    nlinarith

theorem seed_power (init : g.Start s P) (j m : ℕ) (sm : s ≤ m) :
    ∃ t : ℕ, g.b j ≤ 2^t ∧
      t+16*d*g.n j^d+(F (g.v j) (g.h j)+2)*m ≤ g.E j*m := by
  by_cases e : j = 0
  · subst j
    refine ⟨d,by simpa [b,a] using init.first,?_⟩
    simp only [n,a,pow_zero,one_pow,mul_one,v,h,F,E,↓reduceIte]
    have := Nat.mul_le_mul_right g.B sm
    have := init.many
    have := Nat.mul_le_mul_left m g.base
    nlinarith
  · obtain ⟨bnd,l⟩ := g.seed_space (show 0 < j by omega)
    have := (g.sizes (show 0 < j by omega)).2.2
    have := Nat.mul_le_mul_right m l
    have := Nat.mul_le_mul_left (g.E j) (init.room.trans sm)
    exact ⟨g.E j,bnd,by nlinarith⟩

theorem seed (init : g.Start s P) (j m k : ℕ) (sm : s ≤ m)
    (bound : g.sc.L j ^ m ≤ k * g.sc.loss j ^ m) :
    (g.b j:ℝ) ≤ (k:ℝ)*prob (16*d)^(g.sc.n j ^ d) := by
  obtain ⟨t,l,r⟩ := g.seed_power init j m sm
  have le : g.b j * 2^(16*d*g.n j^d) ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^((F (g.v j) (g.h j)+2)*m) by positivity)
    have hh := bound.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (g.loss_le j) m))
    rw [← pow_mul] at hh
    apply le_trans _ hh
    change _ ≤ ((2:ℕ)^g.E j)^m
    rw [← pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)).trans
    rw [← pow_add,← pow_add]
    exact two r
  rw [raised,prob,le_mul_inv_iff₀ (by positivity)]
  change (g.b j:ℝ)*2^(16*d*g.n j^d) ≤ k
  exact_mod_cast le

def estimates (init : g.Start s P) : g.sc.Estimates s (prob P) (prob (16*d)) where
  q := g.q
  w := g.w
  b j := g.b j
  pad := g.padding
  pos _ := (pp _).le
  wp _ := (pp _).le
  qsmall j _ := prob_cost (by have := g.consumed j; nlinarith)
  init := by
    have nn : g.sc.n 1 = 2^g.B := by change g.n 1 = _; simp [n,a]
    have db : 2*(d:ℝ) ≤ 2^(g.A+1) := by
      rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast g.top) (by norm_num)
    rw [nn,q,half,raised,← mul_assoc]
    have va : g.a 1 = g.B := by simp [a]
    rw [va]
    apply spend _ init.defect
    rw [pow_add,pow_mul,pow_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) db _) (by positivity)
  first j hj := by
    have h1 : g.sc.N (j,false) = N (g.v j) d false := rfl
    have nn : 0 ≤ g.sc.cost j false (g.q j) := mul_nonneg (by positivity) (pp _).le
    rw [h1]
    exact (pow_le_pow_left₀ nn (g.first_cost hj) _).trans_eq (raised _ _)
  small _ hj := (g.decay hj).1
  big _ hj := (g.decay hj).2
  second _ := g.promote
  rate := g.seed init
  seed := g.seed_spend

#print axioms estimates

end Plan
end Scale
end
end Sandpile.Lattice
