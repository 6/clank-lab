import Plan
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

theorem growth (j : ℕ) : 100*Y (g.v j) (g.h j) false + 100*Y (g.v j) (g.h j) true ≤ g.L j := by
  have b := g.floorE j
  have e := two b
  rw [show F (g.v j) (g.h j)+2 = F (g.v j) (g.h j)+1+1 by omega,pow_succ] at e
  unfold L
  have := y_bound (g.large_v j) (g.h j) false
  have := y_bound (g.large_v j) (g.h j) true
  omega

theorem fit (p : Pass) (hp : 0 < p.1) :
    Sandpile.Endpoints.reach
      (budget d (D (g.v p.1) p.2) (N (g.v p.1) (g.h p.1) p.2) (g.n p.1))
      (g.modQ p) ≤ (↑(R (g.v p.1) (g.h p.1) p.2 / 5) : ℤ)*g.n p.1 := by
  have he : g.h p.1 = d := by simp [h,hp.ne']
  rw [he]
  have v5 : 5 ≤ g.v p.1 := by simp [v,hp.ne']; have := g.large; omega
  have dv : d*g.n p.1 ≤ 2^g.v p.1 := by
    simp only [v,ite_eq_right hp.ne',pow_add,n]
    exact Nat.mul_le_mul_right _ g.top
  have le := radius_pad v5 (show 0 < d by have := g.dim; omega) (g.unit _) dv p.2
  have a := Nat.le_of_mul_le_mul_right le (g.unit _)
  let b := 3*budget d (D (g.v p.1) p.2) (N (g.v p.1) d p.2) (g.n p.1)+2
  have k : b*8 ≤ R (g.v p.1) d p.2 / 5 := by unfold b; omega
  have w : g.modQ p ≤ 8*(g.n p.1:ℤ) := by unfold modQ; split <;> omega
  refine (mul_le_mul_of_nonneg_left w (Int.natCast_nonneg b)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (by omega)

def sc : Schedule d where
  n := g.n
  L := g.L
  H := g.planes
  Q := g.modQ
  D p := D (g.v p.1) p.2
  N p := N (g.v p.1) (g.h p.1) p.2
  R p := R (g.v p.1) (g.h p.1) p.2
  start := by simp [n,a]
  unit := g.unit
  pos j := two (show 1 ≤ g.E j by have := g.grow j; omega)
  next := g.next
  mono j k le z h := by
    rcases le.eq_or_lt with rfl|lt
    · exact h
    · exact dvd_trans (mul_dvd_mul_left 2 (dvd_trans
        (dvd_mul_left _ 4) (g.factor lt))) h
  space j _ := by
    intro x y hx hy lt
    have sub : 2*(g.n j:ℤ) ∣ y-x := dvd_sub hy hx
    have := Int.le_of_dvd (show 0 < y-x by omega) sub
    omega
  qpos p := by have := g.unit p.1; unfold modQ; split <;> omega
  chain _ _ := g.chain
  planes p _ := g.on_plane p
  scale p := (rad_ge (g.large_v p.1) _ _).2
  large p := (rad_ge (g.large_v p.1) _ _).1
  cap p := by unfold N; split <;> positivity
  short p := by
    have := g.growth p.1
    change 2*Y (g.v p.1) (g.h p.1) p.2 + 1 < g.L p.1
    have := y_pos (g.v p.1) (g.h p.1) p.2
    cases h : p.2 <;> rw [h] at this <;> omega
  gap j := by
    have := middle (g.large_v j) (g.h j)
    have := (rad_ge (g.large_v j) (g.h j) true).2
    change 2*Y (g.v j) (g.h j) false + 2 ≤ R (g.v j) (g.h j) true/2
    omega
  pad := g.fit

theorem padding : g.sc.Padding where
  first _ := by change 4 ≤ 10*1; decide
  second j := by
    change 2*(2+10*Y (g.v j) (g.h j) false) ≤ 10*D (g.v j) true
    have := middle (g.large_v j) (g.h j); omega
  wide j := by
    change 3+10*Y (g.v j) (g.h j) false+10*Y (g.v j) (g.h j) true ≤ g.L j
    have := g.growth j; have := y_pos (g.v j) (g.h j) false; omega

theorem loss_le (j : ℕ) : g.sc.loss j ≤ 2^(F (g.v j) (g.h j)+2) := by
  change 2*(2*Y (g.v j) (g.h j) false + 2*Y (g.v j) (g.h j) true + 2)+1 ≤ _
  have := y_bound (g.large_v j) (g.h j) false
  have := y_bound (g.large_v j) (g.h j) true
  rw [show F (g.v j) (g.h j)+2 = F (g.v j) (g.h j)+1+1 by omega,pow_succ]
  have := y_pos (g.v j) (g.h j) false
  omega
#print axioms sc
#print axioms padding

end Plan
end Scale
end
end Sandpile.Lattice
