import AlmostSure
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


/-- Exponents for the two passes on a grid at one level. The dummy
level uses v=4, h=1 and has no marks. -/
def D (v : ℕ) (t : Bool) := if t then 2^(10*v) else 1
def N (v h : ℕ) (t : Bool) := if t then 2^(2*h*v) else 2^(2*v)
def R (v h : ℕ) (t : Bool) := if t then 2^((2*h+14)*v) else 2^(6*v)
def Y (v h : ℕ) (t : Bool) := T (N v h t) (R v h t)
def J (v h : ℕ) (t : Bool) := if t then (4*h+14)*v else 8*v
def F (v h : ℕ) := (4*h+16)*v

theorem two {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h
theorem low (a : ℕ) : a+1 ≤ 2^a := Nat.lt_two_pow_self

variable {v h : ℕ}

theorem y_eq (v h : ℕ) (t : Bool) : Y v h t = 3 * 2^(J v h t) := by
  cases t <;> simp only [Y,T,N,R,J,Bool.false_eq_true,↓reduceIte,mul_assoc,← pow_add] <;>
    congr 2 <;> ring

theorem j_le (v h : ℕ) (t : Bool) : J v h t + 2*v ≤ F v h := by
  cases t <;> simp [J,F] <;> nlinarith

theorem y_bound (hv : 4 ≤ v) (h : ℕ) (t : Bool) : 100 * Y v h t ≤ 2^(F v h+1) := by
  rw [y_eq,← mul_assoc]
  have a := j_le v h t
  have m := two (show 9+J v h t ≤ F v h+1 by omega)
  rw [pow_add] at m; omega

theorem y_pos (v h : ℕ) (t : Bool) : 0 < Y v h t := by rw [y_eq]; positivity

theorem rad_ge (hv : 4 ≤ v) (h : ℕ) (t : Bool) :
    20 ≤ R v h t ∧ 10*D v t ≤ R v h t := by
  cases t
  · simp only [R,D,Bool.false_eq_true,↓reduceIte]; have := two (show 5 ≤ 6*v by omega); omega
  · simp only [R,D,↓reduceIte]
    have := two (show 5+10*v ≤ (2*h+14)*v by nlinarith)
    rw [pow_add] at this
    have : 0 < (2:ℕ)^(10*v) := by positivity
    omega

theorem middle (hv : 4 ≤ v) (h : ℕ) :
    30*Y v h false + 4 ≤ D v true := by
  have := two (show 8+8*v ≤ 10*v by omega)
  rw [pow_add] at this
  rw [y_eq]; simp only [J,D,Bool.false_eq_true,↓reduceIte]
  have : 0 < (2:ℕ)^(8*v) := by positivity
  omega

theorem radius_pad (hv : 5 ≤ v) (hd : 0 < d) {n : ℕ} (hn : 0 < n)
    (sz : d*n ≤ 2^v) (t : Bool) :
    5*(3*budget d (D v t) (N v d t) n + 2)*8*n ≤ R v d t * n := by
  have dm : 0 < D v t := by unfold D; split <;> positivity
  have nm : 0 < N v d t := by unfold N; split <;> positivity
  have b : 0 < d*n * D v t * N v d t := by positivity
  have c : 5*(3*budget d (D v t) (N v d t) n + 2)*8 ≤
      2^15 * (d*n * D v t * N v d t) := by
    unfold budget
    have := Nat.mul_le_mul_left (d*n*N v d t) dm
    nlinarith
  apply Nat.mul_le_mul_right
  apply c.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sz))).trans
  cases t <;> simp only [D,N,R,Bool.false_eq_true,↓reduceIte,mul_one,← pow_add] <;>
    apply two <;> nlinarith
#print axioms radius_pad

end Scale
end
end Sandpile.Lattice
