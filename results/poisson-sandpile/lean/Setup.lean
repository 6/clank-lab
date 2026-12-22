import ScaleProof
import Asymptotic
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


theorem square {i : ℕ} (h : 4 ≤ i) : i*i ≤ 2^i := by
  induction i, h using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; nlinarith

theorem quota {d K : ℕ} (kp : 2 ≤ K) (le : 10*K ≤ d) :
    9 ≤ d/K ∧ d/K < d ∧ d ≤ 4*K*((d/K)/2) := by
  have k : 0 < K := by omega
  have m := Nat.div_mul_le_self d K
  have t := Nat.lt_mul_div_succ d k
  have q : 10 ≤ d/K := (Nat.le_div_iff_mul_le k).mpr le
  have z := Nat.mul_le_mul_left K (show d/K ≤ 2*(d/K/2)+1 by omega)
  exact ⟨by omega,by nlinarith,by nlinarith⟩

theorem enough {K C : ℕ} (kp : 2 ≤ K) (cp : 1 ≤ C)
    (hd : 100000 + 10*K + (200*K+2*C+16)*C ≤ d) :
    ∃ g : Plan d, g.Start (d/K) ((10000*K)*(d/C)) := by
  let a := d/C
  let B := 200*K
  have p : 200*K+2*C+16 ≤ a := (Nat.le_div_iff_mul_le cp).mpr (by omega)
  have al : a ≤ d := Nat.div_le_self _ _
  have ba : B ≤ a := by unfold B; omega
  have ab : 16 ≤ a := by omega
  have da : d ≤ 2^a := by
    have t : d < C*(a+1) := Nat.lt_mul_div_succ d cp
    apply le_trans _ (square (show 4 ≤ a by omega))
    nlinarith
  let g : Plan d := ⟨a,B,by omega,ab,da,by unfold B; omega⟩
  obtain ⟨room,sm,q⟩ := quota kp (show 10*K ≤ d by omega)
  refine ⟨g,room,?_,?_,?_⟩
  · change 40*d ≤ d/K*(200*K)
    have := Nat.mul_le_mul_left K (show 2*(d/K/2) ≤ d/K by omega)
    nlinarith
  · change 4000*d*(a+B) ≤ 2^d
    have m := two (show 15+(d-15) ≤ d by omega)
    rw [pow_add] at m
    have e := square (show 4 ≤ d-15 by omega)
    have l : d ≤ 2*(d-15) := by omega
    have := Nat.mul_self_le_mul_self l
    nlinarith
  · change B*d + (a+1)*(d/K/2) + (1000*d*(a+B)+1) ≤ 10000*K*a*(d/K/2)
    have pay := Nat.mul_le_mul_left a q
    have z := Nat.mul_le_mul_left (a+1) (show d/K/2 ≤ d by omega)
    have := Nat.mul_le_mul_left d ba
    have := Nat.mul_le_mul_left d ab
    nlinarith

structure Setup (ε : ℝ) (d : ℕ) where
  g : Plan d
  s : ℕ
  P : ℕ
  start : g.Start s P
  small : s < d
  middle : 2*(s:ℝ) ≤ ε*d/2
  tail : (P:ℝ)+1 ≤ (ε/8)^2*d

theorem eventually_setup {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, Nonempty (Setup ε d) := by
  obtain ⟨K,k⟩ := exists_nat_gt (max (4/ε) 2)
  have kp : 2 ≤ K := by exact_mod_cast (le_trans (le_max_right _ _) k.le : (2:ℝ) ≤ K)
  have kε : 4 ≤ (K:ℝ)*ε := (div_le_iff₀ he).mp ((le_max_left _ _).trans k.le)
  obtain ⟨C,c⟩ := exists_nat_gt (max (((10000:ℝ)*K+1)/(ε/8)^2) 1)
  have cp : 1 ≤ C := by exact_mod_cast (le_trans (le_max_right _ _) c.le : (1:ℝ) ≤ C)
  have cc : 10000*(K:ℝ)+1 ≤ (C:ℝ)*(ε/8)^2 :=
    (div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans c.le)
  filter_upwards [eventually_ge_atTop (100000 + 10*K + (200*K+2*C+16)*C)] with d hd
  obtain ⟨g,init⟩ := enough kp cp hd
  have room := quota kp (show 10*K ≤ d by omega)
  refine ⟨g,d/K,10000*K*(d/C),init,room.2.1,?_,?_⟩
  · have m : (↑(d/K):ℝ)*K ≤ d := by exact_mod_cast Nat.div_mul_le_self d K
    have := mul_le_mul_of_nonneg_left kε (show (0:ℝ) ≤ ↑(d/K) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left m he.le]
  · have m : (↑(d/C):ℝ)*C ≤ d := by exact_mod_cast Nat.div_mul_le_self d C
    have pos : (1:ℝ) ≤ ↑(d/C) := by
      exact_mod_cast (Nat.le_div_iff_mul_le cp).mpr (show 1*C ≤ d by nlinarith)
    have := mul_le_mul_of_nonneg_left cc (show (0:ℝ) ≤ ↑(d/C) by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left m (sq_nonneg (ε/8))]

#print axioms eventually_setup

end Scale
end
end Sandpile.Lattice
