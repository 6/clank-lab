import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/- Common normal discs for S,T₀,T₁,T₂. -/
namespace Marin.Paths
noncomputable section
open Complex

abbrev V := ℂ × ℂ × ℂ
def Regular (p : V) : Prop :=
  p.1^3 ≠ p.2.1^3 ∧ p.1^3 ≠ p.2.2^3 ∧ p.2.1^3 ≠ p.2.2^3
abbrev X := {p : V // Regular p}
def base : X := ⟨(0,1,3), by norm_num [Regular]⟩

structure Root where
  ω : ℂ
  cube : ω^3 = 1
  prim : ω ≠ 1

variable (r : Root)
def phase (j : Fin 3) : ℂ := r.ω ^ j.val

lemma phase_cube (j) : phase r j ^ 3 = 1 := by
  rw [phase, ← pow_mul, Nat.mul_comm, pow_mul, r.cube, one_pow]

lemma phase_ne (j) : phase r j ≠ 0 := by
  intro h
  have := phase_cube r j
  simp [h] at this

def actV : Fin 4 → V → V :=
  Fin.cases (fun p => (p.1,p.2.2,p.2.1))
    (fun j p => ((phase r j)⁻¹ * p.2.1,phase r j * p.1,p.2.2))

lemma act_reg (i) {p} (h : Regular p) : Regular (actV r i p) := by
  induction i using Fin.cases with
  | zero => exact ⟨h.2.1,h.1,h.2.2.symm⟩
  | succ j =>
    simpa [Regular,actV,mul_pow,inv_pow,phase_cube] using
      And.intro h.1.symm (And.intro h.2.2 h.2.1)

def reflect (i : Fin 4) : C(X,X) where
  toFun p := ⟨actV r i p, act_reg r i p.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    induction i using Fin.cases <;> simp only [actV, Fin.cases_zero, Fin.cases_succ] <;> fun_prop

lemma twice (i) (p) : reflect r i (reflect r i p) = p := by
  apply Subtype.ext
  change actV r i (actV r i p.val) = _
  induction i using Fin.cases <;> simp [actV,phase_ne]

def disc : Fin 4 → ℂ → V :=
  Fin.cases (fun z => (0,2-z,2+z))
    (fun j z => ((phase r j)⁻¹ * ((1-z)/2),(1+z)/2,3))

lemma start (i) : disc r i 1 = base.val := by
  induction i using Fin.cases <;> norm_num [disc,base]

lemma negate (i) (z) : actV r i (disc r i z) = disc r i (-z) := by
  induction i using Fin.cases <;> simp [disc,actV,phase_ne,sub_eq_add_neg]

lemma apart {z : ℂ} (hz : ‖z‖ ≤ 1) (hn : z ≠ 0) (a : ℂ)
    (ha : 1 ≤ ‖a‖) : (a-z)^3 ≠ (a+z)^3 := by
  intro h
  have hh : 2 * z * (3*a^2 + z^2) = 0 := by linear_combination -h
  have e : 3*a^2 = -(z^2) := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hn))
  have n := congrArg norm e
  norm_num [norm_mul,norm_pow] at n
  nlinarith [norm_nonneg z]

lemma sep {a b : ℂ} (h : ‖a‖ < ‖b‖) : a^3 ≠ b^3 := by
  intro e
  apply (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 3 ≠ 0)).ne
  simpa only [norm_pow] using congrArg norm e

lemma punctured (i) (z : ℂ) (hz : ‖z‖ ≤ 1) (hn : z ≠ 0) : Regular (disc r i z) := by
  induction i using Fin.cases with
  | zero =>
    refine ⟨sep ?_,sep ?_,apart hz hn 2 (by norm_num)⟩
    · change ‖(0:ℂ)‖ < ‖2-z‖
      have := norm_sub_norm_le (2:ℂ) z
      norm_num at this ⊢
      intro e; rw [e,norm_zero] at this; linarith
    · change ‖(0:ℂ)‖ < ‖2+z‖
      have := norm_sub_norm_le (2:ℂ) (-z)
      norm_num at this ⊢
      intro e; rw [e,norm_zero] at this; linarith
  | succ j =>
    simp only [Regular,disc,Fin.cases_succ,mul_pow,inv_pow,phase_cube,inv_one,one_mul]
    refine ⟨?_,sep ?_,sep ?_⟩
    · rw [div_pow,div_pow]
      exact (div_left_inj' (by norm_num : (2:ℂ)^3 ≠ 0)).not.mpr (apart hz hn 1 (by simp))
    · have := norm_sub_le (1:ℂ) z
      norm_num [norm_div] at this ⊢
      linarith
    · have := norm_add_le (1:ℂ) z
      norm_num [norm_div] at this ⊢
      linarith

set_option maxHeartbeats 800000
def turn (i : Fin 4) (t : ℝ) : X :=
  ⟨disc r i (exp (((t * Real.pi : ℝ) : ℂ) * I)), punctured r i (exp (((t * Real.pi : ℝ) : ℂ) * I))
    (le_of_eq (norm_exp_ofReal_mul_I (t * Real.pi))) (exp_ne_zero (((t * Real.pi : ℝ) : ℂ) * I))⟩

lemma turn_cont (i) : Continuous (turn r i) := by
  apply Continuous.subtype_mk
  induction i using Fin.cases <;>
    simp only [disc,Fin.cases_zero,Fin.cases_succ] <;> fun_prop

lemma turn_zero (i) : turn r i 0 = base := by
  apply Subtype.ext
  simp [turn,start]

lemma turn_add (i) (t : ℝ) : turn r i (t+1) = reflect r i (turn r i t) := by
  apply Subtype.ext
  simp [turn,reflect,add_mul,exp_add,exp_pi_mul_I,negate]

def half (i : Fin 4) : Path base (reflect r i base) where
  toFun t := turn r i t
  continuous_toFun := (turn_cont r i).comp continuous_subtype_val
  source' := turn_zero r i
  target' := by simpa [turn_zero] using turn_add r i 0

def full (i : Fin 4) : Path base base where
  toFun t := turn r i (2*t.val)
  continuous_toFun := (turn_cont r i).comp (by fun_prop)
  source' := by simp [turn_zero]
  target' := by
    change turn r i (2 * (1:ℝ)) = _
    rw [show (2:ℝ) * 1 = 0+1+1 by norm_num,turn_add,turn_add,turn_zero,twice]

theorem full_eq (i) : full r i =
    (half r i).trans (((half r i).map (reflect r i).continuous).cast rfl (twice r i base).symm) := by
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split_ifs
  · rfl
  · change turn r i (2*t.val) = reflect r i (turn r i (2*t.val-1))
    rw [← turn_add,sub_add_cancel]

#print axioms full_eq
end
end Marin.Paths
