import Top
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Conditional marked-path estimate. Time is log inverse temperature.
   For one finite graph and two distinct vertices I indexes completed walks.
   Each walk includes the final stop, hence length + 1 marks. -/
namespace Rotor.Five
open Set Real

structure Data (I : Type) where
  a : ℝ
  b : ℝ
  r : ℝ
  g : ℝ
  M : ℝ
  A : ℝ
  B : ℝ
  len : I → ℕ
  logWeight : I → ℝ → ℝ
  drop : I → ℝ → ℕ → ℝ
  defect : I → ℝ → ℕ → ℝ

variable {I : Type} (D : Data I)

structure Inputs : Prop where
  gap : D.a < D.b
  short : exp (D.b - D.a) ≤ 5/3
  green : 1 ≤ D.g ∧ D.g ≤ 29/25
  bubble : 0 ≤ D.M ∧ D.M ≤ 2/3
  distance : ∀ p, D.r ≤ D.len p
  first : HasSum (fun p => exp (D.logWeight p D.a)) D.A
  last : HasSum (fun p => exp (D.logWeight p D.b)) D.B
  offdiag : D.B ≤ 3/5
  response : ∀ p t, t ∈ Icc D.a D.b →
    HasDerivAt (D.logWeight p)
      ((D.len p : ℝ) - ∑ i ∈ Finset.range (D.len p + 1), D.drop p t i) t
  star : ∀ p t, t ∈ Ioo D.a D.b → ∀ i ≤ D.len p,
    D.drop p t i ≤ 2 * (D.g * (D.g - 1) + D.M) * D.defect p t i
  mark : ∀ p t, t ∈ Ioo D.a D.b → ∀ i ≤ D.len p, D.defect p t i ≤ 1/3

def Claim : Prop := D.A ≤ exp (-(2/5) * (D.b - D.a) * D.r)

theorem path (h : Inputs D) (p : I) :
    D.logWeight p D.a ≤ -(2/5) * (D.b - D.a) * D.r + (D.b - D.a) + D.logWeight p D.b := by
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope (D.logWeight p) h.gap
    (fun t ht => (h.response p t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h.response p t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have c : 0 ≤ 2 * (D.g * (D.g - 1) + D.M) := by
    nlinarith [h.green.1, h.bubble.1]
  have step (i : ℕ) (hi : i ∈ Finset.range (D.len p + 1)) : D.drop p t i ≤ 3/5 := by
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    apply (h.star p t ht i hi').trans
    apply (mul_le_mul_of_nonneg_left (h.mark p t ht i hi') c).trans
    nlinarith [h.green.1, h.green.2, h.bubble.2]
  have s := Finset.sum_le_sum step
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at s
  rw [(h.response p t (Ioo_subset_Icc_self ht)).deriv] at e
  have dp := sub_pos.mpr h.gap
  have lower : (2/5) * D.r - 1 ≤ (D.logWeight p D.b - D.logWeight p D.a) / (D.b - D.a) := by
    rw [← e]
    linarith [h.distance p]
  linarith [(le_div_iff₀ dp).mp lower]

theorem main_of_inputs (h : Inputs D) : Claim D := by
  let z := -(2/5) * (D.b - D.a) * D.r
  have comp (p : I) : exp (D.logWeight p D.a) ≤
      exp z * exp (D.b - D.a) * exp (D.logWeight p D.b) := by
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.mpr (path D h p)
  have s := hasSum_le comp h.first (h.last.mul_left (exp z * exp (D.b - D.a)))
  apply s.trans
  rw [mul_assoc]
  apply mul_le_of_le_one_right (exp_pos z).le
  exact (mul_le_mul_of_nonneg_left h.offdiag (exp_pos _).le).trans (by linarith [h.short])

#print axioms main_of_inputs
end Rotor.Five
