import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A polynomial factor is harmless in front of a decaying
geometric sequence. Splitting the geometric factor equally
lets us check products without computing their degree. -/
namespace Traffic.V2.Dyadic
noncomputable section
open Filter Real
open scoped Topology

def Subexp (f : ℕ → ℝ) : Prop :=
  ∀ {q : ℝ}, 0 ≤ q → q < 1 → Tendsto (fun i => f i * q^i) atTop (𝓝 0)

namespace Subexp
variable {f g : ℕ → ℝ}

theorem const (c : ℝ) : Subexp (fun _ => c) := by
  intro q hq hq'
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul c

theorem index : Subexp (fun i => (i:ℝ)) :=
  fun hq hq' => tendsto_self_mul_const_pow_of_lt_one hq hq'

theorem add (hf : Subexp f) (hg : Subexp g) : Subexp (fun i => f i + g i) := by
  intro q hq hq'
  simpa only [add_mul,add_zero] using (hf hq hq').add (hg hq hq')

theorem mul (hf : Subexp f) (hg : Subexp g) : Subexp (fun i => f i * g i) := by
  intro q hq hq'
  have hu : √q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hq')
  have h := (hf (Real.sqrt_nonneg _) hu).mul (hg (Real.sqrt_nonneg _) hu)
  simp only [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only
  rw [mul_mul_mul_comm,← mul_pow,Real.mul_self_sqrt hq]

theorem pow (hf : Subexp f) (j : ℕ) : Subexp (fun i => f i ^ j) := by
  induction j with
  | zero => simp only [pow_zero]; exact const 1
  | succ j ih => simp only [pow_succ]; exact ih.mul hf

theorem scale (hf : Subexp f) (c : ℝ) : Subexp (fun i => c * f i) :=
  mul (const c) hf

theorem divide (hf : Subexp f) (c : ℝ) : Subexp (fun i => f i / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

theorem decay (hf : Subexp f) {q : ℝ} (hq : 1 < q) :
    Tendsto (fun i => f i / q^i) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, inv_pow] using
    hf (inv_nonneg.mpr (zero_le_one.trans hq.le)) (inv_lt_one_of_one_lt₀ hq)

theorem exp_decay (hf : Subexp f) {a : ℝ} (ha : a < 0) :
    Tendsto (fun i => f i * exp (i*a)) atTop (𝓝 0) := by
  simp only [Real.exp_nat_mul]
  exact hf (exp_pos _).le (exp_lt_one_iff.mpr ha)

end Subexp

theorem eventually_le_of_ratio {f g : ℕ → ℝ} (hg : ∀ᶠ i in atTop, 0 < g i)
    (h : Tendsto (fun i => f i/g i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, f i ≤ g i := by
  filter_upwards [hg,h.eventually_lt_const zero_lt_one] with i hi hl
  exact ((div_lt_one hi).mp hl).le

theorem recip_index : Tendsto (fun i : ℕ => 1/(i:ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop

theorem linear_ratio (a b : ℝ) :
    Tendsto (fun i : ℕ => (a*i+b)/(i:ℝ)) atTop (𝓝 a) := by
  have h : Tendsto (fun i : ℕ => a+b*(1/(i:ℝ))) atTop (𝓝 a) := by
    simpa only [mul_zero,add_zero] using (recip_index.const_mul b).const_add a
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  field_simp

end
end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.Subexp.mul
#print axioms Traffic.V2.Dyadic.Subexp.index
#print axioms Traffic.V2.Dyadic.linear_ratio
