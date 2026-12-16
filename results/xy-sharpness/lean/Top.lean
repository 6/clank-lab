import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/- Conditional scalar reduction for the XY route.
   The argument applies on any one positive interval [a,b] below magnetic order. -/
namespace Rotor
open Set
structure Data where
  a : ℝ
  b : ℝ
  fee : ℝ
  geom : ℝ
  F : ℕ → ℝ → ℝ
  Q : ℕ → ℝ → ℝ
  arms : ℕ → ℝ → ℝ
  meet : ℕ → ℝ → ℝ
  lost : ℕ → ℝ → ℝ
  separate : ℕ → ℝ → ℝ
  shell : ℕ → ℝ
  tail : ℕ → ℝ

structure Inputs (D : Data) : Prop where
  pos : 0 < D.a
  gap : D.a < D.b
  cost : 0 < D.fee
  geometry : 0 < D.geom
  finite : ∀ n, Differentiable ℝ (D.F n)
  ginibre : ∀ n, MonotoneOn (D.F n) (Icc D.a D.b)
  cauchy : ∀ n t, t ∈ Ioo D.a D.b → D.F n t ^ 2 ≤ D.Q n t
  firstStep : ∀ n t, t ∈ Ioo D.a D.b → D.Q n t - D.F n t ≤ D.arms n t
  intersections : ∀ n t, t ∈ Ioo D.a D.b → D.meet n t ≤ 9/10 * D.Q n t
  truncation : ∀ n t, t ∈ Ioo D.a D.b → D.lost n t ≤ 1/20 * D.Q n t
  deletion : ∀ n t, t ∈ Ioo D.a D.b →
    D.fee * (D.arms n t - D.meet n t - D.lost n t) ≤ D.separate n t
  rotation : ∀ n t, t ∈ Ioo D.a D.b → D.separate n t ≤ t * deriv (D.F n) t
  averaging : ∀ R : ℕ, 0 < R → ∀ C : ℝ, (∀ n, D.F n D.a ≤ C) →
    ∑ r ∈ Finset.range R, D.shell r ≤ D.geom * C
  initial : D.tail 0 ≤ 1
  crossing : ∀ r, D.shell r ≤ 1/2 → ∀ k, D.tail (k + (r+1)) ≤ D.tail k / 2

def Claim (D : Data) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, D.tail (k * L) ≤ (1/2 : ℝ)^k

theorem uniform {D : Data} (h : Inputs D) (n : ℕ) :
    D.F n D.a ≤ max 40 (40 * D.b / (D.fee * (D.b - D.a))) := by
  by_contra! bad
  obtain ⟨large, huge⟩ := max_lt_iff.mp bad
  have hb := h.pos.trans h.gap
  have hf := h.cost
  have lower (t : ℝ) (ht : t ∈ Icc D.a D.b) : 40 < D.F n t :=
    large.trans_le (h.ginibre n (left_mem_Icc.mpr h.gap.le) ht ht.1)
  have hd (t : ℝ) (ht : t ∈ Icc D.a D.b) :
      HasDerivAt (D.F n)⁻¹ (-deriv (D.F n) t / D.F n t ^ 2) t :=
    (h.finite n t).hasDerivAt.inv (by linarith [lower t ht])
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (D.F n)⁻¹ h.gap
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have ht' := Ioo_subset_Icc_self ht
  have lt := lower t ht'
  have sq : D.F n t ^ 2 / 40 ≤ D.arms n t - D.meet n t - D.lost n t := by
    nlinarith [h.cauchy n t ht, h.firstStep n t ht, h.intersections n t ht,
      h.truncation n t ht]
  have bound := (mul_le_mul_of_nonneg_left sq hf.le).trans
    ((h.deletion n t ht).trans (h.rotation n t ht))
  have tp := h.pos.trans ht.1
  have fp : 0 < D.F n t := by linarith
  have dp : 0 < deriv (D.F n) t := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) bound) tp.le
  have db := bound.trans (mul_le_mul_of_nonneg_right ht.2.le dp.le)
  rw [(hd t ht').deriv, Pi.inv_apply, Pi.inv_apply] at he
  have hb' := lower D.b (right_mem_Icc.mpr h.gap.le)
  have ia : 0 < D.F n D.a := by linarith
  have ib : 0 < D.F n D.b := by linarith
  have diff := sub_pos.mpr h.gap
  have slope : (D.F n D.b)⁻¹ - (D.F n D.a)⁻¹ ≤
      -(D.fee / (40 * D.b)) * (D.b - D.a) := by
    apply (div_le_iff₀ diff).mp
    rw [← he, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hh := (div_lt_iff₀ (by positivity : 0 < D.fee * (D.b - D.a))).mp huge
  have small : (D.F n D.a)⁻¹ < D.fee / (40 * D.b) * (D.b - D.a) := by
    rw [div_mul_eq_mul_div, inv_eq_one_div, div_lt_div_iff₀ ia (by positivity)]
    linarith
  linarith [inv_pos.mpr ib]

theorem main_of_inputs {D : Data} (h : Inputs D) : Claim D := by
  let C := max 40 (40 * D.b / (D.fee * (D.b - D.a)))
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * D.geom * C)
  have hc : 0 < C := lt_max_of_lt_left (by norm_num)
  have g := h.geometry
  have hr : 0 < R := by exact_mod_cast (show (0 : ℝ) < R from lt_trans (by positivity) hR)
  have avg := h.averaging R hr C (uniform h)
  have ex : ∃ r ∈ Finset.range R, D.shell r ≤ 1/2 := by
    by_contra! hn
    have s := Finset.sum_le_sum (s := Finset.range R) (fun i hi => (hn i hi).le)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
    change _ ≤ D.geom * C at avg
    linarith
  obtain ⟨r, _, hs⟩ := ex
  refine ⟨r+1, by omega, fun k => ?_⟩
  induction k with
  | zero => simpa using h.initial
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    linarith [h.crossing r hs (k * (r+1))]

#print axioms main_of_inputs
end Rotor
