import Common.Initial
import Common.Pretest

noncomputable section
namespace SixSeven
open NBody Filter Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {A B C v : ℝ} {x y : Config (Fin n)}

def relP (i j : Fin n) (y : Config (Fin n)) : Space :=
  (massesAt hm i j).μ • (y j-y i)

lemma relP_swap (i j : Fin n) (y : Config (Fin n)) :
    relP hm j i y = -relP hm i j y := by
  simp only [relP,massesAt,PairMass.μ,PairMass.total]
  rw [mul_comm (m j),add_comm (m j),← neg_sub (y j),smul_neg]

lemma relP_center (i j : Fin n) (y : Config (Fin n)) :
    m i • y i + relP hm i j y = m i • (massesAt hm i j).center (y i) (y j) := by
  rw [relP,PairMass.center,smul_add,smul_smul]
  rw [show m i * (massesAt hm i j).l = _ from (massesAt hm i j).l_mul]

omit [Setting] in
lemma allowance_scale (n : ℕ) (B v : ℝ) :
    allowance (Fin n) (B*v^2) = allowance (Fin n) B * v^2 := by unfold allowance; ring

lemma len_newton (hα : α = 1) {v : ℝ} (hv : 0 < v) : len v = 1/v^2 := by
  simp [len,hα,Real.rpow_neg hv.le,one_div]

def pairConstant (B : ℝ) (i j : Fin n) :=
  2*(massesAt hm i j).μ * (42 * allowance (Fin n) B + m i*m j)

lemma pair_momentum (hα : α = 1) (hv : 0 < v) (hb : 0 ≤ B)
    (hg : Guard hm (len v) (B*v^2) x y) {i j : Fin n} (hij : i ≠ j)
    (hr : ‖x j-x i‖ < 42*len v) :
    ‖relP hm i j y‖^2 * ‖x j-x i‖ ≤ pairConstant hm B i j := by
  have h := hg.relative hij hr
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr (hg.free.ne hij.symm))
  rw [hα,Real.rpow_neg_one,allowance_scale] at h
  have hu := (massesAt hm i j).μ_pos
  have he := mul_le_mul_of_nonneg_right h hx.le
  rw [add_mul, mul_assoc (m i * m j),inv_mul_cancel₀ hx.ne',mul_one] at he
  have hd : v^2 * ‖x j-x i‖ ≤ 42 := by
    rw [len, hα, div_one,Real.rpow_neg hv.le,Real.rpow_two,← div_eq_mul_inv] at hr
    exact (lt_div_iff₀' (sq_pos_of_pos hv)).mp hr |>.le
  have ha : 0 ≤ allowance (Fin n) B := by unfold allowance; positivity
  have h' := mul_le_mul_of_nonneg_left hd ha
  rw [relP,norm_smul,Real.norm_eq_abs,abs_of_pos hu,pairConstant]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (massesAt hm i j).μ/2 * ‖y j-y i‖^2 * ‖x j-x i‖ ≤
      42 * allowance (Fin n) B + m i*m j by linarith only [h',he]) (by positivity))
  exact le_of_eq (by ring)

lemma pair_bounds (hα : α = 1) {A B C : ℝ} (hp : Parameters hm A B C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ v : ℝ, 1 ≤ v → ∀ x y, Guard hm (len v) (B*v^2) x y →
      (∀ i, (∀ j, i ≠ j → len v ≤ ‖x j-x i‖) → ‖y i‖ ≤ K*v) ∧
      ∀ i j, i ≠ j → ‖x j-x i‖ < 42 * len v →
        ‖(massesAt hm i j).center (y i) (y j)‖ ≤ K*v ∧
        |binding hm x y i j| ≤ K*v^2 ∧ ‖relP hm i j y‖^2 * ‖x j-x i‖ ≤ K := by
  have he : ∀ᶠ K : ℝ in atTop, ∀ i j, pairConstant hm B i j ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨K,hK,hC,hB,he⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop C).and ((eventually_ge_atTop (allowance (Fin n) B)).and he))).exists
  refine ⟨K,hK,fun v hv x y hg => ?_⟩
  have hv' : 0 < v := by linarith
  have hs := hp.speed_cap hv'
  have hu := mul_le_mul_of_nonneg_right hC hv'.le
  refine ⟨fun i hi => (hs.single hg i hi).trans hu,fun i j hij hr =>
    ⟨(hs.group hg i j hij hr).trans hu,?_,(pair_momentum hm hα hv'
      (by linarith [hp.energy]) hg hij hr).trans (he i j)⟩⟩
  refine (hg.pair_energy hij hr).trans ?_
  rw [allowance_scale]
  exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)

end SixSeven
