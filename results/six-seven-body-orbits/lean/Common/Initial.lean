import Common.Virial
import NBody.Reduction

noncomputable section
namespace SixSeven
open NBody Set

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {M T : ℝ}

lemma initial_box (hα : α = 1) (hm : ∀ i, 0 < m i) (hM : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ Initial n M, Box m B z ∧ inertia m z.1 ≤ B := by
  let F := fun z : FullPhase (Fin n) => ‖z‖ + kinetic m z.2 + inertia m z.1 +
    (∑ i, m i * (2 * (‖z.1 i‖ * ‖z.2 i‖))) + ‖moment m z.1‖ + ‖moment m z.2‖
  have hc : Continuous F := by unfold F kinetic inertia moment; fun_prop
  obtain ⟨B,hB⟩ := (compact_initial n M).exists_bound_of_continuousOn hc.continuousOn
  let V := ∑ i, ∑ j, m i*m j*M
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (mul_pos (mul_pos (hm i) (hm j)) hM).le
  refine ⟨|B|+V+1,by linarith [abs_nonneg B],fun z hz => ?_⟩
  have hv : |potential m z.1| ≤ V/2 := by
    rw [potential, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_))) (by norm_num)
    rw [abs_mul,abs_of_pos (mul_pos (hm i) (hm j))]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (hm i) (hm j)).le
    by_cases hij : i = j
    · simp [hij,newton_zero,hM.le]
    have h := hz.2 i j hij
    rw [newton,hα,Real.rpow_neg_one,abs_neg,abs_of_nonneg (by positivity),inv_le_comm₀
      ((one_div_pos.mpr hM).trans_le h) hM]
    simpa [one_div] using h
  have hi : 0 ≤ inertia m z.1 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hm i).le (sq_nonneg _)
  have hs : 0 ≤ ∑ i, m i * (2 * (‖z.1 i‖ * ‖z.2 i‖)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (by positivity)
  have hb := (le_abs_self (F z)).trans ((Real.norm_eq_abs _).symm.le.trans
    ((hB z hz).trans (le_abs_self B)))
  unfold F at hb
  have hk := kinetic_nonneg hm z.2
  have h₁ := norm_nonneg (moment m z.1)
  have h₂ := norm_nonneg (moment m z.2)
  have h₃ := norm_nonneg z
  refine ⟨⟨by linarith,?_,fun a b ha hb' => ?_,by linarith,by linarith⟩,by linarith⟩
  · unfold totalEnergy
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hk]
    linarith
  · linarith [spin_bound hm z a b ha hb']

structure ConservedBounds (m : Fin n → ℝ) (B : ℝ) (x y : Config (Fin n)) : Prop where
  energy : |totalEnergy m x y| ≤ B
  spin : ∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin m x y a b| ≤ B
  center : ‖moment m x‖ ≤ B
  momentum : ‖moment m y‖ ≤ B
  position : inertia m x ≤ B * (1 + |2*mixed m x y|)

theorem uniform_bounds (hα : α = 1) (hm : ∀ i, 0 < m i) (hM : 0 < M) (hT : 0 ≤ T) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (t : ℝ) (q u : ℝ → Config (Fin n)), t ∈ Icc 0 T →
      (q 0,u 0) ∈ Initial n M → Regular m q u (Icc 0 t) →
        ConservedBounds m B (q t) (u t) := by
  obtain ⟨K,hK,hb⟩ := initial_box hα hm hM
  have hK₀ : 0 ≤ K := by linarith
  let B := K + T*K + T + K*T^2
  have hk : K ≤ B := by unfold B; nlinarith [mul_nonneg hT hK₀,mul_nonneg hK₀ (sq_nonneg T)]
  refine ⟨B,hK.trans hk,fun t q u ht hz hr => ?_⟩
  obtain ⟨hbox,hi⟩ := hb _ hz
  have hp := right_mem_Icc.mpr ht.1
  refine ⟨?_,fun a b ha hb' => ?_,?_,?_,?_⟩
  · rw [hr.conserve_energy hp]
    exact hbox.energy.trans hk
  · rw [hr.conserve_spin hp]
    exact (hbox.angular a b ha hb').trans hk
  · rw [hr.center_position hp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul ht.2 hbox.momentum (norm_nonneg _) hT) hbox.center).trans
      (by unfold B; linarith [mul_nonneg hK₀ (sq_nonneg T)])
  · rw [hr.conserve_momentum hp]
    exact hbox.momentum.trans hk
  · refine (virial hα hm ht.1 hr (abs_le.mp hbox.energy).1).trans ?_
    have hs : t ≤ B := ht.2.trans (by unfold B; nlinarith [mul_nonneg hK₀ (sq_nonneg T)])
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (2*mixed m (q t) (u t))) ht.1
    have h₂ := mul_le_mul_of_nonneg_right hs (abs_nonneg (2*mixed m (q t) (u t)))
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hK₀
    have h₄ : K+K*T^2 ≤ B := by unfold B; linarith [mul_nonneg hT hK₀]
    linarith only [hi,h₁,h₂,h₃,h₄]

end SixSeven
