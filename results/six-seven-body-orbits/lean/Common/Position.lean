import Common.PairBounds

noncomputable section
namespace SixSeven
open NBody Filter Set
open scoped RealInnerProductSpace Topology
open Classical

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {A B C v : ℝ} {x y : Config (Fin n)}

def shift (x y : Config (Fin n)) (v : ℝ) (i j : Fin n) :=
  if Guard.near x (len v) i j then ⟪x i, relP hm i j y⟫ else 0

lemma row_shift (hv : 0 < v) (hp : Parameters hm A B C)
    (hg : Guard hm (len v) (B*v^2) x y) (i : Fin n) :
    |m i * ⟪x i,y i⟫ + ∑ j, shift hm x y v i j| ≤ m i * ‖x‖ * (C*v) := by
  have hd := hg.positive
  have h (w : Space) (hw : ‖w‖ ≤ C*v) :
      |m i * ⟪x i,w⟫| ≤ m i * ‖x‖ * (C*v) := by
    rw [abs_mul,abs_of_pos (hm i),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_le_pi_norm x i) hw (norm_nonneg _) (norm_nonneg _))) (hm i).le
  by_cases he : ∃ j, Guard.near x (len v) i j
  · obtain ⟨j,hj⟩ := he
    have hj' : ‖x j - x i‖ < 42 * len v := by linarith [hj.2]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => ?_)]
    · rw [shift, ite_eq_left hj,← real_inner_smul_right, ← inner_add_right, relP_center,
        real_inner_smul_right]
      exact h _ ((hp.speed_cap hv).group hg i j hj.1 hj')
    · refine ite_eq_right (fun h' => hk (hg.unique h'.1 hj.1 ?_ hj'.le))
      linarith [h'.2]
  · push Not at he
    simp only [shift,ite_eq_right (he _), Finset.sum_const_zero,add_zero]
    exact h _ ((hp.speed_cap hv).single hg i fun j hij =>
      le_of_not_gt fun h' => he j ⟨hij,h'⟩)

lemma symm_shift (hα : α = 1) (hv : 1 ≤ v) (hb : 0 ≤ B)
    (hg : Guard hm (len v) (B*v^2) x y) (i j : Fin n) :
    |shift hm x y v i j + shift hm x y v j i| ≤ |pairConstant hm B i j| + 1 := by
  unfold shift
  rw [← Guard.near_swap x (len v) i j]
  split
  next h =>
    rw [relP_swap hm i j,inner_neg_right,← sub_eq_add_neg,← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev]
    have hv' : 0 < v := by linarith
    have h₁ := pair_momentum hm hα hv' hb hg h.1 (by linarith [h.2,hg.positive])
    have h₂ : ‖x j-x i‖ ≤ 1 := h.2.le.trans (by
      rw [len_newton hα hv',div_le_iff₀ (by positivity)]; nlinarith)
    have h₃ := mul_le_mul h₁ h₂ (norm_nonneg _) (by
      exact le_trans (by positivity) h₁)
    nlinarith only [h₃,le_abs_self (pairConstant hm B i j),
      sq_nonneg (‖x j-x i‖ * ‖relP hm i j y‖ - 1/2),abs_nonneg (pairConstant hm B i j)]
  next => simpa using (show 0 ≤ |pairConstant hm B i j| + 1 by positivity)


def pairSum (B : ℝ) := ∑ i, ∑ j, (|pairConstant hm B i j| + 1)

lemma mixed_bound (hα : α = 1) (hv : 1 ≤ v) (hp : Parameters hm A B C)
    (hg : Guard hm (len v) (B*v^2) x y) :
    |2*mixed m x y| ≤ 2*(∑ i, m i)*‖x‖*(C*v) + pairSum hm B := by
  let f := shift hm x y v
  let R := ∑ i, (m i * ⟪x i,y i⟫ + ∑ j, f i j)
  let S := ∑ i, ∑ j, (f i j + f j i)
  have hr : |R| ≤ (∑ i, m i)*‖x‖*(C*v) := by
    simp only [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      row_shift hm (by linarith) hp hg i)
  have hs : |S| ≤ pairSum hm B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
        symm_shift hm hα hv (by linarith [hp.energy]) hg i j))
  have he : 2*mixed m x y = 2*R - S := by
    simp only [mixed,R,S,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => f j i)]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hr,hs]

lemma inertia_lower (hm : ∀ i, 0 < m i) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Config (Fin n), a * ‖x‖^2 ≤ inertia m x := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, a ≤ m i := eventually_all.mpr fun i =>
    (eventually_le_nhds (hm i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,he,ha⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change 0 < a at ha
  refine ⟨a,ha,fun x => ?_⟩
  have hi : 0 ≤ inertia m x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)
  rw [← le_div_iff₀' ha,← Real.le_sqrt (norm_nonneg _) (by positivity),
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),le_div_iff₀' ha]
  exact (mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun j => m j * ‖x j‖^2)
      (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ _))

theorem position_bound (hα : α = 1) (hp : Parameters hm A B C)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ v : ℝ, 1 ≤ v → ∀ x y, Guard hm (len v) (B*v^2) x y →
      ConservedBounds m H x y → ‖x‖ ≤ L*v := by
  obtain ⟨a,ha,hi⟩ := inertia_lower hm
  let R := H * (1 + pairSum hm B)
  have hR : 0 ≤ R := by
    have : 0 ≤ pairSum hm B := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity
    unfold R; positivity
  let L := max 1 ((R+2*H*(∑ i,m i)*C)/a)
  have hl : 1 ≤ L := le_max_left _ _
  have hl' : R+2*H*(∑ i,m i)*C ≤ a*L := (div_le_iff₀' ha).mp (le_max_right _ _)
  refine ⟨L,hl,fun v hv x y hg hb => ?_⟩
  by_contra! hx
  have hx' : 1 ≤ ‖x‖ := (one_le_mul_of_one_le_of_one_le hl hv).trans hx.le
  have hx₀ : 0 < ‖x‖ := by linarith
  have h := (hi x).trans (hb.position.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mixed_bound hm hα hv hp hg) _) hH))
  have h₁ := le_mul_of_one_le_right hR (one_le_mul_of_one_le_of_one_le hx' hv)
  have h₂ := mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ ‖x‖*v)
  have h₃ := mul_lt_mul_of_pos_left hx (mul_pos ha hx₀)
  unfold R at h₁ h₂
  linarith only [h,h₁,h₂,h₃]

end SixSeven
