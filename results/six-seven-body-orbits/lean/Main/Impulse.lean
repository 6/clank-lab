import Main.TailWindow

/-! Bound the momentum drift independently of the hard binary separation.
The internal force cancels before taking a norm. -/
noncomputable section
namespace SixSeven.Last
open NBody Set

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  (w : Triple n)

lemma field_bound {ι : Type*} [Fintype ι] {M : ι → ℝ} (hM : ∀ i, 0 < M i)
    (hα : α = 1) {R : ℝ} (hR : 0 < R) (Q : Config ι) (x : Space)
    (h : ∀ i, Q i = x ∨ R ≤ ‖Q i-x‖) :
    ‖field M Q x‖ ≤ (∑ i, M i) / R^2 := by
  unfold field
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases h i with hi|hi
  · rw [hi,sub_self,grav_zero,smul_zero,norm_zero]
    exact div_nonneg (hM i).le (sq_nonneg _)
  have he := source_bound (hM i).le hR hi
  rw [hα,one_add_one_eq_two,Real.rpow_neg hR.le,Real.rpow_two,one_mul,← div_eq_mul_inv] at he
  exact he

lemma center_ball (p : PairMass) {x y : Space} {L : ℝ} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖p.center x y‖ ≤ L := by
  rw [← mul_le_mul_iff_right₀ p.total_pos,← Real.norm_of_nonneg p.total_pos.le,
    ← norm_smul,p.momentum]
  rw [Real.norm_of_nonneg p.total_pos.le,PairMass.total,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg p.ha.le,Real.norm_of_nonneg p.hb.le]
  exact add_le_add (mul_le_mul_of_nonneg_left hx p.ha.le) (mul_le_mul_of_nonneg_left hy p.hb.le)

lemma drift (hα : α = 1) {q : Config (Fin n)} {R : ℝ} (hR : 0 < R)
    (ha : w.Apart q R) :
    ‖w.p hm (force m q)‖ ≤ 2*(w.my hm).μ*(∑ i, m i)/R^2 := by
  have hk : ‖force m q w.k‖ ≤ (∑ i, m i)/R^2 := by
    apply field_bound hm hα hR
    intro i
    by_cases hi : w.k = i
    · exact Or.inl (congrArg q hi.symm)
    exact Or.inr (ha _ _ hi (by unfold Triple.Pair; simp [w.hik.symm,w.hjk.symm]))
  let Q : Config (Others w.i w.j) := fun i => q i
  let M : Others w.i w.j → ℝ := fun i => m i
  have hM : (∑ i, M i) ≤ ∑ i, m i := by
    rw [others_sum w.hij m]
    exact (le_add_of_nonneg_left (hm w.j).le).trans (le_add_of_nonneg_left (hm w.i).le)
  have he (l) (hl : l = w.i ∨ l = w.j) : ‖field M Q (q l)‖ ≤ (∑ i, m i)/R^2 := by
    refine (field_bound (M := M) (fun i => hm i.val) hα hR Q (q l) ?_).trans
      (div_le_div_of_nonneg_right hM (sq_nonneg _))
    intro i
    right
    obtain ⟨hi,hj⟩ := i.property
    exact ha l i (by rcases hl with rfl|rfl <;> first | exact hi | exact hj) (by simp [Triple.Pair,hi.symm,hj.symm])
  have hg : ‖w.g hm (force m q)‖ ≤ (∑ i, m i)/R^2 := by
    unfold Triple.g
    rw [force_first w.hij,force_second w.hij]
    exact ((congrArg norm ((w.mx hm).center_acceleration M (q w.i) (q w.j) Q)).le).trans
      (center_ball _ (he _ (Or.inl rfl)) (he _ (Or.inr rfl)))
  rw [Triple.p,Triple.y,norm_smul,Real.norm_of_nonneg (w.my hm).μ_pos.le]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hk hg))
    (w.my hm).μ_pos.le).trans_eq ?_
  ring

lemma p_deriv {q u : ℝ → Config (Fin n)} {I : Set ℝ} (h : Regular m q u I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r => w.p hm (u r)) (w.p hm (force m (q t))) t :=
  ((hasDerivAt_pi.mp (h.velocity t ht) w.k).fun_sub
    ((w.mx hm).center_deriv (hasDerivAt_pi.mp (h.velocity t ht) w.i)
      (hasDerivAt_pi.mp (h.velocity t ht) w.j))).const_smul (w.my hm).μ

end SixSeven.Last
