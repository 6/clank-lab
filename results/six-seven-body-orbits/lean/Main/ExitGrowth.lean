import Main.ExitData

noncomputable section
namespace SixSeven.Last
open NBody Set
open scoped RealInnerProductSpace
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {w : Triple n} {v c C K W : ℝ}

omit [Setting] in
lemma drift_cost (hv : 1 ≤ v) (hW : speedCut v ≤ W) {a b μ : ℝ} (hμ : 0 < μ)
    (hb : b ≤ W) (ha : 0 ≤ a) (hb' : 0 ≤ b) (h : |b-a| ≤ 1/(2*s n v*W)) :
    |b-a| ≤ W/2 ∧ b^2/(2*μ)-a^2/(2*μ) ≤ 3/(4*μ*s n v) := by
  have hp : 0 < v := by linarith
  have hw := (cut_pos hp).trans_le hW
  have hs := s_pos n hp
  have h₁ : |b-a| ≤ W/2 := by
    have ht := (inverse_s n hv).trans (pow_le_pow_left₀ (cut_pos hp).le hW 2)
    refine h.trans ?_
    rw [inv_le_iff_one_le_mul₀ hs] at ht
    field_simp
    linarith only [ht]
  have hh : a+b ≤ 3*W := by linarith only [(abs_le.mp h₁).1,hb,hw]
  refine ⟨h₁,?_⟩
  rw [← sub_div, sq_sub_sq,mul_comm (b+a)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (abs_le.mp h).2 (show b+a ≤ 3*W by linarith) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  field_simp
  norm_num

lemma radial_bound (hk : Width hm w c K) (h : Scale hm w v c C)
    {q u : Config (Fin n)} (hg : Good hm w v c q u)
    (hW : speedCut v ≤ W) (hp : ‖w.p hm u‖ ≤ 2*W) :
    |radial hm w q u / w.S hm q| ≤ K*W/2 := by
  have hw := (cut_pos h.layer.positive).trans_le hW
  have hs := s_pos n h.layer.positive
  have hu : 0 ≤ w.upper hm := by unfold Triple.upper; positivity
  have h₁ := (abs_real_inner_le_norm _ _).trans
    (hg.small.trans (h.small.trans (mul_le_mul_of_nonneg_left hW hs.le)))
  have h₂ := (abs_real_inner_le_norm _ _).trans (mul_le_mul
    (((le_add_of_nonneg_left (norm_nonneg _)).trans (w.xy_le hm q)).trans
      (mul_le_mul_of_nonneg_left hg.upper hu)) hp (norm_nonneg _) (by positivity))
  have hK : 0 ≤ K := by linarith [hk.radial]
  rw [abs_div,abs_of_pos (hs.trans_le hg.lower),div_le_iff₀ (hs.trans_le hg.lower)]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg.lower (by positivity : 0 ≤ K*W/2))
  linarith only [mul_le_mul_of_nonneg_right hk.radial (mul_pos hs hw).le]

lemma radial_fast (h : Scale hm w v c C)
    {q u : Config (Fin n)} (hg : Good hm w v c q u)
    (hspin : ∀ i j, |w.spin hm q u i j| ≤ C*lam n v)
    (hp : speedCut v/2 ≤ ‖w.p hm u‖) : radial hm w q u ≠ 0 := by
  have hs := s_pos n h.layer.positive
  refine Triple.radial_ne hm hspin ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul hg.long hp (half_pos (cut_pos h.layer.positive)).le
    (norm_nonneg _))
  linarith only [hg.small,h.angular]

lemma energy_strict (h : Scale hm w v c C)
    {x y q u : Config (Fin n)} (hg : Good hm w v c q u) (hg' : Good hm w v c x y)
    (he : w.e hm x y < -0.6*v^2)
    (hH : |w.Hstar hm q u / v^2 - w.Hstar hm x y / v^2| ≤ 1/10)
    (hp : ‖w.p hm y‖^2/(2*(w.my hm).μ)-‖w.p hm u‖^2/(2*(w.my hm).μ) ≤
      3/(4*(w.my hm).μ*s n v)) : w.e hm q u < -(0.3*v^2) := by
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg v),
    div_le_iff₀ (sq_pos_of_pos h.layer.positive)] at hH
  linarith only [(abs_le.mp hH).2,(abs_le.mp hg.error).1,(abs_le.mp hg'.error).2,
    hp,he,h.remainder,sq_nonneg v]

end SixSeven.Last
