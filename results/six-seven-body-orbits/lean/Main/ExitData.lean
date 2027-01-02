import Main.ExitScales

noncomputable section
namespace SixSeven.Last
open NBody Set
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {w : Triple n} {v c C K : ℝ}

def radial (w : Triple n) (q u : Config (Fin n)) :=
  ⟪w.x q,w.px hm u⟫ + ⟪w.y hm q,w.p hm u⟫

/-- The two elementary interfaces with the other author's Jacobi module. -/
structure Kinematics : Prop where
  hard : ∀ w : Triple n, ∀ {q u : Config (Fin n)}, Function.Injective q →
    ∀ {v : ℝ}, 0 < v → w.e hm q u ≤ -(0.3*v^2) →
      ‖w.x q‖ ≤ m w.i*m w.j/(0.3*v^2) ∧ ‖w.x q‖*‖w.px hm u‖ ≤ amp hm w/v
  deriv : ∀ w : Triple n, ∀ {q u : ℝ → Config (Fin n)} {I : Set ℝ} {t : ℝ},
    Regular m q u I → t ∈ I →
      HasDerivAt (fun x => w.S hm (q x)) (radial hm w (q t) (u t)/w.S hm (q t)) t

/-- Consequences of the non-strict continuation bounds at a single time. -/
structure Good (w : Triple n) (v c : ℝ) (q u : Config (Fin n)) : Prop where
  lower : s n v ≤ w.S hm q
  upper : w.S hm q ≤ 2*s n v
  close : w.Closest q
  apart : w.Apart q (c*s n v)
  long : c*s n v ≤ ‖w.y hm q‖
  small : ‖w.x q‖*‖w.px hm u‖ ≤ amp hm w/v
  error : |w.Hstar hm q u - w.e hm q u - ‖w.p hm u‖^2 / (2*(w.my hm).μ)| ≤
    (∑ i, m i)^2 / (c*s n v)

lemma good (hα : α = 1) (hk : Kinematics hm) (hc : 0 < c) (h : Scale hm w v c C)
    {q u : Config (Fin n)} (hf : Function.Injective q) (hs : s n v ≤ w.S hm q)
    (hs' : w.S hm q ≤ 2*s n v) (hq : w.Qge hm q (qScale n v))
    (he : w.e hm q u ≤ -(0.3*v^2)) : Good hm w v c q u := by
  have hp := s_pos n h.layer.positive
  obtain ⟨hx,ha⟩ := hk.hard w hf h.layer.positive he
  have hx' := hx.trans_lt h.short
  have hl : c*s n v ≤ w.S hm q / w.lower hm := by
    rw [le_div_iff₀ (w.lower_pos hm),mul_right_comm]
    exact (mul_le_of_le_one_left hp.le (h.layer.lower w)).trans hs
  have hy : 2*(c*s n v) ≤ ‖w.y hm q‖ := by
    by_contra! hn
    let D := max ‖w.x q‖ (‖w.y hm q‖/2)
    have hd : D < c*s n v := max_lt hx' (by linarith)
    have hb := w.S_le hm (q := q) (le_max_left ‖w.x q‖ (‖w.y hm q‖/2))
      (by linarith [le_max_right ‖w.x q‖ (‖w.y hm q‖/2)])
    exact hd.not_ge (hl.trans ((div_le_iff₀' (w.lower_pos hm)).mpr hb))
  have hh : w.Closest q := by
    have hi : ‖q w.i - w.g hm q‖ ≤ ‖w.x q‖ := by
      simpa [Triple.g,Triple.x,PairMass.center] using (w.mx hm).left_norm (q w.j - q w.i)
    have hj : ‖q w.j - w.g hm q‖ ≤ ‖w.x q‖ := by
      unfold Triple.g
      rw [PairMass.right_center]
      simpa [Triple.x] using (w.mx hm).right_norm (q w.j - q w.i)
    unfold Triple.y at hy
    constructor
    · linarith only [hy,hx',hi,norm_sub_le_norm_sub_add_norm_sub (q w.k) (q w.i) (w.g hm q)]
    · linarith only [hy,hx',hj,norm_sub_le_norm_sub_add_norm_sub (q w.k) (q w.j) (w.g hm q)]
  have ho : c*s n v + w.upper hm * w.S hm q ≤ qScale n v :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs' (by unfold Triple.upper; positivity))).trans
      (h.layer.outer w)
  exact ⟨hs,hs',hh,w.slab_apart hm hq hh h.layer.gap ho hl,by linarith [norm_nonneg (w.y hm q)],
    ha,w.slab_energy hm hα (mul_pos hc hp) hq hh h.layer.gap ho hl u⟩

lemma drift_small (hα : α = 1) (hc : 0 < c) (hK : 0 < K) (hk : Width hm w c K)
    (h : Scale hm w v c C) {q u : ℝ → Config (Fin n)} {a b W : ℝ} (hab : a ≤ b)
    (hr : Regular m q u (Icc a b)) (hg : ∀ t ∈ Icc a b, Good hm w v c (q t) (u t))
    (hW : speedCut v ≤ W) (ht : b-a ≤ s n v/(K*W)) :
    |‖w.p hm (u b)‖ - ‖w.p hm (u a)‖| ≤ 1/(2*s n v*W) := by
  have hw := (cut_pos h.layer.positive).trans_le hW
  have hs := s_pos n h.layer.positive
  have hD : 0 ≤ rate hm w c := by
    have := (w.my hm).μ_pos
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hm i).le)
    unfold rate
    positivity
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (p_deriv hm w hr ht).hasDerivWithinAt)
    (fun t ht => drift hm w hα (mul_pos hc hs) (hg t ht).apart)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at H
  apply (abs_norm_sub_norm_le _ _).trans (H.trans ?_)
  rw [show 2*(w.my hm).μ*(∑ i,m i)/(c*s n v)^2 = rate hm w c / (s n v)^2 by
    unfold rate; ring]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ rate hm w c / (s n v)^2)).trans
  field_simp
  linarith only [hk.force]

end SixSeven.Last
