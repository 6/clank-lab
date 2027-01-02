import Flight.Solo

/-! # Ordinary speed and angular bounds in the single-pair case -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {K E L H v B W R x p : ℝ} {q u : Config (Fin n)}

omit [Setting] in
lemma ordinary_product (hv : 1 ≤ v) (he : 0 < E) (hw : 0 ≤ W)
    (hx : 0 < x) (hx' : x ≤ E*h n v) (hp : 0 ≤ p)
    (hs : p ≤ W*v ∨ p^2*x ≤ W^2) :
    p ≤ (W*(E+1))*v^eps n*x^(-(1/2:ℝ)) ∧ x*p ≤ W*(E+1) := by
  have hv₀ := zero_lt_one.trans_le hv
  have hh := h_pos n hv₀
  have hε : 0 ≤ eps n := by unfold eps; split <;> norm_num
  have h₁ := Real.one_le_rpow hv hε
  have h₂ : v^2*h n v = v^eps n := by
    rw [h,← Real.rpow_two,← Real.rpow_add hv₀]; ring_nf
  have h₃ : v*h n v ≤ 1 := by
    rw [← lam,lam_eq n hv₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hv (by unfold eps;split <;> norm_num)
  have h₄ : h n v ≤ 1 := (le_mul_of_one_le_left (h_pos n hv₀).le hv).trans h₃
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hx.le,show -(1/2:ℝ)*((2:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ hx,mul_pow,mul_pow]
    have h₅ : E ≤ (E+1)^2 := by nlinarith
    have h₆ : 1 ≤ (E+1)^2 := by nlinarith
    rcases hs with ht | ht
    · calc
        _ ≤ (W*v)^2*(E*h n v) := by gcongr
        _ = W^2*E*(v^eps n) := by rw [← h₂]; ring
        _ ≤ _ := by gcongr; nlinarith
    exact ht.trans ((le_mul_of_one_le_right (by positivity) h₆).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)))
  rcases hs with ht | ht
  · calc
      _ ≤ E*h n v*(W*v) := by gcongr
      _ = W*E*(v*h n v) := by ring
      _ ≤ W*E := mul_le_of_le_one_right (by positivity) h₃
      _ ≤ _ := by gcongr; linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  calc
    _ = p^2*x*x := by ring
    _ ≤ W^2*E := mul_le_mul ht (hx'.trans (mul_le_of_le_one_right he.le h₄)) hx.le (sq_nonneg _)
    _ ≤ _ := by gcongr; nlinarith

def Alone (v : ℝ) (q : Config (Fin n)) : Prop :=
  ∀ i j, Tight 1 v q i j → (i = d.i ∧ j = d.j) ∨ (i = d.j ∧ j = d.i)

lemma solo_speeds (hv : 1 ≤ v) (hk : 1 ≤ K) (hs : Singles v K q u) (hp : Pairs hm v K q u)
    (ha : Alone d v q) :
    d.OuterBound hm u (K*v) ∧ ‖d.p hm u‖ ≤ (2*(d.my hm).μ*K)*v ∧
    (‖d.px hm u‖ ≤ (2*(d.mx hm).μ*K)*v ∨ ‖d.px hm u‖^2*‖d.x q‖ ≤ K^2) := by
  have hu (i) (hi : i ≠ d.i) (hj : i ≠ d.j) : ‖u i‖ ≤ K*v := by
    apply hs
    intro j hij
    by_contra! h
    rcases ha i j ⟨hij,by simpa using h⟩ with h|h
    · exact hi h.1
    exact hj h.1
  have ht : ‖d.g hm u‖ ≤ K*v ∧ (‖d.px hm u‖ ≤ (2*(d.mx hm).μ*K)*v ∨
      ‖d.px hm u‖^2*‖d.x q‖ ≤ K^2) := by
    rcases lt_or_ge ‖d.x q‖ (len v) with hx|hx
    · have h := hp _ _ d.hij (hx.trans_le (by linarith [len_pos (zero_lt_one.trans_le hv)]))
      exact ⟨h.1,Or.inr (h.2.2.trans (by nlinarith))⟩
    have h' (i j) (hij : i ≠ j) : len v ≤ ‖q j-q i‖ := by
      by_contra! h
      rcases ha i j ⟨hij,by simpa using h⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.not_ge hx
      rw [norm_sub_rev] at h
      exact h.not_ge hx
    exact ⟨center_cap _ (hs _ (h' _)) (hs _ (h' _)),Or.inl
      ((relative_cap (d.mx hm) (hs _ (h' _)) (hs _ (h' _))).trans_eq (by ring))⟩
  have hu' := hu d.k d.hik.symm d.hjk.symm
  exact ⟨⟨center_cap _ ht.1 hu',fun i hi => hu i hi.1 hi.2.1⟩,
    (relative_cap (d.my hm) ht.1 hu').trans_eq (by ring),ht.2⟩

end SixSeven.Flight
