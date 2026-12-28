import Response
import CurlSums
import CutSum

/-! Pointwise costs after transfer of the three differences. -/
namespace Traffic.V2.TripleCost
noncomputable section
open Traffic.CurlSums

def f (u v w : ℕ → ℝ) (a b c : ℕ) : ℝ :=
  u a * ((prev v b - v b) * w c + v b * (w c - prev w c))

def g (u v w : ℕ → ℝ) (a b c : ℕ) : ℝ :=
  ((prev v b - v b) * u a + v b * (u a - prev u a)) * w c

theorem terms_eq (u v w : ℕ → ℝ) (a b c : ℕ) (P Q : ℝ) :
    terms u v w a b c P Q = f u v w a b c * P + g u v w a b c * Q := by
  unfold terms f g
  ring

/-- One-sided changes on tables where the middle response is available. -/
structure Signed (u v w : ℕ → ℝ) (a b c : ℕ) (μ₁ μ₂ μ₃ R₁ R₂ R₃ τ F M A : ℝ) : Prop where
  μ₁_nn : 0 ≤ μ₁
  μ₂_nn : 0 ≤ μ₂
  μ₃_nn : 0 ≤ μ₃
  r₁ : 0 ≤ R₁ ∧ R₁ ≤ 1
  r₂ : 0 ≤ R₂ ∧ R₂ ≤ 1
  r₃ : 0 ≤ R₃ ∧ R₃ ≤ 1
  step : 0 ≤ τ
  F_nn : 0 ≤ F
  M_nn : 0 ≤ M
  A_nn : 0 ≤ A
  left : u a = μ₁ * R₁
  middle : 0 ≤ v b ∧ v b ≤ F * μ₂ * R₂
  right : w c = μ₃ * R₃
  du : u a - prev u a ≤ A * τ * μ₁
  dv : prev v b - v b ≤ M * τ * μ₂ * R₂
  dw : w c - prev w c ≤ A * τ * μ₃

/-- Two-sided changes, also usable on higher tables without any response factors. -/
structure Absolute (u v w : ℕ → ℝ) (a b c : ℕ) (μ₁ μ₂ μ₃ τ F M' A' : ℝ) : Prop where
  step : 0 ≤ τ
  F_nn : 0 ≤ F
  M_nn : 0 ≤ M'
  A_nn : 0 ≤ A'
  μ₂_nn : 0 ≤ μ₂
  left : 0 ≤ u a ∧ u a ≤ μ₁
  middle : 0 ≤ v b ∧ v b ≤ F * μ₂
  right : 0 ≤ w c ∧ w c ≤ μ₃
  du : |u a - prev u a| ≤ A' * τ * μ₁
  dv : |prev v b - v b| ≤ M' * τ * μ₂
  dw : |w c - prev w c| ≤ A' * τ * μ₃

variable {u v w : ℕ → ℝ} {a b c : ℕ} {μ₁ μ₂ μ₃ R₁ R₂ R₃ τ F M A M' A' P Q : ℝ}

theorem Signed.absolute (h : Signed u v w a b c μ₁ μ₂ μ₃ R₁ R₂ R₃ τ F M A)
    (hM : 0 ≤ M') (hA : 0 ≤ A')
    (hu : |u a - prev u a| ≤ A' * τ * μ₁)
    (hv : |prev v b - v b| ≤ M' * τ * μ₂)
    (hw : |w c - prev w c| ≤ A' * τ * μ₃) :
    Absolute u v w a b c μ₁ μ₂ μ₃ τ F M' A' := by
  refine ⟨h.step, h.F_nn, hM, hA, h.μ₂_nn, ?_, ⟨h.middle.1, h.middle.2.trans ?_⟩, ?_,
    hu, hv, hw⟩
  · rw [h.left]
    exact ⟨mul_nonneg h.μ₁_nn h.r₁.1, mul_le_of_le_one_right h.μ₁_nn h.r₁.2⟩
  · exact mul_le_of_le_one_right (mul_nonneg h.F_nn h.μ₂_nn) h.r₂.2
  · rw [h.right]
    exact ⟨mul_nonneg h.μ₃_nn h.r₃.1, mul_le_of_le_one_right h.μ₃_nn h.r₃.2⟩

theorem Signed.f_le (h : Signed u v w a b c μ₁ μ₂ μ₃ R₁ R₂ R₃ τ F M A) :
    f u v w a b c ≤ τ * (μ₁ * μ₂ * μ₃) * ((M * R₃ + F * A) * R₁ * R₂) := by
  have hu : 0 ≤ u a := h.left.symm ▸ mul_nonneg h.μ₁_nn h.r₁.1
  have hw : 0 ≤ w c := h.right.symm ▸ mul_nonneg h.μ₃_nn h.r₃.1
  calc
    _ ≤ u a * (M * τ * μ₂ * R₂ * w c + F * μ₂ * R₂ * (A * τ * μ₃)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h.dv hw)
        ((mul_le_mul_of_nonneg_left h.dw h.middle.1).trans
          (mul_le_mul_of_nonneg_right h.middle.2
            (mul_nonneg (mul_nonneg h.A_nn h.step) h.μ₃_nn)))) hu
    _ = _ := by rw [h.left, h.right]; ring

theorem Signed.g_le (h : Signed u v w a b c μ₁ μ₂ μ₃ R₁ R₂ R₃ τ F M A) :
    g u v w a b c ≤ τ * (μ₁ * μ₂ * μ₃) * ((M * R₁ + F * A) * R₃ * R₂) := by
  have s : Signed w v u c b a μ₃ μ₂ μ₁ R₃ R₂ R₁ τ F M A :=
    ⟨h.μ₃_nn, h.μ₂_nn, h.μ₁_nn, h.r₃, h.r₂, h.r₁, h.step, h.F_nn, h.M_nn, h.A_nn,
      h.right, h.middle, h.left, h.dw, h.dv, h.du⟩
  rw [g, mul_comm _ (w c), show μ₁ * μ₂ * μ₃ = μ₃ * μ₂ * μ₁ by ring]
  exact s.f_le

theorem Absolute.abs_f_le (h : Absolute u v w a b c μ₁ μ₂ μ₃ τ F M' A') :
    |f u v w a b c| ≤ τ * (μ₁ * μ₂ * μ₃) * (M' + F * A') := by
  rw [f, abs_mul, abs_of_nonneg h.left.1]
  calc
    _ ≤ μ₁ * (|(prev v b - v b) * w c| + |v b * (w c - prev w c)|) :=
      mul_le_mul h.left.2 (abs_add_le _ _) (abs_nonneg _) (h.left.1.trans h.left.2)
    _ ≤ μ₁ * (M' * τ * μ₂ * μ₃ + F * μ₂ * (A' * τ * μ₃)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h.right.1, abs_of_nonneg h.middle.1]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul h.dv h.right.2 h.right.1 ((abs_nonneg _).trans h.dv))
        (mul_le_mul h.middle.2 h.dw (abs_nonneg _) (mul_nonneg h.F_nn h.μ₂_nn)))
        (h.left.1.trans h.left.2)
    _ = _ := by ring

theorem Absolute.abs_g_le (h : Absolute u v w a b c μ₁ μ₂ μ₃ τ F M' A') :
    |g u v w a b c| ≤ τ * (μ₁ * μ₂ * μ₃) * (M' + F * A') := by
  have s : Absolute w v u c b a μ₃ μ₂ μ₁ τ F M' A' :=
    ⟨h.step, h.F_nn, h.M_nn, h.A_nn, h.μ₂_nn, h.right, h.middle, h.left, h.dw, h.dv, h.du⟩
  rw [g, mul_comm _ (w c), show μ₁ * μ₂ * μ₃ = μ₃ * μ₂ * μ₁ by ring]
  exact s.abs_f_le

private theorem mul_parts {x y B C : ℝ} (hx : x ≤ B) (ha : |x| ≤ C) :
    x * y ≤ B * max 0 y + C * max 0 (-y) := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_right hy, max_eq_left (neg_nonpos.mpr hy), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hx hy
  · rw [max_eq_left hy, max_eq_right (neg_nonneg.mpr hy), mul_zero, zero_add]
    simpa only [neg_mul_neg] using
      mul_le_mul_of_nonneg_right ((neg_le_abs x).trans ha) (neg_nonneg.mpr hy)

/-- Positive parts use the signed coefficients in the order used by CutSum.
The negative parts share a common absolute bound. -/
theorem terms_le {B D C : ℝ} (hf : f u v w a b c ≤ B) (hg : g u v w a b c ≤ D)
    (hf' : |f u v w a b c| ≤ C) (hg' : |g u v w a b c| ≤ C) :
    terms u v w a b c P Q ≤ B * max 0 P + D * max 0 Q +
      C * (max 0 (-P) + max 0 (-Q)) := by
  rw [terms_eq, mul_add C, add_add_add_comm (B * _) (D * _)]
  exact add_le_add (mul_parts hf hf') (mul_parts hg hg')

theorem Signed.terms_le (h : Signed u v w a b c μ₁ μ₂ μ₃ R₁ R₂ R₃ τ F M A)
    (k : Absolute u v w a b c μ₁ μ₂ μ₃ τ F M' A') :
    terms u v w a b c P Q ≤
      τ * (μ₁ * μ₂ * μ₃) * ((M * R₃ + F * A) * R₁ * R₂) * max 0 P +
      τ * (μ₁ * μ₂ * μ₃) * ((M * R₁ + F * A) * R₃ * R₂) * max 0 Q +
      τ * (μ₁ * μ₂ * μ₃) * (M' + F * A') * (max 0 (-P) + max 0 (-Q)) :=
  TripleCost.terms_le h.f_le h.g_le k.abs_f_le k.abs_g_le

theorem Absolute.abs_terms_le (h : Absolute u v w a b c μ₁ μ₂ μ₃ τ F M' A') :
    |terms u v w a b c P Q| ≤ τ * (μ₁ * μ₂ * μ₃) * (M' + F * A') * (|P| + |Q|) := by
  rw [terms_eq, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h.abs_f_le (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h.abs_g_le (abs_nonneg _))

end
end Traffic.V2.TripleCost

#print axioms Traffic.V2.TripleCost.terms_eq
#print axioms Traffic.V2.TripleCost.Signed.absolute
#print axioms Traffic.V2.TripleCost.Signed.f_le
#print axioms Traffic.V2.TripleCost.Signed.g_le
#print axioms Traffic.V2.TripleCost.Absolute.abs_f_le
#print axioms Traffic.V2.TripleCost.Absolute.abs_g_le
#print axioms Traffic.V2.TripleCost.terms_le
#print axioms Traffic.V2.TripleCost.Signed.terms_le
#print axioms Traffic.V2.TripleCost.Absolute.abs_terms_le
