import Reduction

namespace KPR
noncomputable section

/-- A uniform exponential envelope for the two powers needed here. -/
private theorem rpow_exp_neg_le_two (t p : ℝ) (ht : 0 < t)
    (hp : 0 ≤ p) (hp₂ : p ≤ 2) :
    t ^ p * Real.exp (-t) ≤ 2 := by
  have h : t ^ p ≤ 2 * Real.exp t := by
    by_cases ht₁ : t ≤ 1
    · have h₁ : t ^ p ≤ 1 := Real.rpow_le_one ht.le ht₁ hp
      have he : 1 ≤ Real.exp t := Real.one_le_exp ht.le
      linarith
    · have h₂ : t ^ p ≤ t ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht₁) hp₂
      rw [Real.rpow_two] at h₂
      have he := Real.pow_div_factorial_le_exp t ht.le 2
      norm_num at he
      linarith
  calc
    t ^ p * Real.exp (-t) ≤ (2 * Real.exp t) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem scaled_rpow_exp_le (x b y p : ℝ) (hx : 0 < x)
    (hb : 0 < b) (hy : 0 < y) (hp : 0 ≤ p) (hp₂ : p ≤ 2) :
    x ^ p * Real.exp (-b * x * y) ≤ (2 * b ^ (-p)) * y ^ (-p) := by
  have hby : 0 < b * y := mul_pos hb hy
  have hc : (b * y) ^ p * (b * y) ^ (-p) = 1 := by
    rw [← Real.rpow_add hby, add_neg_cancel, Real.rpow_zero]
  calc
    x ^ p * Real.exp (-b * x * y) =
        ((x * (b * y)) ^ p * Real.exp (-(x * (b * y)))) * (b * y) ^ (-p) := by
      rw [Real.mul_rpow hx.le hby.le, show -b * x * y = -(x * (b * y)) by ring]
      calc
        x ^ p * Real.exp (-(x * (b * y))) =
            (x ^ p * Real.exp (-(x * (b * y)))) * ((b * y) ^ p * (b * y) ^ (-p)) := by
          rw [hc, mul_one]
        _ = _ := by ring
    _ ≤ 2 * (b * y) ^ (-p) :=
      mul_le_mul_of_nonneg_right
        (rpow_exp_neg_le_two _ _ (mul_pos hx hby) hp hp₂) (by positivity)
    _ = (2 * b ^ (-p)) * y ^ (-p) := by rw [Real.mul_rpow hb.le hy.le, mul_assoc]

/-- A summable inverse-power weight supplies a uniform decay estimate. -/
theorem weighted_exp_decay (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (b p : ℝ) (hb : 0 < b) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (hs : Summable (fun n => a n * ((n : ℝ) + 1) ^ (-p))) :
    ∃ A : ℝ, 0 < A ∧ ∀ y : ℝ, 0 < y →
      Summable (fun n => a n * Real.exp (-b * ((n : ℝ) + 1) * y)) ∧
      (∑' n, a n * Real.exp (-b * ((n : ℝ) + 1) * y)) ≤ A * y ^ (-p) := by
  let w : ℕ → ℝ := fun n => a n * ((n : ℝ) + 1) ^ (-p)
  let S : ℝ := ∑' n, w n
  let C : ℝ := 2 * b ^ (-p)
  have hw (n : ℕ) : 0 ≤ w n := by
    dsimp [w]
    exact mul_nonneg (ha n) (by positivity)
  have hS : 0 ≤ S := tsum_nonneg hw
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 + S * C, by positivity, ?_⟩
  intro y hy
  let f : ℕ → ℝ := fun n => a n * Real.exp (-b * ((n : ℝ) + 1) * y)
  have hf (n : ℕ) : 0 ≤ f n := by
    dsimp [f]
    exact mul_nonneg (ha n) (Real.exp_pos _).le
  have hbound (n : ℕ) : f n ≤ w n * (C * y ^ (-p)) := by
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hcancel : x ^ (-p) * x ^ p = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    change a n * Real.exp (-b * x * y) ≤ w n * (C * y ^ (-p))
    calc
      a n * Real.exp (-b * x * y) =
          w n * (x ^ p * Real.exp (-b * x * y)) := by
        change a n * Real.exp (-b * x * y) =
          (a n * x ^ (-p)) * (x ^ p * Real.exp (-b * x * y))
        rw [← mul_assoc, mul_assoc (a n), hcancel, mul_one]
      _ ≤ w n * (C * y ^ (-p)) :=
        mul_le_mul_of_nonneg_left (scaled_rpow_exp_le x b y p hx hb hy hp hp₂) (hw n)
  have hmajor : Summable (fun n => w n * (C * y ^ (-p))) :=
    hs.mul_right _
  have hs_f : Summable f := Summable.of_nonneg_of_le hf hbound hmajor
  refine ⟨hs_f, ?_⟩
  calc
    (∑' n, f n) ≤ ∑' n, w n * (C * y ^ (-p)) :=
      hs_f.tsum_le_tsum hbound hmajor
    _ = (S * C) * y ^ (-p) := by
      rw [tsum_mul_right]
      exact (mul_assoc S C _).symm
    _ ≤ (1 + S * C) * y ^ (-p) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Simultaneous Fourier and integrated Fourier decay estimates. -/
theorem positive_frequency_decay (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (b : ℝ) (hb : 0 < b)
    (hs : Summable (fun n => a n * ((n : ℝ) + 1) ^ ((-9 : ℝ) / 8))) :
    ∃ A : ℝ, 0 < A ∧ ∀ y : ℝ, 0 < y →
      Summable (fun n => a n * Real.exp (-b * ((n : ℝ) + 1) * y)) ∧
      (∑' n, a n * Real.exp (-b * ((n : ℝ) + 1) * y)) ≤ A * y ^ ((-9 : ℝ) / 8) ∧
      Summable (fun n => a n / (b * ((n : ℝ) + 1)) *
        Real.exp (-b * ((n : ℝ) + 1) * y)) ∧
      (∑' n, a n / (b * ((n : ℝ) + 1)) * Real.exp (-b * ((n : ℝ) + 1) * y)) ≤
        A * y ^ ((-1 : ℝ) / 8) := by
  let c : ℕ → ℝ := fun n => a n / (b * ((n : ℝ) + 1))
  have hc (n : ℕ) : 0 ≤ c n := by
    dsimp [c]
    exact div_nonneg (ha n) (by positivity)
  have hcs : Summable (fun n => c n * ((n : ℝ) + 1) ^ (-(1 / 8 : ℝ))) := by
    convert hs.mul_left b⁻¹ using 1
    ext n
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    change a n / (b * x) * x ^ (-(1 / 8 : ℝ)) =
      b⁻¹ * (a n * x ^ ((-9 : ℝ) / 8))
    have hpow : x⁻¹ * x ^ (-(1 / 8 : ℝ)) = x ^ ((-9 : ℝ) / 8) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
      norm_num
    calc
      a n / (b * x) * x ^ (-(1 / 8 : ℝ)) =
          b⁻¹ * a n * (x⁻¹ * x ^ (-(1 / 8 : ℝ))) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
      _ = _ := by rw [hpow]; ring
  obtain ⟨A, hA, hfirst⟩ := weighted_exp_decay a ha b (9 / 8) hb
    (by norm_num) (by norm_num) (by simpa only [neg_div] using hs)
  obtain ⟨B, hB, hsecond⟩ := weighted_exp_decay c hc b (1 / 8) hb
    (by norm_num) (by norm_num) hcs
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro y hy
  obtain ⟨h₁, h₂⟩ := hfirst y hy
  obtain ⟨h₃, h₄⟩ := hsecond y hy
  refine ⟨h₁, ?_, h₃, ?_⟩
  · rw [neg_div]
    exact h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [neg_div]
    exact h₄.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms weighted_exp_decay
#print axioms positive_frequency_decay
end
end KPR
