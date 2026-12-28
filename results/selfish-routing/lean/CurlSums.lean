import Curl

/-!
Finite summation by parts. Each axis includes
both endpoints. The last payment survives when the penultimate weight
is nonzero, even though the last weight vanishes.
-/

namespace Traffic.CurlSums
noncomputable section
open Finset Curl

/-- The mass one step earlier, extended by zero on the left. -/
def prev (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | a + 1 => u a

@[simp] theorem prev_zero (u : ℕ → ℝ) : prev u 0 = 0 := rfl
@[simp] theorem prev_succ (u : ℕ → ℝ) (a : ℕ) : prev u (a + 1) = u a := rfl

/-- Reindex a single forward shift. The value at n+1 has coefficient zero. -/
theorem shift {n : ℕ} {u : ℕ → ℝ} (hu : u n = 0) (f : ℕ → ℝ) :
    (∑ a ∈ range (n + 1), u a * f (a + 1)) =
      ∑ a ∈ range (n + 1), prev u a * f a := by
  rw [sum_range_succ, sum_range_succ' (fun a => prev u a * f a)]
  simp only [hu, prev_succ, prev_zero, zero_mul]

section Algebra

variable {l m n : ℕ} {u v w : ℕ → ℝ}

private theorem shift_left (hu : u l = 0) (G : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * (v b * (w c * G (a + 1) b c))) =
    ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      prev u a * (v b * (w c * G a b c)) := by
  simpa only [mul_sum] using shift hu (fun a =>
    ∑ b ∈ range (m + 1), v b * ∑ c ∈ range (n + 1), w c * G a b c)

private theorem shift_mid (hv : v m = 0) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * (v b * (w c * F a (b + 1) c))) =
    ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * (prev v b * (w c * F a b c)) := by
  refine sum_congr rfl fun a _ => ?_
  simpa only [mul_sum] using congrArg (u a * ·)
    (shift hv (fun b => ∑ c ∈ range (n + 1), w c * F a b c))

private theorem shift_right (hw : w n = 0) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * (v b * (w c * F a b (c + 1)))) =
    ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * (v b * (prev w c * F a b c)) := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simpa only [mul_sum] using congrArg (fun z => u a * (v b * z)) (shift hw (F a b))

/-- The three terms of (6), including the unchanged factors from (5).
Here P and Q are the payments Aᵢⱼ and Aⱼₖ at the current profile. -/
def terms (u v w : ℕ → ℝ) (a b c : ℕ) (P Q : ℝ) : ℝ :=
  u a * (prev v b - v b) * w c * (P + Q) +
  u a * v b * (w c - prev w c) * P +
  (u a - prev u a) * v b * w c * Q

/-- The payment side is an equality for arbitrary tables. -/
theorem transfer (hu : u l = 0) (hv : v m = 0) (hw : w n = 0)
    (F G : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * v b * w c *
        (((F a (b + 1) c - F a b c) - (F a b (c + 1) - F a b c)) -
         ((G (a + 1) b c - G a b c) - (G a (b + 1) c - G a b c)))) =
    ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      terms u v w a b c (F a b c) (G a b c) := by
  simp only [terms, mul_assoc, mul_add, mul_sub, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [shift_left hu G, shift_mid hv F, shift_mid hv G, shift_right hw F]
  ring

end Algebra

/-- No restriction on the extension beyond n. -/
structure Weight (n : ℕ) (u : ℕ → ℝ) : Prop where
  nonneg : ∀ a ≤ n, 0 ≤ u a
  first : u 0 = 0
  last : u n = 0

theorem Weight.interior {n a : ℕ} {u : ℕ → ℝ} (hu : Weight n u)
    (ha : a ≤ n) (hne : u a ≠ 0) : 0 < a ∧ a < n :=
  ⟨Nat.pos_of_ne_zero (fun h => hne (h ▸ hu.first)),
    lt_of_le_of_ne ha (fun h => hne (h ▸ hu.last))⟩

variable {g : Grid} {Y : Prices g.m} {i j k : Fin g.m} {τ : ℝ}
variable {l m n : ℕ} {u v w : ℕ → ℝ}
variable {X : ℕ → ℕ → ℕ → Profile g.m}

/-- At a charged point, only the three immediate successors are needed. -/
structure Steps (g : Grid) (i j k : Fin g.m) (τ : ℝ)
    (X : ℕ → ℕ → ℕ → Profile g.m) (a b c : ℕ) : Prop where
  left : X (a + 1) b c = X a b c + bump i τ
  mid : X a (b + 1) c = X a b c + bump j τ
  right : X a b (c + 1) = X a b c + bump k τ
  hasLeft : g.has (X (a + 1) b c)
  hasMid : g.has (X a (b + 1) c)
  hasRight : g.has (X a b (c + 1))

/-- Summation by parts, allowing arbitrary extensions of the table away from
the support and its three forward neighbors. -/
theorem weighted_triangle_of_support
    (ht : Tests g Y) (hτ : 0 ≤ τ) (hij : i < j) (hjk : j < k)
    (hu : Weight l u) (hv : Weight m v) (hw : Weight n w)
    (hs : ∀ a b c, a ≤ l → b ≤ m → c ≤ n →
      u a ≠ 0 → v b ≠ 0 → w c ≠ 0 → Steps g i j k τ X a b c) :
    (∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * v b * w c * (τ * (D Y (X a b c) i j τ - D Y (X a b c) k j τ))) ≤
    ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      terms u v w a b c (A Y (X a b c) i j τ) (A Y (X a b c) j k τ) := by
  refine le_of_le_of_eq ?_ (transfer hu.last hv.last hw.last
    (fun a b c => A Y (X a b c) i j τ) (fun a b c => A Y (X a b c) j k τ))
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
  have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
  have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
  have hc' := Nat.le_of_lt_succ (mem_range.mp hc)
  by_cases h₁ : u a = 0
  · simp only [h₁, zero_mul, le_refl]
  by_cases h₂ : v b = 0
  · simp only [h₂, mul_zero, zero_mul, le_refl]
  by_cases h₃ : w c = 0
  · simp only [h₃, mul_zero, zero_mul, le_refl]
  have s := hs a b c ha' hb' hc' h₁ h₂ h₃
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (mul_nonneg (hu.nonneg a ha') (hv.nonneg b hb')) (hw.nonneg c hc'))
  rw [s.left, s.mid, s.right]
  exact (Curl.triangle ht hτ hij hjk (s.left ▸ s.hasLeft)
    (s.mid ▸ s.hasMid) (s.right ▸ s.hasRight)).2.1

/-- Finite-box form of summation by parts, before dividing by τ.
The upper indices l, m, n may differ or be zero. Each step is required
only when its successor is still in the box. For an interior support
with fewer grid or step hypotheses, use weighted_triangle_of_support. -/
theorem weighted_triangle
    (ht : Tests g Y) (hτ : 0 ≤ τ) (hij : i < j) (hjk : j < k)
    (hu : Weight l u) (hv : Weight m v) (hw : Weight n w)
    (hX : ∀ a b c, a ≤ l → b ≤ m → c ≤ n → g.has (X a b c))
    (hi : ∀ a b c, a < l → b ≤ m → c ≤ n → X (a + 1) b c = X a b c + bump i τ)
    (hj : ∀ a b c, a ≤ l → b < m → c ≤ n → X a (b + 1) c = X a b c + bump j τ)
    (hk : ∀ a b c, a ≤ l → b ≤ m → c < n → X a b (c + 1) = X a b c + bump k τ) :
    (∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      u a * v b * w c * (τ * (D Y (X a b c) i j τ - D Y (X a b c) k j τ))) ≤
    ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1), ∑ c ∈ range (n + 1),
      (u a * (prev v b - v b) * w c * (A Y (X a b c) i j τ + A Y (X a b c) j k τ) +
       u a * v b * (w c - prev w c) * A Y (X a b c) i j τ +
       (u a - prev u a) * v b * w c * A Y (X a b c) j k τ) := by
  apply weighted_triangle_of_support (X := X) ht hτ hij hjk hu hv hw
  intro a b c ha hb hc h₁ h₂ h₃
  have ha' := (hu.interior ha h₁).2
  have hb' := (hv.interior hb h₂).2
  have hc' := (hw.interior hc h₃).2
  exact ⟨hi a b c ha' hb hc, hj a b c ha hb' hc, hk a b c ha hb hc',
    hX (a + 1) b c ha' hb hc, hX a (b + 1) c ha hb' hc, hX a b (c + 1) ha hb hc'⟩

end
end Traffic.CurlSums

#print axioms Traffic.CurlSums.shift
#print axioms Traffic.CurlSums.Weight.interior
#print axioms Traffic.CurlSums.transfer
#print axioms Traffic.CurlSums.weighted_triangle_of_support
#print axioms Traffic.CurlSums.weighted_triangle
