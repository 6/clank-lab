import FoxLi.Cut

set_option linter.unusedSectionVars false

/-! One-sided inheritance: a random star does not raise the weighted rectangle maximum by
much, on average over its centre, whatever the matrix and the other weight are. -/

namespace FoxLi
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The positive part of a signed combination of row indicators, with integer coefficients
that may depend on the centre `x`. -/
noncomputable def comb {m : ℕ} (η κ : ℝ) (σ : Fin m → Bool) (P : Fin m → Finset V)
    (β : V → Fin m → ℕ) (x y : V) : ℝ :=
  max 0 (∑ t, (if σ t then η else -η) * ind (y ∈ P t) * (κ * β x t))

/-- The rectangle and test-function bounds asked of a terminal graph `R` of density `1/p`. -/
structure Spread (R : V → V → Prop) (p δ η κ : ℝ) (m B : ℕ) : Prop where
  test : ∀ (X U : Finset V) (σ : Fin m → Bool) (P : Fin m → Finset V) (β : V → Fin m → ℕ),
    (∀ x t, β x t ≤ B) →
    ∑ x ∈ X, ∑ y ∈ U, (p * ind (R x y) - 1) * comb η κ σ P β x y ≤ δ
  upper : ∀ X U : Finset V, ∑ x ∈ X, ∑ y ∈ U, (p * ind (R x y) - 1) ≤ δ
  lower : ∀ X U : Finset V, ∑ x ∈ X, ∑ y ∈ U, (1 - p * ind (R x y)) ≤ δ

theorem inherit_one [Nonempty V] {R : V → V → Prop} {p δ η κ : ℝ} {m B : ℕ}
    (hR : Spread R p δ η κ m B) (hp : 0 ≤ p) (hη : 0 < η) (hκ : 0 < κ) (hm : 1 < m * η^2)
    {F : V → V → ℝ} (hF : ∀ x y, |F x y| ≤ 1) {α α' : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    {ρ u : V → ℝ} (ρ0 : ∀ x, 0 ≤ ρ x) (ρ1 : ∀ x, ρ x ≤ α) (ρs : ∑ x, ρ x ≤ 1)
    (u0 : ∀ x, 0 ≤ u x) (u1 : ∀ x, u x ≤ α)
    {b : V → V → ℝ} (b0 : ∀ x z, 0 ≤ b x z) (b1 : ∀ x z, b x z ≤ α')
    (bs : ∀ x, ∑ z, b x z ≤ κ * B) :
    ∑ x, ρ x * D F (fun y => u y * (p * ind (R x y))) (b x)
      ≤ ∑ x, ρ x * D F u (b x)
        + ((p + 1) * (α * α' * (η * (Fintype.card V : ℝ)^2))
            + (p + 1) * (Fintype.card V * α * (m * η * κ)) + α * α * δ) := by
  classical
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN : 0 ≤ N := by simp [N]
  obtain ⟨σ, P, Q, cut⟩ := cut_decomposition F hF hη hm
  set G := rects η σ P Q
  choose A Bx hAB using fun x => exists_D F (fun y => u y * (p * ind (R x y))) (b x)
  -- the exact and rounded coefficients
  let β' : V → Fin m → ℝ := fun x t => ∑ z ∈ Bx x, ind (z ∈ Q t) * b x z
  have β'0 : ∀ x t, 0 ≤ β' x t := fun x t =>
    sum_nonneg fun z _ => mul_nonneg (ind_nonneg _) (b0 _ _)
  let β : V → Fin m → ℕ := fun x t => ⌊β' x t / κ⌋₊
  have βlo : ∀ x t, κ * β x t ≤ β' x t := fun x t => by
    have := Nat.floor_le (div_nonneg (β'0 x t) hκ.le)
    rw [mul_comm]; exact (le_div_iff₀ hκ).mp this
  have βhi : ∀ x t, β' x t ≤ κ * β x t + κ := fun x t => by
    have := (Nat.lt_floor_add_one (β' x t / κ)).le
    rw [div_le_iff₀ hκ] at this; linarith
  have βB : ∀ x t, β x t ≤ B := fun x t => by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hκ, mul_comm]
    refine le_trans ?_ (bs x)
    refine (sum_le_sum fun z _ => ?_).trans (sum_le_univ_sum_of_nonneg fun z => b0 x z)
    exact mul_le_of_le_one_left (b0 _ _) (ind_le_one _)
  let L : V → V → ℝ := fun x y => ∑ t, (if σ t then η else -η) * ind (y ∈ P t) * β' x t
  let L' : V → V → ℝ := fun x y => ∑ t, (if σ t then η else -η) * ind (y ∈ P t) * (κ * β x t)
  have hL : ∀ x y, |L x y - L' x y| ≤ m * η * κ := by
    intro x y
    simp only [L, L', ← sum_sub_distrib, ← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _t : Fin m, η * κ := by
          refine sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |(if σ t then η else -η)| = η := by split_ifs <;> simp [abs_of_pos hη]
          have h2 : |ind (y ∈ P t)| ≤ 1 := by rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _
          have h3 : |β' x t - κ * β x t| ≤ κ := by
            rw [abs_le]; constructor <;> linarith [βlo x t, βhi x t]
          rw [h1]
          exact mul_le_mul (mul_le_of_le_one_right hη.le h2) h3 (abs_nonneg _) hη.le
      _ = _ := by simp [mul_assoc]
  have hG : ∀ (x : V) (S : Finset V) (a : V → ℝ),
      ∑ y ∈ S, ∑ z ∈ Bx x, G y z * a y * b x z = ∑ y ∈ S, a y * L x y := by
    intro x S a
    refine sum_congr rfl fun y _ => ?_
    simp only [G, rects, L, β', mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun z _ => by ring
  have split : ∀ (x : V) (S : Finset V) (a : V → ℝ),
      ∑ y ∈ S, ∑ z ∈ Bx x, F y z * a y * b x z
        = ∑ y ∈ S, ∑ z ∈ Bx x, (F y z - G y z) * a y * b x z + ∑ y ∈ S, a y * L x y := by
    intro x S a
    rw [← hG, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  have rnd0 : 0 ≤ (m:ℝ) * η * κ := by positivity
  -- upper bound for the updated maximum
  have up : ∀ x, D F (fun y => u y * (p * ind (R x y))) (b x)
      ≤ p * (α * α' * (η * N^2)) + p * (N * α * (m * η * κ))
        + ∑ y, u y * (p * ind (R x y)) * max 0 (L' x y) := by
    intro x
    have a0 : ∀ y, 0 ≤ u y * (p * ind (R x y)) := fun y =>
      mul_nonneg (u0 y) (mul_nonneg hp (ind_nonneg _))
    have a1 : ∀ y, u y * (p * ind (R x y)) ≤ α * p := fun y =>
      mul_le_mul (u1 y) (mul_le_of_le_one_right hp (ind_le_one _))
        (mul_nonneg hp (ind_nonneg _)) hα
    rw [← hAB x, split x]
    have e1 := bilinear_le (mul_nonneg hα hp) hα'
      (fun S T => (le_abs_self _).trans (cut S T)) a0 a1 (b0 x) (b1 x) (A x) (Bx x)
    have e2 : ∑ y ∈ A x, u y * (p * ind (R x y)) * L x y
        ≤ ∑ y, (u y * (p * ind (R x y)) * max 0 (L' x y) + α * p * (m * η * κ)) := by
      refine (sum_le_sum fun y _ => ?_).trans
        (sum_le_univ_sum_of_nonneg fun y => add_nonneg
          (mul_nonneg (a0 y) (le_max_left _ _)) (mul_nonneg (mul_nonneg hα hp) rnd0))
      have : L x y ≤ max 0 (L' x y) + m * η * κ := by
        linarith [(abs_le.mp (hL x y)).2, le_max_right 0 (L' x y)]
      calc _ ≤ u y * (p * ind (R x y)) * (max 0 (L' x y) + m * η * κ) :=
            mul_le_mul_of_nonneg_left this (a0 y)
        _ ≤ _ := by
            rw [mul_add]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (a1 y) rnd0)
    rw [sum_add_distrib] at e2
    simp only [sum_const, card_univ, nsmul_eq_mul] at e2
    have : (Fintype.card V : ℝ) = N := rfl
    rw [this] at e2
    nlinarith
  -- lower bound for the old maximum
  have lo : ∀ x, ∑ y, u y * max 0 (L' x y)
      ≤ D F u (b x) + α * α' * (η * N^2) + N * α * (m * η * κ) := by
    intro x
    set S := univ.filter fun y => 0 < L' x y
    have e0 : ∑ y, u y * max 0 (L' x y) = ∑ y ∈ S, u y * L' x y := by
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rw [max_eq_right h.le]
      · rw [max_eq_left (not_lt.mp h), mul_zero]
    have e1 : ∑ y ∈ S, u y * L' x y ≤ ∑ y ∈ S, u y * L x y + N * α * (m * η * κ) := by
      have : ∑ y ∈ S, u y * L' x y ≤ ∑ y ∈ S, (u y * L x y + α * (m * η * κ)) := by
        refine sum_le_sum fun y _ => ?_
        have : L' x y ≤ L x y + m * η * κ := by linarith [(abs_le.mp (hL x y)).1]
        nlinarith [mul_le_mul_of_nonneg_left this (u0 y), mul_le_mul_of_nonneg_right (u1 y) rnd0]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
      have c : (S.card : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast card_le_univ S
      nlinarith [mul_le_mul_of_nonneg_right c (mul_nonneg hα rnd0)]
    have e2 := split x S u
    have e3 := bilinear_le hα hα'
      (fun S T => (by
        have := (neg_abs_le (∑ x ∈ S, ∑ y ∈ T, (F x y - rects η σ P Q x y))).trans' (neg_le_neg (cut S T))
        have e : ∑ x ∈ S, ∑ y ∈ T, (rects η σ P Q x y - F x y)
          = -∑ x ∈ S, ∑ y ∈ T, (F x y - rects η σ P Q x y) := by
          simp only [← sum_neg_distrib, neg_sub]
        rw [e]; linarith :
        ∑ x ∈ S, ∑ y ∈ T, (rects η σ P Q x y - F x y) ≤ η * (Fintype.card V : ℝ)^2))
      u0 u1 (b0 x) (b1 x) S (Bx x)
    have e4 : ∑ y ∈ S, ∑ z ∈ Bx x, (rects η σ P Q y z - F y z) * u y * b x z
        = - ∑ y ∈ S, ∑ z ∈ Bx x, (F y z - G y z) * u y * b x z := by
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by simp only [G]; ring
    have e5 := le_D F u (b x) S (Bx x)
    rw [e0]; linarith
  -- the discrepancy of the test function
  have disc : ∑ x, ∑ y, ((p * ind (R x y) - 1) * max 0 (L' x y)) * ρ x * u y ≤ α * α * δ :=
    bilinear_le (E := fun x y => (p * ind (R x y) - 1) * max 0 (L' x y)) hα hα
      (fun X U => hR.test X U σ P β βB) ρ0 ρ1 u0 u1 univ univ
  have swap : ∑ x, ρ x * ∑ y, u y * (p * ind (R x y)) * max 0 (L' x y)
      = ∑ x, ∑ y, ((p * ind (R x y) - 1) * max 0 (L' x y)) * ρ x * u y
        + ∑ x, ρ x * ∑ y, u y * max 0 (L' x y) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  set c1 := α * α' * (η * N^2)
  set c2 := N * α * (m * η * κ)
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  calc _ ≤ ∑ x, ρ x * (p * c1 + p * c2 + ∑ y, u y * (p * ind (R x y)) * max 0 (L' x y)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (up x) (ρ0 x)
    _ = (∑ x, ρ x) * (p * c1 + p * c2)
        + ∑ x, ρ x * ∑ y, u y * (p * ind (R x y)) * max 0 (L' x y) := by
        rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    _ ≤ (p * c1 + p * c2) + (α * α * δ + ∑ x, ρ x * (D F u (b x) + c1 + c2)) := by
        rw [swap]
        refine add_le_add (mul_le_of_le_one_left (by positivity) ρs) (add_le_add disc ?_)
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (lo x) (ρ0 x)
    _ = (p * c1 + p * c2) + α * α * δ + ∑ x, ρ x * D F u (b x) + (∑ x, ρ x) * (c1 + c2) := by
        have : ∑ x, ρ x * (D F u (b x) + c1 + c2)
            = ∑ x, ρ x * D F u (b x) + (∑ x, ρ x) * (c1 + c2) := by
          rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
        rw [this]; ring
    _ ≤ _ := by
        have := mul_le_of_le_one_left (add_nonneg c10 c20) ρs
        linarith

end FoxLi
