import FoxLi.Inherit
import FoxLi.Swap

set_option linter.unusedSectionVars false

/-! Inheritance on both sides, and the averages used by one embedding step. -/

namespace FoxLi
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma D_swap (F : V → V → ℝ) (u v : V → ℝ) : D (fun x y => F y x) v u = D F u v := by
  have aux : ∀ (F : V → V → ℝ) (u v : V → ℝ), D (fun x y => F y x) v u ≤ D F u v := by
    intro F u v
    refine D_le fun A B => ?_
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (le_D F u v B A)
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  exact le_antisymm (aux F u v) (aux (fun x y => F y x) v u)

lemma D_scale (F : V → V → ℝ) (u v : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    D (fun x y => c * F x y) u v ≤ c * D F u v := by
  refine D_le fun A B => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_D F u v A B) hc)
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- Weights bounded pointwise by multiples of other weights. -/
lemma D_mono {F : V → V → ℝ} {u v u' v' : V → ℝ} {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (u0 : ∀ x, 0 ≤ u x) (v0 : ∀ x, 0 ≤ v x) (u0' : ∀ x, 0 ≤ u' x) (v0' : ∀ x, 0 ≤ v' x)
    (hu : ∀ x, u x ≤ c * u' x) (hv : ∀ x, v x ≤ c' * v' x) :
    D F u v ≤ c * c' * D F u' v' := by
  classical
  have ratio : ∀ {u u' : V → ℝ} {c : ℝ}, 0 ≤ c → (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ u' x) →
      (∀ x, u x ≤ c * u' x) → ∃ a : V → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, a x ≤ c) ∧
        ∀ x, u x = a x * u' x := by
    intro u u' c hc h0 h0' h
    refine ⟨fun x => if u' x = 0 then 0 else u x / u' x, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · dsimp only; split_ifs
      · exact le_rfl
      · exact div_nonneg (h0 x) (h0' x)
    · dsimp only; split_ifs with e
      · exact hc
      · exact (div_le_iff₀ (lt_of_le_of_ne (h0' x) (Ne.symm e))).mpr (h x)
    · dsimp only; split_ifs with e
      · have := h x; rw [e, mul_zero] at this; rw [e, mul_zero]; exact le_antisymm this (h0 x)
      · rw [div_mul_cancel₀ _ e]
  obtain ⟨a, a0, a1, ha⟩ := ratio hc u0 u0' hu
  obtain ⟨b, b0, b1, hb⟩ := ratio hc' v0 v0' hv
  refine D_le fun A B => ?_
  refine le_trans (le_of_eq ?_) (bilinear_le (E := fun x y => F x y * u' x * v' y) hc hc'
    (fun S T => le_D F u' v' S T) a0 a1 b0 b1 A B)
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ha x, hb y]; ring

/-- The multiplier by a normalized random star, or by one. -/
noncomputable def star (s : Prop) (R : V → V → Prop) (P : ℝ) (x y : V) : ℝ := by
  classical exact if s then P * ind (R x y) else 1

lemma star_nonneg {s : Prop} {R : V → V → Prop} {P : ℝ} (hP : 1 ≤ P) (x y : V) :
    0 ≤ star s R P x y := by
  unfold star; split_ifs
  · exact mul_nonneg (by linarith) (ind_nonneg _)
  · exact zero_le_one

lemma star_le {s : Prop} {R : V → V → Prop} {P : ℝ} (hP : 1 ≤ P) (x y : V) :
    star s R P x y ≤ P := by
  unfold star; split_ifs
  · exact mul_le_of_le_one_right (by linarith) (ind_le_one _)
  · exact hP

/-- The loss in one use of `inherit_one`. -/
noncomputable def loss (N α P δ η κ : ℝ) (m : ℕ) : ℝ :=
  (P + 1) * (α * (α * P) * (η * N^2)) + (P + 1) * (N * α * (m * η * κ)) + α * α * δ

theorem inherit_two [Nonempty V] {R₁ R₂ : V → V → Prop} {s₁ s₂ : Prop} {P δ η κ : ℝ} {m B : ℕ}
    (h₁ : s₁ → Spread R₁ P δ η κ m B) (h₂ : s₂ → Spread R₂ P δ η κ m B)
    (hP : 1 ≤ P) (hδ : 0 ≤ δ) (hη : 0 < η) (hκ : 0 < κ) (hm : 1 < m * η^2)
    {F : V → V → ℝ} (hF : ∀ x y, |F x y| ≤ 1) {α : ℝ} (hα : 0 ≤ α)
    (hB : Fintype.card V * (α * P) ≤ κ * B)
    {ρ u v : V → ℝ} (ρ0 : ∀ x, 0 ≤ ρ x) (ρ1 : ∀ x, ρ x ≤ α) (ρs : ∑ x, ρ x = 1)
    (u0 : ∀ x, 0 ≤ u x) (u1 : ∀ x, u x ≤ α) (v0 : ∀ x, 0 ≤ v x) (v1 : ∀ x, v x ≤ α) :
    ∑ x, ρ x * D F (fun y => u y * star s₁ R₁ P x y) (fun z => v z * star s₂ R₂ P x z)
      ≤ D F u v + 2 * loss (Fintype.card V) α P δ η κ m := by
  have P0 : 0 ≤ P := by linarith
  have αP : 0 ≤ α * P := mul_nonneg hα P0
  have αα : α ≤ α * P := le_mul_of_one_le_right hα hP
  have l0 : 0 ≤ loss (Fintype.card V) α P δ η κ m := by unfold loss; positivity
  have sumle : ∀ b : V → ℝ, (∀ z, b z ≤ α * P) → ∑ z, b z ≤ κ * B := fun b hb =>
    (sum_le_sum fun z _ => hb z).trans (by simpa using hB)
  have b1 : ∀ x z, v z * star s₂ R₂ P x z ≤ α * P := fun x z =>
    mul_le_mul (v1 z) (star_le hP x z) (star_nonneg hP x z) hα
  have b0 : ∀ x z, 0 ≤ v z * star s₂ R₂ P x z := fun x z => mul_nonneg (v0 z) (star_nonneg hP x z)
  have st1 : ∑ x, ρ x * D F (fun y => u y * star s₁ R₁ P x y) (fun z => v z * star s₂ R₂ P x z)
      ≤ ∑ x, ρ x * D F u (fun z => v z * star s₂ R₂ P x z)
        + loss (Fintype.card V) α P δ η κ m := by
    by_cases hs : s₁
    · simp only [star, hs, ite_true]
      exact inherit_one (h₁ hs) P0 hη hκ hm hF hα αP ρ0 ρ1 ρs.le u0 u1 b0 b1
        (fun x => sumle _ (b1 x))
    · simp only [star, hs, ite_false, mul_one]
      linarith
  have st2 : ∑ x, ρ x * D F u (fun z => v z * star s₂ R₂ P x z)
      ≤ D F u v + loss (Fintype.card V) α P δ η κ m := by
    have e : ∑ x, ρ x * D F u v = D F u v := by rw [← sum_mul, ρs, one_mul]
    by_cases hs : s₂
    · simp only [star, hs, ite_true]
      have := inherit_one (h₂ hs) P0 hη hκ hm (F := fun x y => F y x) (fun x y => hF y x) hα αP
        ρ0 ρ1 ρs.le v0 v1 (b := fun _ => u) (fun _ => u0) (fun _ z => (u1 z).trans αα)
        (fun _ => sumle _ fun z => (u1 z).trans αα)
      simp only [D_swap] at this
      rw [e] at this
      exact this
    · simp only [star, hs, ite_false, mul_one]
      linarith
  linarith

/-- Replacing one external multiplier by one, inside an average with bounded weights. -/
lemma ext_upper {R : V → V → Prop} {P δ η κ : ℝ} {m B : ℕ} (hR : Spread R P δ η κ m B)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {a b : V → ℝ} (a0 : ∀ x, 0 ≤ a x) (a1 : ∀ x, a x ≤ α)
    (b0 : ∀ x, 0 ≤ b x) (b1 : ∀ x, b x ≤ β) :
    ∑ x, a x * ∑ y, b y * (P * ind (R x y)) ≤ (∑ x, a x) * ∑ y, b y + α * β * δ := by
  have := bilinear_le hα hβ hR.upper a0 a1 b0 b1 univ univ
  have e : ∑ x, a x * ∑ y, b y * (P * ind (R x y))
      = (∑ x, a x) * ∑ y, b y + ∑ x, ∑ y, (P * ind (R x y) - 1) * a x * b y := by
    rw [sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  linarith

/-- Few centres have a small star, in the sense of the weight `ρ`. -/
lemma ext_mass {R : V → V → Prop} {P δ η κ : ℝ} {m B : ℕ} (hR : Spread R P δ η κ m B)
    {α ζ : ℝ} (hα : 0 ≤ α) (hζ : 0 < ζ) {ρ b : V → ℝ} (ρ0 : ∀ x, 0 ≤ ρ x) (ρ1 : ∀ x, ρ x ≤ α)
    (b0 : ∀ x, 0 ≤ b x) (b1 : ∀ x, b x ≤ α) (bs : ∑ y, b y = 1) (S : Finset V)
    (hS : ∀ x ∈ S, ∑ y, b y * (P * ind (R x y)) < 1 - ζ) :
    ∑ x ∈ S, ρ x ≤ α * α * δ / ζ := by
  rw [le_div_iff₀ hζ, sum_mul]
  refine le_trans (sum_le_sum fun x hx => ?_) (bilinear_le hα hα hR.lower ρ0 ρ1 b0 b1 S univ)
  have e : ∑ y, (1 - P * ind (R x y)) * ρ x * b y
      = ρ x * (1 - ∑ y, b y * (P * ind (R x y))) := by
    have e1 : ∑ y, ρ x * b y = ρ x := by rw [← mul_sum, bs, mul_one]
    have e2 : ∑ y, ρ x * (b y * (P * ind (R x y))) = ρ x * ∑ y, b y * (P * ind (R x y)) := by
      rw [mul_sum]
    rw [mul_sub, mul_one, ← e2]
    nth_rewrite 2 [← e1]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith [hS x hx]) (ρ0 x)

/-- Few rows of a kernel of total mass at least `1 - ε` have small mass. -/
lemma int_mass {ρ Z : V → ℝ} (ρ0 : ∀ x, 0 ≤ ρ x) (ρs : ∑ x, ρ x = 1) (Z1 : ∀ x, Z x ≤ 1)
    {ε ζ : ℝ} (hζ : 0 < ζ) (h : 1 - ε ≤ ∑ x, ρ x * Z x) (S : Finset V)
    (hS : ∀ x ∈ S, Z x < 1 - ζ) : ∑ x ∈ S, ρ x ≤ ε / ζ := by
  rw [le_div_iff₀ hζ, sum_mul]
  have a : ∑ x ∈ S, ρ x * ζ ≤ ∑ x ∈ S, ρ x * (1 - Z x) :=
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (by linarith [hS x hx]) (ρ0 x)
  have b : ∑ x ∈ S, ρ x * (1 - Z x) ≤ ∑ x, ρ x * (1 - Z x) :=
    sum_le_univ_sum_of_nonneg fun x => mul_nonneg (ρ0 x) (by linarith [Z1 x])
  have c : ∑ x, ρ x * (1 - Z x) = 1 - ∑ x, ρ x * Z x := by
    simp only [mul_sub, mul_one, sum_sub_distrib, ρs]
  linarith

end FoxLi
