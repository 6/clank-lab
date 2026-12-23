import FoxLi.Cut

set_option linter.unusedSectionVars false

/-! Averages over finite function spaces, used instead of probability. -/

namespace FoxLi
open Finset Classical

variable {I K Ω : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype Ω]

/-- Uniform average. -/
noncomputable def av (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

lemma av_add (f g : Ω → ℝ) : av (fun ω => f ω + g ω) = av f + av g := by
  simp [av, sum_add_distrib, add_div]

lemma av_mul (c : ℝ) (f : Ω → ℝ) : av (fun ω => c * f ω) = c * av f := by
  simp [av, ← mul_sum, mul_div_assoc]

lemma av_sum {β : Type*} (B : Finset β) (f : β → Ω → ℝ) :
    av (fun ω => ∑ b ∈ B, f b ω) = ∑ b ∈ B, av (f b) := by
  simp only [av, sum_div]; rw [sum_comm]

lemma av_const [Nonempty Ω] (c : ℝ) : av (fun _ : Ω => c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [av, sum_const, card_univ, nsmul_eq_mul]; field_simp

lemma av_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma av_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

lemma exists_le_av [Nonempty Ω] (f : Ω → ℝ) : ∃ ω, f ω ≤ av f := by
  by_contra h
  push Not at h
  have pos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have := sum_lt_sum_of_nonempty (univ_nonempty (α := Ω)) fun ω _ => h ω
  simp only [sum_const, card_univ, nsmul_eq_mul, av] at this
  rw [mul_div_cancel₀ _ pos.ne'] at this
  exact lt_irrefl _ this

/-- Coordinates are independent. -/
lemma av_prod (g : I → K → ℝ) : av (fun ω : I → K => ∏ i, g i (ω i)) = ∏ i, av (g i) := by
  have : ∑ ω : I → K, ∏ i, g i (ω i) = ∏ i, ∑ k, g i k := by
    rw [prod_univ_sum]; simp [Fintype.piFinset_univ]
  unfold av
  rw [this, prod_div_distrib]
  simp

/-- An average of a function of two coordinates. -/
lemma av_two [Nonempty K] {i j : I} (hij : i ≠ j) (c : ℝ) (g h : K → ℝ) :
    av (fun ω : I → K => 1 + c * (g (ω i) * h (ω j))) = 1 + c * (av g * av h) := by
  rw [av_add, av_const, av_mul]
  have : (fun ω : I → K => g (ω i) * h (ω j))
      = fun ω => ∏ k, (if k = i then g (ω k) else 1) * (if k = j then h (ω k) else 1) := by
    ext ω; rw [prod_mul_distrib]; simp
  rw [this, av_prod (fun k x => (if k = i then g x else 1) * (if k = j then h x else 1))]
  have e : ∀ k, av (fun x : K => (if k = i then g x else 1) * (if k = j then h x else 1))
      = (if k = i then av g else 1) * (if k = j then av h else 1) := by
    intro k
    by_cases h1 : k = i
    · have h2 : k ≠ j := fun h => hij (h1.symm.trans h)
      simp [h1, hij]
    · by_cases h2 : k = j
      · simp [h2, Ne.symm hij]
      · simp [h1, h2, av_const]
  simp only [e, prod_mul_distrib]; simp

lemma av_zero {S : ℕ} [NeZero S] : av (fun x : Fin S => ind (x = 0)) = 1 / S := by
  have : ∑ x : Fin S, ind (x = 0) = 1 := by
    have : ∀ x : Fin S, ind (x = 0) = if x = 0 then (1:ℝ) else 0 := fun x => by
      unfold ind; split_ifs <;> rfl
    simp [this]
  simp [av, this]

lemma av_eq {P : ℕ} (hP : 0 < P) (k : Fin P) : av (fun x : Fin P => ind (x = k)) = 1 / P := by
  have : ∑ x : Fin P, ind (x = k) = 1 := by
    have : ∀ x : Fin P, ind (x = k) = if x = k then (1:ℝ) else 0 := fun x => by
      unfold ind; split_ifs <;> rfl
    simp [this]
  simp [av, this]

lemma exp_quad {z : ℝ} (h : |z| ≤ 1) : Real.exp z ≤ 1 + z + z ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le h
  linarith [(abs_le.mp this).2]

end FoxLi
