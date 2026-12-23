import FoxLi.Rand
import FoxLi.Inherit

set_option linter.unusedSectionVars false

/-! One random label on every pair makes all terminal graphs spread at once. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma fiber_two (e : Sym2 V) : #{x : V × V | s(x.1, x.2) = e} ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    refine (card_le_card (t := {(a, b), (b, a)}) fun x hx => ?_).trans card_le_two
    have := (mem_filter.mp hx).2
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [← h1, ← h2]
    · simp [← h1, ← h2]

/-- Exponential moment of one test. -/
lemma label_moment {P : ℕ} (hP : 0 < P) (g : Sym2 V → Fin P) (h : V → V → ℝ) {H l : ℝ}
    (hH : ∀ x y, |h x y| ≤ H) (hH0 : 0 ≤ H) (hl : 0 ≤ l) (hs : 2 * l * H * P ≤ 1) :
    av (fun ζ : Sym2 V → Fin P =>
        Real.exp (l * ∑ x, ∑ y, h x y * (P * ind (ζ s(x, y) = g s(x, y)) - 1)))
      ≤ Real.exp (4 * l ^ 2 * H ^ 2 * P * (Fintype.card V : ℝ) ^ 2) := by
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  haveI : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  let c : Sym2 V → ℝ := fun e => ∑ x ∈ univ.filter (fun x : V × V => s(x.1, x.2) = e), h x.1 x.2
  have hc : ∀ e, |c e| ≤ 2 * H := by
    intro e
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hH x.1 x.2).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_two e) hH0
  have e1 : ∀ ζ : Sym2 V → Fin P,
      Real.exp (l * ∑ x, ∑ y, h x y * (P * ind (ζ s(x, y) = g s(x, y)) - 1))
        = ∏ e, Real.exp (l * c e * (P * ind (ζ e = g e) - 1)) := by
    intro ζ
    rw [← Real.exp_sum]
    congr 1
    rw [← Fintype.sum_prod_type' (f := fun x y => h x y * (P * ind (ζ s(x, y) = g s(x, y)) - 1)),
      ← sum_fiberwise (s := (univ : Finset (V × V))) (g := fun x : V × V => s(x.1, x.2)), mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [c]
    rw [mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  simp only [e1]
  rw [av_prod (fun e k => Real.exp (l * c e * (P * ind (k = g e) - 1)))]
  have one : ∀ e, av (fun k : Fin P => Real.exp (l * c e * (P * ind (k = g e) - 1)))
      ≤ Real.exp (4 * l ^ 2 * H ^ 2 * P) := by
    intro e
    set z := l * c e
    have hz : |z| ≤ 2 * l * H := by
      rw [abs_mul, abs_of_nonneg hl]; nlinarith [hc e, mul_le_mul_of_nonneg_left (hc e) hl]
    have z2 : z ^ 2 ≤ (2 * l * H) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have b1 : ∀ k : Fin P, Real.exp (z * (P * ind (k = g e) - 1))
        ≤ (1 - z + z ^ 2) + (z * P + z ^ 2 * (P ^ 2 - 2 * P)) * ind (k = g e) := by
      intro k
      by_cases hk : k = g e
      · rw [ind_true hk]
        have : |z * (P * 1 - 1)| ≤ 1 := by
          rw [abs_mul]
          have : |(P:ℝ) * 1 - 1| ≤ P := by rw [abs_le]; constructor <;> linarith
          exact (mul_le_mul hz this (abs_nonneg _) (by positivity)).trans hs
        have := exp_quad this; linarith
      · rw [ind_false hk]
        have : |z * (P * 0 - 1)| ≤ 1 := by
          rw [abs_mul]
          have a : |(P:ℝ) * 0 - 1| = 1 := by simp
          rw [a, mul_one]
          refine hz.trans (le_trans ?_ hs)
          exact le_mul_of_one_le_right (by positivity) hP'
        have := exp_quad this; linarith
    refine (av_mono b1).trans ?_
    rw [av_add, av_const, av_mul, av_eq hP]
    have : (1 - z + z ^ 2) + (z * P + z ^ 2 * (P ^ 2 - 2 * P)) * (1 / P) = 1 + z ^ 2 * (P - 1) := by
      field_simp; ring
    rw [this]
    have a : z ^ 2 * ((P:ℝ) - 1) ≤ 4 * l ^ 2 * H ^ 2 * P := by
      calc _ ≤ (2 * l * H) ^ 2 * (P:ℝ) := mul_le_mul z2 (by linarith) (by linarith) (by positivity)
        _ = _ := by ring
    linarith [Real.add_one_le_exp (4 * l ^ 2 * H ^ 2 * P)]
  refine (prod_le_prod₀ (fun e _ => av_nonneg fun k => (Real.exp_pos _).le) fun e _ => one e).trans ?_
  rw [prod_const, ← Real.exp_nat_mul, card_univ]
  refine Real.exp_le_exp.mpr ?_
  have cS : (Fintype.card (Sym2 V) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have : Fintype.card (Sym2 V) ≤ Fintype.card (V × V) :=
      Fintype.card_le_of_surjective (fun x : V × V => s(x.1, x.2)) fun e => by
        induction e using Sym2.ind with
        | _ a b => exact ⟨(a, b), rfl⟩
    rw [Fintype.card_prod] at this
    rw [sq]; exact_mod_cast this
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left cS (by positivity)

/-- All tests at once. -/
lemma exists_labels_tests {P : ℕ} (hP : 0 < P) {Θ : Type*} [Fintype Θ]
    (g : Θ → Sym2 V → Fin P) (h : Θ → V → V → ℝ) {H l δ : ℝ}
    (hH : ∀ t x y, |h t x y| ≤ H) (hH0 : 0 ≤ H) (hl : 0 < l) (hs : 2 * l * H * P ≤ 1)
    (hcount : Fintype.card Θ * Real.exp (4 * l ^ 2 * H ^ 2 * P * (Fintype.card V : ℝ) ^ 2 - l * δ) < 1) :
    ∃ ζ : Sym2 V → Fin P, ∀ t, ∑ x, ∑ y, h t x y * (P * ind (ζ s(x, y) = g t s(x, y)) - 1) ≤ δ := by
  haveI : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  obtain ⟨ζ, hζ⟩ := exists_le_av fun ζ : Sym2 V → Fin P => ∑ t, Real.exp (-(l * δ)) *
    Real.exp (l * ∑ x, ∑ y, h t x y * (P * ind (ζ s(x, y) = g t s(x, y)) - 1))
  rw [av_sum] at hζ
  have b : ∀ t ∈ (univ : Finset Θ), av (fun ζ : Sym2 V → Fin P => Real.exp (-(l * δ)) *
      Real.exp (l * ∑ x, ∑ y, h t x y * (P * ind (ζ s(x, y) = g t s(x, y)) - 1)))
      ≤ Real.exp (4 * l ^ 2 * H ^ 2 * P * (Fintype.card V : ℝ) ^ 2 - l * δ) := by
    intro t _
    rw [av_mul, sub_eq_add_neg, add_comm, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (label_moment hP (g t) (h t) (hH t) hH0 hl.le hs)
      (Real.exp_pos _).le
  have := hζ.trans (sum_le_sum b)
  rw [sum_const, nsmul_eq_mul, card_univ] at this
  refine ⟨ζ, fun t => ?_⟩
  by_contra hn
  push Not at hn
  have one : 1 ≤ Real.exp (-(l * δ)) *
      Real.exp (l * ∑ x, ∑ y, h t x y * (P * ind (ζ s(x, y) = g t s(x, y)) - 1)) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith [mul_le_mul_of_nonneg_left hn.le hl.le]
  have two := single_le_sum (f := fun t => Real.exp (-(l * δ)) *
      Real.exp (l * ∑ x, ∑ y, h t x y * (P * ind (ζ s(x, y) = g t s(x, y)) - 1)))
      (fun t _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mem_univ t)
  linarith

lemma comb_bound {m : ℕ} {η κ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (σ : Fin m → Bool)
    (Q : Fin m → Finset V) {B : ℕ} (β : V → Fin m → ℕ) (hβ : ∀ x t, β x t ≤ B) (x y : V) :
    0 ≤ comb η κ σ Q β x y ∧ comb η κ σ Q β x y ≤ m * (η * (κ * B)) := by
  refine ⟨le_max_left _ _, max_le (by positivity) ?_⟩
  calc _ ≤ ∑ _t : Fin m, η * (κ * B) := by
        refine sum_le_sum fun t _ => ?_
        have h1 : (if σ t then η else -η) ≤ η := by split_ifs <;> linarith
        have h2 : (0:ℝ) ≤ κ * β x t := by positivity
        have h3 : κ * β x t ≤ κ * B :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hβ x t) hκ
        have h4 : (if σ t then η else -η) * ind (y ∈ Q t) ≤ η := by
          unfold ind; split_ifs <;> linarith
        exact mul_le_mul h4 h3 h2 hη
    _ = _ := by simp

/-- **The labels.** -/
theorem exists_labels {P m B : ℕ} (hP : 0 < P) {Λ : Type*} [Fintype Λ]
    (g : Λ → Sym2 V → Fin P) {η κ H l δ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hH1 : 1 ≤ H) (hH : m * (η * (κ * B)) ≤ H) (hl : 0 < l) (hs : 2 * l * H * P ≤ 1)
    (hcount : Fintype.card Λ * (3 * (2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m
        * (2 ^ Fintype.card V) ^ m * ((B + 1) ^ m) ^ Fintype.card V))
      * Real.exp (4 * l ^ 2 * H ^ 2 * P * (Fintype.card V : ℝ) ^ 2 - l * δ) < 1) :
    ∃ ζ : Sym2 V → Fin P, ∀ τ, Spread (fun x y => ζ s(x, y) = g τ s(x, y)) P δ η κ m B := by
  let Tst := Finset V × Finset V × (Fin m → Bool) × (Fin m → Finset V) × (V → Fin m → Fin (B+1))
  let h : (Λ × Fin 3 × Tst) → V → V → ℝ := fun t x y =>
    ind (x ∈ t.2.2.1 ∧ y ∈ t.2.2.2.1) *
      (if t.2.1 = 0 then comb η κ t.2.2.2.2.1 t.2.2.2.2.2.1 (fun x i => (t.2.2.2.2.2.2 x i).val) x y
        else if t.2.1 = 1 then 1 else -1)
  have hbd : ∀ t x y, |h t x y| ≤ H := by
    intro t x y
    simp only [h]
    rw [abs_mul, abs_of_nonneg (ind_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ind_le_one _)).trans ?_
    split_ifs
    · have := comb_bound hη hκ t.2.2.2.2.1 t.2.2.2.2.2.1 (B := B)
        (fun x i => (t.2.2.2.2.2.2 x i).val) (fun x i => Nat.lt_succ_iff.mp (t.2.2.2.2.2.2 x i).2) x y
      rw [abs_of_nonneg this.1]; exact this.2.trans hH
    · simpa using hH1
    · simpa using hH1
  have card : (Fintype.card (Λ × Fin 3 × Tst) : ℝ)
      = Fintype.card Λ * (3 * (2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m
        * (2 ^ Fintype.card V) ^ m * ((B + 1) ^ m) ^ Fintype.card V)) := by
    simp only [Tst, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_bool]
    push_cast; ring
  obtain ⟨ζ, hζ⟩ := exists_labels_tests hP (fun t : Λ × Fin 3 × Tst => g t.1) h hbd
    (by linarith) hl hs (by rw [card]; exact hcount)
  have rect : ∀ (τ : Λ) (X U : Finset V) (f : V → V → ℝ),
      ∑ x, ∑ y, (ind (x ∈ X ∧ y ∈ U) * f x y) * (P * ind (ζ s(x, y) = g τ s(x, y)) - 1)
        = ∑ x ∈ X, ∑ y ∈ U, (P * ind (ζ s(x, y) = g τ s(x, y)) - 1) * f x y := by
    intro τ X U f
    rw [← sum_filter_add_sum_filter_not univ (· ∈ X)]
    have a : univ.filter (· ∈ X) = X := by ext; simp
    rw [a, show ∑ x ∈ univ.filter (fun x => ¬ x ∈ X), ∑ y, (ind (x ∈ X ∧ y ∈ U) * f x y)
      * (P * ind (ζ s(x, y) = g τ s(x, y)) - 1) = 0 from sum_eq_zero fun x hx =>
        sum_eq_zero fun y _ => by rw [ind_false fun h => (mem_filter.mp hx).2 h.1]; ring, add_zero]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter_add_sum_filter_not univ (· ∈ U)]
    have a : univ.filter (· ∈ U) = U := by ext; simp
    rw [a, show ∑ y ∈ univ.filter (fun x => ¬ x ∈ U), (ind (x ∈ X ∧ y ∈ U) * f x y)
      * (P * ind (ζ s(x, y) = g τ s(x, y)) - 1) = 0 from
        sum_eq_zero fun y hy => by rw [ind_false fun h => (mem_filter.mp hy).2 h.2]; ring, add_zero]
    exact sum_congr rfl fun y hy => by rw [ind_true ⟨hx, hy⟩]; ring
  refine ⟨ζ, fun τ => ⟨fun X U σ Q β hβ => ?_, fun X U => ?_, fun X U => ?_⟩⟩
  · have := hζ (τ, 0, X, U, σ, Q, fun x i => ⟨β x i, Nat.lt_succ_of_le (hβ x i)⟩)
    simp only [h, ite_true, rect] at this
    exact this
  · have := hζ (τ, 1, X, U, fun _ => true, fun _ => ∅, fun _ _ => 0)
    simp only [h, rect] at this
    simpa using this
  · have := hζ (τ, 2, X, U, fun _ => true, fun _ => ∅, fun _ _ => 0)
    simp only [h, rect] at this
    simpa using this

end FoxLi
