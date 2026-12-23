import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! Weighted rectangle sums, a cut decomposition, and one-sided inheritance. -/

set_option linter.unusedSectionVars false

namespace FoxLi
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indicator of a proposition as a real number. -/
noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
lemma ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]

/-- The largest weighted rectangle sum of `F` against `u` and `v`. -/
noncomputable def D (F : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ⨆ p : Finset V × Finset V, ∑ x ∈ p.1, ∑ y ∈ p.2, F x y * u x * v y

lemma le_D (F : V → V → ℝ) (u v : V → ℝ) (A B : Finset V) :
    ∑ x ∈ A, ∑ y ∈ B, F x y * u x * v y ≤ D F u v :=
  le_ciSup (f := fun p : Finset V × Finset V => ∑ x ∈ p.1, ∑ y ∈ p.2, F x y * u x * v y)
    (Set.finite_range _).bddAbove (A, B)

lemma D_le {F : V → V → ℝ} {u v : V → ℝ} {c : ℝ}
    (h : ∀ A B : Finset V, ∑ x ∈ A, ∑ y ∈ B, F x y * u x * v y ≤ c) : D F u v ≤ c :=
  ciSup_le fun p => h p.1 p.2

lemma D_nonneg (F : V → V → ℝ) (u v : V → ℝ) : 0 ≤ D F u v := by
  simpa using le_D F u v ∅ ∅

lemma exists_D (F : V → V → ℝ) (u v : V → ℝ) :
    ∃ A B : Finset V, ∑ x ∈ A, ∑ y ∈ B, F x y * u x * v y = D F u v := by
  obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
    (f := fun p : Finset V × Finset V => ∑ x ∈ p.1, ∑ y ∈ p.2, F x y * u x * v y)
  exact ⟨p.1, p.2, hp⟩

/-- A linear form over a box is at most its value at a vertex of the box. -/
lemma linear_le_vertex (A : Finset V) (a h : V → ℝ) (α : ℝ)
    (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ α) :
    ∑ x ∈ A, a x * h x ≤ α * ∑ x ∈ A with 0 < h x, h x := by
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_right (h1 x) hx.le
  · exact mul_nonpos_of_nonneg_of_nonpos (h0 x) (not_lt.mp hx)

/-- A rectangle bound passes to weights bounded by `α` and `β`. -/
lemma bilinear_le {E : V → V → ℝ} {c α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ A B : Finset V, ∑ x ∈ A, ∑ y ∈ B, E x y ≤ c)
    {a b : V → ℝ} (a0 : ∀ x, 0 ≤ a x) (a1 : ∀ x, a x ≤ α)
    (b0 : ∀ x, 0 ≤ b x) (b1 : ∀ x, b x ≤ β) (A B : Finset V) :
    ∑ x ∈ A, ∑ y ∈ B, E x y * a x * b y ≤ α * β * c := by
  have e1 : ∑ x ∈ A, ∑ y ∈ B, E x y * a x * b y
      = ∑ x ∈ A, a x * ∑ y ∈ B, E x y * b y := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e1]
  refine (linear_le_vertex A a _ α a0 a1).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hα
  set A' := A.filter fun x => 0 < ∑ y ∈ B, E x y * b y
  have e2 : ∑ x ∈ A', ∑ y ∈ B, E x y * b y = ∑ y ∈ B, b y * ∑ x ∈ A', E x y := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e2]
  refine (linear_le_vertex B b _ β b0 b1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [sum_comm]
  exact h _ _

/-- A signed sum of `m` rectangles with common height `η`. -/
noncomputable def rects {m : ℕ} (η : ℝ) (σ : Fin m → Bool) (P Q : Fin m → Finset V)
    (x y : V) : ℝ :=
  ∑ t, (if σ t then η else -η) * ind (x ∈ P t) * ind (y ∈ Q t)

lemma rects_snoc {m : ℕ} (η : ℝ) (σ : Fin m → Bool) (P Q : Fin m → Finset V)
    (s : Bool) (A B : Finset V) (x y : V) :
    rects η (Fin.snoc σ s : Fin (m+1) → Bool) (Fin.snoc P A : Fin (m+1) → Finset V)
      (Fin.snoc Q B : Fin (m+1) → Finset V) x y
      = rects η σ P Q x y + (if s then η else -η) * ind (x ∈ A) * ind (y ∈ B) := by
  simp [rects, Fin.sum_univ_castSucc]

lemma sum_ind_rect (f : V → V → ℝ) (A B : Finset V) :
    ∑ x, ∑ y, f x y * (ind (x ∈ A) * ind (y ∈ B)) = ∑ x ∈ A, ∑ y ∈ B, f x y := by
  classical
  have : ∀ x, ∑ y, f x y * (ind (x ∈ A) * ind (y ∈ B))
      = if x ∈ A then ∑ y ∈ B, f x y else 0 := by
    intro x
    by_cases hx : x ∈ A
    · simp [ind, hx, Finset.sum_ite_mem]
    · simp [ind, hx]
  simp [this, Finset.sum_ite_mem]

/-- One step of the cut decomposition lowers the energy by `η² N²`. -/
lemma energy_step {F G : V → V → ℝ} {η : ℝ} (hη : 0 ≤ η) (s : Bool) (A B : Finset V)
    (h : η * (Fintype.card V : ℝ)^2 ≤ (if s then 1 else -1) * ∑ x ∈ A, ∑ y ∈ B, (F x y - G x y)) :
    ∑ x, ∑ y, (F x y - (G x y + (if s then η else -η) * ind (x ∈ A) * ind (y ∈ B)))^2
      ≤ ∑ x, ∑ y, (F x y - G x y)^2 - η^2 * (Fintype.card V : ℝ)^2 := by
  set e : ℝ := if s then 1 else -1 with he
  have hs : (if s then η else -η) = e * η := by cases s <;> simp [he]
  have he2 : e^2 = 1 := by cases s <;> simp [he]
  have expand : ∀ x y, (F x y - (G x y + (if s then η else -η) * ind (x ∈ A) * ind (y ∈ B)))^2
      = (F x y - G x y)^2 - 2 * η * e * ((F x y - G x y) * (ind (x ∈ A) * ind (y ∈ B)))
        + η^2 * (1 * (ind (x ∈ A) * ind (y ∈ B))) := by
    intro x y
    have i1 : ind (x ∈ A) ^ 2 = ind (x ∈ A) := by unfold ind; split <;> norm_num
    have i2 : ind (y ∈ B) ^ 2 = ind (y ∈ B) := by unfold ind; split <;> norm_num
    rw [hs]
    linear_combination (η^2 * ind (x ∈ A)^2 * ind (y ∈ B)^2) * he2
      + η^2 * ind (y ∈ B)^2 * i1 + η^2 * ind (x ∈ A) * i2
  simp_rw [expand, sum_add_distrib, sum_sub_distrib]
  have p1 : ∑ x, ∑ y, 2 * η * e * ((F x y - G x y) * (ind (x ∈ A) * ind (y ∈ B)))
      = 2 * η * e * ∑ x ∈ A, ∑ y ∈ B, (F x y - G x y) := by
    rw [← sum_ind_rect (fun x y => F x y - G x y)]; simp_rw [mul_sum]
  have p2 : ∑ x, ∑ y, η^2 * ((1:ℝ) * (ind (x ∈ A) * ind (y ∈ B)))
      = η^2 * ∑ x ∈ A, ∑ y ∈ B, (1:ℝ) := by
    rw [← sum_ind_rect (fun _ _ => (1:ℝ))]; simp_rw [mul_sum]
  rw [p1, p2]
  have card : ∑ x ∈ A, ∑ y ∈ B, (1:ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have a : (A.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ A
    have b : (B.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ B
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card]
  nlinarith [mul_le_mul_of_nonneg_left h hη, mul_le_mul_of_nonneg_left card (sq_nonneg η)]

/-- Every matrix with entries in `[-1,1]` is close on all rectangles to a signed sum of
`m` rectangles of height `η`, once `m η² ≥ 1`. -/
theorem cut_decomposition [Nonempty V] (F : V → V → ℝ) (hF : ∀ x y, |F x y| ≤ 1) {η : ℝ}
    (hη : 0 < η) {m : ℕ} (hm : 1 < m * η^2) :
    ∃ (σ : Fin m → Bool) (P Q : Fin m → Finset V), ∀ A B : Finset V,
      |∑ x ∈ A, ∑ y ∈ B, (F x y - rects η σ P Q x y)| ≤ η * (Fintype.card V : ℝ)^2 := by
  classical
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN : 0 < N := by simp [N, Fintype.card_pos]
  by_contra hcon
  push Not at hcon
  -- after `k` steps the energy has dropped by `k η² N²`
  have key : ∀ k ≤ m, ∃ (σ : Fin k → Bool) (P Q : Fin k → Finset V),
      ∑ x, ∑ y, (F x y - rects η σ P Q x y)^2 ≤ N^2 - k * (η^2 * N^2) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      have : ∀ x y, (F x y - rects η Fin.elim0 (Fin.elim0 : Fin 0 → Finset V) Fin.elim0 x y)^2 ≤ 1 := by
        intro x y
        simp only [rects, univ_eq_empty, sum_empty, sub_zero]
        exact (sq_le_one_iff_abs_le_one _).mpr (hF x y)
      calc _ ≤ ∑ _x : V, ∑ _y : V, (1:ℝ) := sum_le_sum fun x _ => sum_le_sum fun y _ => this x y
        _ = N^2 - (0:ℕ) * (η^2 * N^2) := by simp [N]; ring
    | succ k ih =>
      intro hk
      obtain ⟨σ, P, Q, h⟩ := ih (by omega)
      -- pad with empty rectangles to use the failure hypothesis
      obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by omega⟩
      obtain ⟨A, B, hAB⟩ := hcon (Fin.append σ fun _ => true) (Fin.append P fun _ => ∅)
        (Fin.append Q fun _ => ∅)
      have pad : ∀ x y, rects η (Fin.append σ fun _ : Fin r => true) (Fin.append P fun _ => ∅)
          (Fin.append Q fun _ => ∅) x y = rects η σ P Q x y := by
        intro x y
        simp [rects, Fin.sum_univ_add, ind]
      simp_rw [pad] at hAB
      set S := ∑ x ∈ A, ∑ y ∈ B, (F x y - rects η σ P Q x y)
      let s : Bool := decide (0 ≤ S)
      have hS : η * N^2 ≤ (if s then 1 else -1) * S := by
        by_cases h0 : 0 ≤ S
        · simp only [s, h0, decide_true, ite_true, one_mul]; rw [abs_of_nonneg h0] at hAB; exact hAB.le
        · simp only [s, h0, decide_false]
          rw [abs_of_neg (not_le.mp h0)] at hAB
          simp; linarith
      have := energy_step hη.le s A B hS
      refine ⟨Fin.snoc σ s, Fin.snoc P A, Fin.snoc Q B, ?_⟩
      simp_rw [rects_snoc]
      refine this.trans ?_
      push_cast
      linarith
  obtain ⟨σ, P, Q, h⟩ := key m le_rfl
  have h0 : 0 ≤ ∑ x, ∑ y, (F x y - rects η σ P Q x y)^2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
  nlinarith [mul_pos hN hN]

end FoxLi
