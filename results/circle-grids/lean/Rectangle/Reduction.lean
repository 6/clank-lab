import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The box sides a and b are available to the centres after removing a radius
from each edge. In these coordinates the diameter is one. -/
namespace Rectangle

structure Box (n : ℕ) (a b : ℝ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  hx : ∀ i, 0 ≤ x i ∧ x i ≤ a
  hy : ∀ i, 0 ≤ y i ∧ y i ≤ b
  sep : ∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2

def Claim (n : ℕ) : Prop :=
  ∀ (r W H : ℝ) (x y : Fin n → ℝ), 0 < r →
    (∀ i, r ≤ x i ∧ x i ≤ W - r) →
    (∀ i, r ≤ y i ∧ y i ≤ H - r) →
    (∀ i j, i ≠ j → (2*r)^2 ≤ (x i - x j)^2 + (y i - y j)^2) →
    (n : ℝ) * (2*r)^2 ≤ W * H

def Normal (n : ℕ) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Box n a b → (n : ℝ) ≤ (1+a)*(1+b)

theorem normalize {n : ℕ} (hn : 0 < n) (h : Normal n) : Claim n := by
  intro r W H x y hr hx hy hs
  have hd : 0 < 2*r := by positivity
  let a := W / (2*r) - 1
  let b := H / (2*r) - 1
  let u (i : Fin n) := (x i - r) / (2*r)
  let v (i : Fin n) := (y i - r) / (2*r)
  have hu (i) : 0 ≤ u i ∧ u i ≤ a := by
    unfold u a
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hx i).1) hd.le
    · field_simp
      linarith [(hx i).2]
  have hv (i) : 0 ≤ v i ∧ v i ≤ b := by
    unfold v b
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hy i).1) hd.le
    · field_simp
      linarith [(hy i).2]
  have sep (i j) (e : i ≠ j) : 1 ≤ (u i - u j)^2 + (v i - v j)^2 := by
    unfold u v
    rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity), one_mul]
    exact hs i j e
  have ha := (hu ⟨0, hn⟩).1.trans (hu ⟨0, hn⟩).2
  have hb := (hv ⟨0, hn⟩).1.trans (hv ⟨0, hn⟩).2
  have z : (n : ℝ) ≤ (1+a)*(1+b) := by
    rcases le_total a b with hab|hba
    · exact h ha hab ⟨u,v,hu,hv,sep⟩
    · rw [mul_comm]
      exact h hb hba ⟨v,u,hv,hu,fun i j e => by rw [add_comm]; exact sep i j e⟩
  unfold a b at z
  rw [add_sub_cancel, add_sub_cancel, div_mul_div_comm, ← sq] at z
  exact (le_div_iff₀ (by positivity)).mp z

def Region (n : ℕ) (l u : ℝ) : Prop :=
  ∀ {a b : ℝ}, l ≤ a → a ≤ u → a ≤ b → Box n a b → (n : ℝ) ≤ (1+a)*(1+b)

structure Inputs : Prop where
  thin : Region 9 0 0.88
  transition : Region 9 0.88 0.91
  fiveRows : Region 9 0.91 1.04
  middle : Region 9 1.04 1.54
  square : Region 9 1.54 2

theorem main_of_inputs (h : Inputs) : Claim 9 := by
  apply normalize (by decide)
  intro a b ha hab p
  rcases le_total a 0.88 with h1 | h1
  · exact h.thin ha h1 hab p
  rcases le_total a 0.91 with h2 | h2
  · exact h.transition h1 h2 hab p
  rcases le_total a 1.04 with h3 | h3
  · exact h.fiveRows h2 h3 hab p
  rcases le_total a 1.54 with h4 | h4
  · exact h.middle h3 h4 hab p
  rcases le_total a 2 with h5 | h5
  · exact h.square h4 h5 hab p
  norm_num
  nlinarith [(show 2 ≤ b from h5.trans hab)]

end Rectangle
