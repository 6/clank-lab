-- The finite arithmetic behind the inequalities at a vertex of type `E`.
import Mathlib
import SubcubicPacking.Exchange

namespace SubcubicPacking.Bits
open Exchange (bit)
set_option linter.all false

theorem bit_dec (p : Prop) [Decidable p] : bit p = if p then 1 else 0 := by
  by_cases q : p <;> simp [bit,q]

def dbit (p : Prop) [Decidable p] : Int := if p then 1 else 0
def at' (c k : Fin 6) : Int := if c = k then 1 else 0

def EDec (q t l A B q' t' l' A' B' n M : Int) : Prop :=
    (t + t' ≤ 1 ∧ (t = 1 → q' + l' ≥ 1 → n = 0) ∧ (q + t = 1 → A' = 1 → n = 0) ∧
      (B = 1 → q' + t' + B' = 0) ∧ (B = 1 → A' + l' ≥ 1 → n = 0)) →
    (t' + t ≤ 1 ∧ (t' = 1 → q + l ≥ 1 → n = 0) ∧ (q' + t' = 1 → A = 1 → n = 0) ∧
      (B' = 1 → q + t + B = 0) ∧ (B' = 1 → A + l ≥ 1 → n = 0)) →
    (M = 0 ∨ (M = 1 ∧ n = 1)) →
    (    (q+q') + (t+t') + (l+l') + (0+A+A') + (0+B+B') ≤ 2 ∧
    (M+0+0) + (q+q') + (t+t') ≤ 1 + dbit (n = 1) * ((q+q') + (t+t')) + dbit (q+q' = 2 ∧ n = 0) + dbit (q+q' = 1 ∧ t+t' = 1) ∧
    2*(0+B+B') + (M+0+0) + 2*((q+q')+(t+t')) + (l+l') + (0+A+A') ≤
      3 + 2 * dbit (q+q' = 2 ∧ n = 1) + dbit (q+q' = 1 ∧ l+l' = 1 ∧ n = 1) + dbit (q+q' = 2 ∧ n = 0) + dbit (q+q' = 1 ∧ t+t' = 1) ∧
    (0+B+B') + (q+q') + (t+t') ≤ 1 + dbit (q+q' = 2 ∧ n = 0) + dbit (q+q' = 2 ∧ n = 1) + dbit (q+q' = 1 ∧ t+t' = 1) ∧
    2 * dbit (q+q' = 2 ∧ n = 1) + dbit (q+q' = 1 ∧ l+l' = 1 ∧ n = 1) ≤ dbit (n = 1) * ((q+q') + (t+t')))
instance (q t l A B q' t' l' A' B' n M : Int) : Decidable (EDec q t l A B q' t' l' A' B' n M) := by
  unfold EDec; infer_instance

theorem eDec : ∀ c c' : Fin 6, ∀ n M : Fin 2,
    EDec (at' c 1) (at' c 2) (at' c 3) (at' c 4) (at' c 5) (at' c' 1) (at' c' 2) (at' c' 3) (at' c' 4) (at' c' 5)
      (if n = 1 then 1 else 0) (if M = 1 then 1 else 0) := by
  decide +kernel

theorem codes {q t l A B : Int} (h : (q = 0 ∨ q = 1) ∧ (t = 0 ∨ t = 1) ∧ (l = 0 ∨ l = 1) ∧ (A = 0 ∨ A = 1) ∧
      (B = 0 ∨ B = 1) ∧ q+t+l+A+B ≤ 1) :
    ∃ c : Fin 6, q = at' c 1 ∧ t = at' c 2 ∧ l = at' c 3 ∧ A = at' c 4 ∧ B = at' c 5 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> rcases h4 with rfl|rfl <;>
    rcases h5 with rfl|rfl <;> first
    | exact absurd h6 (by decide)
    | exact ⟨0,rfl,rfl,rfl,rfl,rfl⟩
    | exact ⟨1,rfl,rfl,rfl,rfl,rfl⟩
    | exact ⟨2,rfl,rfl,rfl,rfl,rfl⟩
    | exact ⟨3,rfl,rfl,rfl,rfl,rfl⟩
    | exact ⟨4,rfl,rfl,rfl,rfl,rfl⟩
    | exact ⟨5,rfl,rfl,rfl,rfl,rfl⟩

theorem eNum {q q' t t' l l' A A' B B' M n : Int} (np : n = 0 ∨ n = 1)
    (k : (q = 0 ∨ q = 1) ∧ (t = 0 ∨ t = 1) ∧ (l = 0 ∨ l = 1) ∧ (A = 0 ∨ A = 1) ∧ (B = 0 ∨ B = 1) ∧ q+t+l+A+B ≤ 1)
    (k' : (q' = 0 ∨ q' = 1) ∧ (t' = 0 ∨ t' = 1) ∧ (l' = 0 ∨ l' = 1) ∧ (A' = 0 ∨ A' = 1) ∧ (B' = 0 ∨ B' = 1) ∧
      q'+t'+l'+A'+B' ≤ 1)
    (p : t + t' ≤ 1 ∧ (t = 1 → q' + l' ≥ 1 → n = 0) ∧ (q + t = 1 → A' = 1 → n = 0) ∧
      (B = 1 → q' + t' + B' = 0) ∧ (B = 1 → A' + l' ≥ 1 → n = 0))
    (p' : t' + t ≤ 1 ∧ (t' = 1 → q + l ≥ 1 → n = 0) ∧ (q' + t' = 1 → A = 1 → n = 0) ∧
      (B' = 1 → q + t + B = 0) ∧ (B' = 1 → A + l ≥ 1 → n = 0))
    (mate : M = 0 ∨ (M = 1 ∧ n = 1)) :
    (q+q') + (t+t') + (l+l') + (0+A+A') + (0+B+B') ≤ 2 ∧
    (M+0+0) + (q+q') + (t+t') ≤ 1 + bit (n = 1) * ((q+q') + (t+t')) + bit (q+q' = 2 ∧ n = 0) + bit (q+q' = 1 ∧ t+t' = 1) ∧
    2*(0+B+B') + (M+0+0) + 2*((q+q')+(t+t')) + (l+l') + (0+A+A') ≤
      3 + 2 * bit (q+q' = 2 ∧ n = 1) + bit (q+q' = 1 ∧ l+l' = 1 ∧ n = 1) + bit (q+q' = 2 ∧ n = 0) + bit (q+q' = 1 ∧ t+t' = 1) ∧
    (0+B+B') + (q+q') + (t+t') ≤ 1 + bit (q+q' = 2 ∧ n = 0) + bit (q+q' = 2 ∧ n = 1) + bit (q+q' = 1 ∧ t+t' = 1) ∧
    2 * bit (q+q' = 2 ∧ n = 1) + bit (q+q' = 1 ∧ l+l' = 1 ∧ n = 1) ≤ bit (n = 1) * ((q+q') + (t+t')) := by
  obtain ⟨c,rfl,rfl,rfl,rfl,rfl⟩ := codes k
  obtain ⟨c',rfl,rfl,rfl,rfl,rfl⟩ := codes k'
  obtain ⟨a,rfl⟩ : ∃ a : Fin 2, n = if a = 1 then 1 else 0 := np.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
  obtain ⟨b,rfl⟩ : ∃ b : Fin 2, M = if b = 1 then 1 else 0 := mate.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e.1⟩)
  simp only [Exchange.bit]
  have q := eDec c c' a b p p' mate
  simp only [dbit] at q
  convert q

end SubcubicPacking.Bits
