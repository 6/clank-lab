import Core
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

open Finset
namespace Club

variable {V : Type}

/-- Give each site the same number of fixed players with zero incident weights. -/
def paddedNet (n : ℕ) (w : Net V) : Net (V ⊕ (Fin 3 × Fin n))
  | .inl i, .inl j => w i j
  | _, _ => 0

def paddedState (n : ℕ) (p : V → Fin 3) : V ⊕ (Fin 3 × Fin n) → Fin 3
  | .inl i => p i
  | .inr f => f.1

theorem paddedNet_undir (n : ℕ) {w : Net V} (hw : Undir w) :
    Undir (paddedNet n w) := by
  constructor
  · rintro (i | f)
    · exact hw.1 i
    · rfl
  · rintro (i | f) (j | g)
    · exact hw.2 i j
    · rfl
    · rfl
    · rfl

theorem paddedNet_nonneg (n : ℕ) {w : Net V} (hw : Nonneg w) :
    Nonneg (paddedNet n w) := by
  rintro (i | f) (j | g)
  · exact hw i j
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

variable [Fintype V]

private theorem padded_block (n : ℕ) (p : V → Fin 3) (l : Fin 3) :
    block (paddedState n p) l =
      (block p l).disjSum ({l} ×ˢ (univ : Finset (Fin n))) := by
  ext x
  rw [block, mem_filter]
  simp only [mem_univ, true_and]
  cases x with
  | inl i =>
    simp only [block, mem_filter, mem_univ, true_and, inl_mem_disjSum, paddedState]
  | inr f =>
    simp only [inr_mem_disjSum, paddedState, mem_product, mem_singleton, mem_univ, and_true]

private theorem padded_pay_inl (n : ℕ) (a : Scale) (w : Net V) (p : V → Fin 3) (i : V) :
    pay a (paddedNet n w) (paddedState n p) (.inl i) =
      pay (fun s => a (n+s)) w p i := by
  simp [pay, util, paddedState, padded_block, Finset.card_disjSum, Finset.sum_disjSum,
    paddedNet, Nat.add_comm]

private theorem padded_pay_inr (n : ℕ) (a : Scale) (w : Net V) (p : V → Fin 3)
    (f : Fin 3 × Fin n) :
    pay a (paddedNet n w) (paddedState n p) (.inr f) = 0 := by
  simp [pay, util, paddedState, paddedNet]

theorem padded_step (n : ℕ) {a : Scale} {w : Net V} {p q : V → Fin 3}
    (h : Step (fun s => a (n+s)) w p q) :
    Step a (paddedNet n w) (paddedState n p) (paddedState n q) := by
  obtain ⟨i, hlabel, hsame, hgain, hconsent⟩ := h
  refine ⟨.inl i, hlabel, ?_, ?_, ?_⟩
  · rintro (j | f) hj
    · exact hsame j (fun e => hj (congrArg Sum.inl e))
    · rfl
  · simpa only [padded_pay_inl] using hgain
  · rintro (j | f) hj
    · simpa only [padded_pay_inl] using hconsent j hj
    · simp only [padded_pay_inr, le_rfl]

end Club
