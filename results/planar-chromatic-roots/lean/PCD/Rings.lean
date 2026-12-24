import PCD.RightTable

/-! # The two rings -/

namespace PCD

open Finset

/-- Below `τ + 2`: one new vertex, joined to rim vertices `3, 0, 1`. -/
def LL : Layer 1 where
  eo i _ := i = 0 || i = 1 || i = 3
  en _ _ := false
  rimPos := ![(1, 0), (0, 3), (-9, 0), (0, -27)]
  pos := ![(81, 0)]
  sides := [(3, 1, 3), (-1, 3, 9), (-3, -1, 27), (27, -1, 27)]

def nL : Fin 4 → Fin 4 ⊕ Fin 1 := ![.inl 1, .inl 2, .inl 3, .inr 0]

/-- Above `τ + 2`: eight new vertices. New vertex `j` is vertex `j + 4` of the text. -/
def LR : Layer 8 where
  eo i j := (i, j) ∈ ([(0, 0), (0, 1), (1, 1), (1, 3), (2, 2), (2, 3), (3, 0), (3, 2)] :
    List (Fin 4 × Fin 8))
  en i j := (i, j) ∈ ([(0, 1), (0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6), (2, 4), (2, 7), (3, 5),
    (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)] : List (Fin 8 × Fin 8))
  rimPos := ![(2, 0), (0, 1), (-3, 0), (-1, -3)]
  pos := ![(2, -4), (3, 0), (0, -9), (0, 6), (1, -8), (6, -1), (2, -5), (9, -3)]
  sides := [(1, 2, 2), (-1, 3, 3), (-3, -2, 9), (1, -1, 2)]

def nR : Fin 4 → Fin 4 ⊕ Fin 8 := ![.inr 3, .inl 2, .inr 2, .inr 7]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem LL_good : LL.Good where
  out := by decide +kernel
  inj := by decide +kernel
  sepo := by decide +kernel
  sepn := by decide +kernel
  off := by decide +kernel
  apart := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem LR_good : LR.Good where
  out := by decide +kernel
  inj := by decide +kernel
  sepo := by decide +kernel
  sepn := by decide +kernel
  off := by decide +kernel
  apart := by decide +kernel

theorem LL_closing : Closing LL nL where
  rim := by decide +kernel
  new := by decide +kernel
  old := by
    intro x y h
    simp only [LL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at h ⊢
    push_cast at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem LR_closing : Closing LR nR where
  rim := by decide +kernel
  new := by decide +kernel
  old := by
    intro x y h
    simp only [LR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at h ⊢
    push_cast at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The new rim first, then the old vertex 0. -/
def eL : Fin 4 ⊕ Fin 1 ≃ Fin 4 ⊕ Fin 1 where
  toFun := Sum.elim nL fun _ => .inl 0
  invFun := Sum.elim ![.inr 0, .inl 0, .inl 1, .inl 2] fun _ => .inl 3
  left_inv := by decide
  right_inv := by decide

/-- The new rim first, then the vertices 1, 3, 0, 4, 5, 8, 9, 10 of the text. -/
def eR : Fin 4 ⊕ Fin 8 ≃ Fin 4 ⊕ Fin 8 where
  toFun := Sum.elim nR ![.inl 1, .inl 3, .inl 0, .inr 0, .inr 1, .inr 4, .inr 5, .inr 6]
  invFun := Sum.elim ![.inr 2, .inr 0, .inl 1, .inr 1]
    ![.inr 3, .inr 4, .inl 2, .inl 0, .inr 5, .inr 6, .inr 7, .inl 3]
  left_inv := by decide
  right_inv := by decide

variable {R : Type*} [CommRing R]

/-- Matrix of the left ring. -/
def ML (x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![x - 3, 1, 0; 1, 0, x - 2; 0, -1, 0]

/-- Matrix of the right ring. -/
def MR (x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![(x - 3) * (x^7 - 21*x^6 + 197*x^5 - 1077*x^4 + 3725*x^3 - 8177*x^2 + 10548*x - 6140),
      (x - 4) * (x - 3)^3 * (x^3 - 9*x^2 + 33*x - 48),
      (x - 3)^2 * (x^5 - 16*x^4 + 108*x^3 - 389*x^2 + 750*x - 614);
    -(x - 3) * (2*x^5 - 39*x^4 + 299*x^3 - 1149*x^2 + 2232*x - 1756),
      -2 * (x - 3)^3 * (x^2 - 9*x + 19),
      (x - 3)^2 * (x^4 - 15*x^3 + 91*x^2 - 254*x + 268);
    2 * (x - 4)^2 * (x - 3) * (x^2 - 9*x + 19),
      -2 * (x - 3)^3 * (x^2 - 9*x + 19),
      2 * (x - 3)^2 * (x^2 - 9*x + 19)]

theorem LL_matrix (q : ℕ) : LayerMatrix LL nL q (ML (q : ℤ)) := by
  refine layerMatrix_of_table eL (by decide) [[3, 1, 0]] rfl ?_ 0 4 3 2 q ?_ _ ?_
  · intro t nb h i hi
    rcases t with _ | t
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp at hi; omega
    · simp at h
  · intro ρ' κ
    refine ⟨?_, ?_⟩
    · simp only [LayOK, LL, Cyc, chk, List.ofFn_succ, List.ofFn_zero, Function.comp, eL]
      simp [Fin.forall_fin_succ, nL]
      constructor <;> intro h <;> simp_all [eq_comm]
    · intro h
      fin_cases h <;> simp [bas, wS, eL, List.ofFn_succ]
  · intro p h
    fin_cases p <;> fin_cases h <;>
      simp [pat, cnt, lsum, ladd, wB, ev, ML, patBas, Fin.sum_univ_three] <;> ring

end PCD
