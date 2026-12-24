import PCD.Rings

/-! # The matrix of the right ring -/

namespace PCD

open Finset

lemma stepsR_bound (t : ℕ) (nb : List ℕ) (h : stepsR[t]? = some nb) : ∀ i ∈ nb, i < 4 + t := by
  have ht : t < 8 := by
    by_contra hh
    rw [List.getElem?_eq_none (by simp [stepsR]; omega)] at h
    exact absurd h (by simp)
  interval_cases t <;> simp only [stepsR, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h <;> subst h <;> decide

lemma LR_check {q : ℕ} (r : Fin 4 → Fin q) (k : Fin 8 → Fin q) :
    ((LayOK LR (Sum.elim r k ∘ eR.symm) ∧ Cyc ((Sum.elim r k ∘ eR.symm) ∘ Sum.inl)) ↔
      (Cyc r ∧ chk stepsR [r 3, r 2, r 1, r 0]
        [k 0, k 1, k 2, k 3, k 4, k 5, k 6, k 7])) := by
  -- values of the colouring at the twelve vertices
  have o0 : (Sum.elim r k ∘ eR.symm) (.inl 0) = k 2 := rfl
  have o1 : (Sum.elim r k ∘ eR.symm) (.inl 1) = k 0 := rfl
  have o2 : (Sum.elim r k ∘ eR.symm) (.inl 2) = r 1 := rfl
  have o3 : (Sum.elim r k ∘ eR.symm) (.inl 3) = k 1 := rfl
  have n0 : (Sum.elim r k ∘ eR.symm) (.inr 0) = k 3 := rfl
  have n1 : (Sum.elim r k ∘ eR.symm) (.inr 1) = k 4 := rfl
  have n2 : (Sum.elim r k ∘ eR.symm) (.inr 2) = r 2 := rfl
  have n3 : (Sum.elim r k ∘ eR.symm) (.inr 3) = r 0 := rfl
  have n4 : (Sum.elim r k ∘ eR.symm) (.inr 4) = k 5 := rfl
  have n5 : (Sum.elim r k ∘ eR.symm) (.inr 5) = k 6 := rfl
  have n6 : (Sum.elim r k ∘ eR.symm) (.inr 6) = k 7 := rfl
  have n7 : (Sum.elim r k ∘ eR.symm) (.inr 7) = r 3 := rfl
  have hlay : LayOK LR (Sum.elim r k ∘ eR.symm) ↔
      (k 2 ≠ k 3 ∧ k 2 ≠ k 4 ∧ k 0 ≠ k 4 ∧ k 0 ≠ r 0 ∧ r 1 ≠ r 2 ∧ r 1 ≠ r 0 ∧ k 1 ≠ k 3 ∧
        k 1 ≠ r 2) ∧
      (k 3 ≠ k 4 ∧ k 3 ≠ r 2 ∧ k 3 ≠ k 5 ∧ k 3 ≠ k 7 ∧ k 4 ≠ r 0 ∧ k 4 ≠ k 6 ∧ k 4 ≠ k 7 ∧
        r 2 ≠ k 5 ∧ r 2 ≠ r 3 ∧ r 0 ≠ k 6 ∧ r 0 ≠ r 3 ∧ k 5 ≠ k 6 ∧ k 5 ≠ k 7 ∧ k 5 ≠ r 3 ∧
        k 6 ≠ k 7 ∧ k 6 ≠ r 3) := by
    have a1 : (∀ i j, LR.eo i j = true → (Sum.elim r k ∘ eR.symm) (.inl i) ≠
        (Sum.elim r k ∘ eR.symm) (.inr j)) ↔ ∀ e ∈ ([(0, 0), (0, 1), (1, 1), (1, 3), (2, 2), (2, 3),
        (3, 0), (3, 2)] : List (Fin 4 × Fin 8)), (Sum.elim r k ∘ eR.symm) (.inl e.1) ≠
        (Sum.elim r k ∘ eR.symm) (.inr e.2) :=
      ⟨fun h e he => h e.1 e.2 (decide_eq_true he), fun h i j hij => h (i, j) (of_decide_eq_true hij)⟩
    have a2 : (∀ j j', LR.en j j' = true → j ≠ j' → (Sum.elim r k ∘ eR.symm) (.inr j) ≠
        (Sum.elim r k ∘ eR.symm) (.inr j')) ↔ ∀ e ∈ ([(0, 1), (0, 2), (0, 4), (0, 6), (1, 3), (1, 5),
        (1, 6), (2, 4), (2, 7), (3, 5), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)] :
        List (Fin 8 × Fin 8)), (Sum.elim r k ∘ eR.symm) (.inr e.1) ≠
        (Sum.elim r k ∘ eR.symm) (.inr e.2) := by
      constructor
      · intro h e he
        refine h e.1 e.2 (decide_eq_true he) ?_
        revert e; decide
      · exact fun h i j hij _ => h (i, j) (of_decide_eq_true hij)
    unfold LayOK
    rw [a1, a2]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      o0, o1, o2, o3, n0, n1, n2, n3, n4, n5, n6, n7]
  have hcyc : Cyc ((Sum.elim r k ∘ eR.symm) ∘ Sum.inl) ↔
      (k 2 ≠ k 0 ∧ k 0 ≠ r 1 ∧ r 1 ≠ k 1 ∧ k 1 ≠ k 2) := Iff.rfl
  have hchk : chk stepsR [r 3, r 2, r 1, r 0] [k 0, k 1, k 2, k 3, k 4, k 5, k 6, k 7] ↔
      (r 0 ≠ k 0 ∧ r 1 ≠ k 0) ∧ (r 1 ≠ k 1 ∧ r 2 ≠ k 1) ∧ (k 0 ≠ k 2 ∧ k 1 ≠ k 2) ∧
      (r 2 ≠ k 3 ∧ k 1 ≠ k 3 ∧ k 2 ≠ k 3) ∧ (r 0 ≠ k 4 ∧ k 0 ≠ k 4 ∧ k 2 ≠ k 4 ∧ k 3 ≠ k 4) ∧
      (r 2 ≠ k 5 ∧ r 3 ≠ k 5 ∧ k 3 ≠ k 5) ∧ (r 0 ≠ k 6 ∧ r 3 ≠ k 6 ∧ k 4 ≠ k 6 ∧ k 5 ≠ k 6) ∧
      (k 3 ≠ k 7 ∧ k 4 ≠ k 7 ∧ k 5 ≠ k 7 ∧ k 6 ≠ k 7) := by
    simp only [chk, stepsR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
  rw [hlay, hcyc, hchk]
  unfold Cyc
  constructor
  · rintro ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
      b14, b15, b16⟩, c1, c2, c3, c4⟩
    exact ⟨⟨a6.symm, a5, b9, b11.symm⟩, ⟨a4.symm, c2.symm⟩, ⟨c3, a8.symm⟩, ⟨c1.symm, c4⟩,
      ⟨b2.symm, a7, a1⟩, ⟨b5.symm, a3, a2, b1⟩, ⟨b8, b14.symm, b3⟩, ⟨b10, b16.symm, b6, b12⟩,
      b4, b7, b13, b15⟩
  · rintro ⟨⟨d1, d2, d3, d4⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨h1, h2, h3⟩, ⟨i1, i2, i3, i4⟩,
      ⟨j1, j2, j3⟩, ⟨l1, l2, l3, l4⟩, m1, m2, m3, m4⟩
    exact ⟨⟨⟨h3, i3, i2, e1.symm, d2, d1.symm, h2, f2.symm⟩, i4, h1.symm, j3, m1, i1.symm, l3, m2,
      j1, d3, l1, d4.symm, l4, m3, j2.symm, m4, l2.symm⟩, g1.symm, e2.symm, f1, g2⟩

theorem LR_matrix (q : ℕ) : LayerMatrix LR nR q (MR (q : ℤ)) := by
  refine layerMatrix_of_table eR (by decide) stepsR rfl stepsR_bound 5 7 10 6 q ?_ _ ?_
  · intro ρ' κ
    refine ⟨?_, ?_⟩
    · exact LR_check ρ' κ
    · intro h
      match h with
      | 0 => rfl
      | 1 =>
        have e : (List.ofFn κ).reverse ++ [ρ' 3, ρ' 2, ρ' 1, ρ' 0]
            = [κ (7 : Fin 8), κ (6 : Fin 8), κ (5 : Fin 8), κ (4 : Fin 8), κ (3 : Fin 8),
              κ (2 : Fin 8), κ (1 : Fin 8), κ (0 : Fin 8), ρ' 3, ρ' 2, ρ' 1, ρ' 0] := rfl
        simp only [wS, e, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
        rfl
      | 2 =>
        have e : (List.ofFn κ).reverse ++ [ρ' 3, ρ' 2, ρ' 1, ρ' 0]
            = [κ (7 : Fin 8), κ (6 : Fin 8), κ (5 : Fin 8), κ (4 : Fin 8), κ (3 : Fin 8),
              κ (2 : Fin 8), κ (1 : Fin 8), κ (0 : Fin 8), ρ' 3, ρ' 2, ρ' 1, ρ' 0] := rfl
        simp only [wS, e, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
        rfl
  · intro p h
    rw [← ev_cntT h (wT 4 6 9 5) (wB 5 7 10 6 h) (fun j idx => wB_cons 4 6 9 5 h j idx) q stepsR
      (by simp [stepsR]), tabR_eq]
    fin_cases p <;> fin_cases h <;>
      simp [pat, tabR, pr, ev, MR, patBas, Fin.sum_univ_three] <;> ring

end PCD
