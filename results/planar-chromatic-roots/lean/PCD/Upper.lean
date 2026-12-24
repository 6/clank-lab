import PCD.Tower

/-! # The interval from 3.622 to 4: a strip of circumference 4 with a special inner cap -/

namespace PCD

open Finset Matrix

variable {m : ℕ}

/-- The new rim, turned back by a quarter and shrunk by 3, is the rim `r'` of the next layer. -/
structure Closing2 (L : Layer m) (nr : Fin 4 → Fin 4 ⊕ Fin m) (r' : Fin 4 → ℤ × ℤ)
    (sides' : List (ℤ × ℤ × ℤ)) : Prop where
  rim : ∀ i, L.pt (nr i) = (-3 * (r' i).2, 3 * (r' i).1)
  new : ∀ j, ∀ s ∈ sides', s.1 * (L.pos j).2 - s.2.1 * (L.pos j).1 ≤ 3 * s.2.2
  old : ∀ x y : ℝ, (∀ s ∈ L.sides, (s.1 * x + s.2.1 * y : ℝ) ≤ s.2.2) →
    ∀ s ∈ sides', (s.1 * y - s.2.1 * x : ℝ) ≤ 3 * s.2.2

theorem step_drawn2 {K : Cfg} {L : Layer m} {nr : Fin 4 → Fin 4 ⊕ Fin m} (hL : L.Good)
    {r' : Fin 4 → ℤ × ℤ} {sides' : List (ℤ × ℤ × ℤ)}
    (hc : Closing2 L nr r' sides') {p : K.V → Plane} (h : Drawn K p L.rimPos L.sides) :
    Drawn (K.step L nr) (fun v => shrink (gp L p v)) r' sides' := by
  refine ⟨(glue_straight hL h).shrink, ?_, ?_⟩
  · intro i
    change shrink (gp L p (K.emb (nr i))) = _
    rw [gp_emb h, hc.rim]
    simp only [shrink, toP, LinearMap.coe_mk, AddHom.coe_mk]
    push_cast
    ext <;> simp
  · rintro (v | j) s hs
    · have := hc.old (p v).1 (p v).2 (fun s hs => h.hull v s hs) s hs
      change (s.1 : ℝ) * ((p v).2 / 3) + s.2.1 * (-(p v).1 / 3) ≤ s.2.2
      linarith
    · have h1 : ((s.1 * (L.pos j).2 - s.2.1 * (L.pos j).1 : ℤ) : ℝ) ≤ ((3 * s.2.2 : ℤ) : ℝ) :=
        Int.cast_le.2 (hc.new j s hs)
      push_cast at h1
      change (s.1 : ℝ) * (((L.pos j).2 : ℝ) / 3) + s.2.1 * (-((L.pos j).1 : ℝ) / 3) ≤ s.2.2
      linarith

/-- One period of the strip: new vertex `i` is joined to rim vertices `i` and `i + 1`. -/
def LA : Layer 4 where
  eo i j := (i, j) ∈ ([(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (0, 3)] :
    List (Fin 4 × Fin 4))
  en i j := (i, j) ∈ ([(0, 1), (1, 2), (2, 3), (0, 3)] : List (Fin 4 × Fin 4))
  rimPos := ![(4, 0), (0, 4), (-4, 1), (0, -4)]
  pos := ![(12, 0), (0, 12), (-12, 0), (-3, -12)]
  sides := [(1, 1, 4), (-3, 4, 16), (-5, -4, 16), (1, -1, 4)]

def nA : Fin 4 → Fin 4 ⊕ Fin 4 := ![.inr 1, .inr 2, .inr 3, .inr 0]

/-- The inner cap: six new vertices around the 4-cycle `a, b, e, d`. New vertices `j, i, h, c, f, g`
in this order. -/
def LK : Layer 6 where
  eo i j := (i, j) ∈ ([(0, 3), (1, 3), (1, 4), (1, 5), (2, 4), (2, 1), (3, 3), (3, 1), (3, 0)] :
    List (Fin 4 × Fin 6))
  en i j := (i, j) ∈ ([(3, 5), (2, 3), (0, 3), (4, 5), (2, 4), (1, 4), (2, 5), (1, 2), (0, 1)] :
    List (Fin 6 × Fin 6))
  rimPos := ![(6, 0), (3, -2), (-2, -1), (4, 2)]
  pos := ![(0, 12), (-12, 0), (-3, -12), (12, 0), (-1, -2), (3, -3)]
  sides := [(2, -3, 12), (-1, -5, 7), (-3, 6, 0), (2, 2, 12)]

def nK : Fin 4 → Fin 4 ⊕ Fin 6 := ![.inr 0, .inr 1, .inr 2, .inr 3]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem LA_good : LA.Good where
  out := by decide +kernel
  inj := by decide +kernel
  sepo := by decide +kernel
  sepn := by decide +kernel
  off := by decide +kernel
  apart := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem LK_good : LK.Good where
  out := by decide +kernel
  inj := by decide +kernel
  sepo := by decide +kernel
  sepn := by decide +kernel
  off := by decide +kernel
  apart := by decide +kernel

theorem LA_closing : Closing LA nA where
  rim := by decide +kernel
  new := by decide +kernel
  old := by
    intro x y h
    simp only [LA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at h ⊢
    push_cast at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem LK_closing : Closing2 LK nK LA.rimPos LA.sides where
  rim := by decide +kernel
  new := by decide +kernel
  old := by
    intro x y h
    simp only [LA, LK, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h ⊢
    push_cast at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def eA : Fin 4 ⊕ Fin 4 ≃ Fin 4 ⊕ Fin 4 where
  toFun := Sum.elim nA ![.inl 0, .inl 1, .inl 2, .inl 3]
  invFun := Sum.elim ![.inr 0, .inr 1, .inr 2, .inr 3] ![.inl 3, .inl 0, .inl 1, .inl 2]
  left_inv := by decide
  right_inv := by decide

/-- The new rim first, then `d, g, f, e, b, a`. -/
def eK : Fin 4 ⊕ Fin 6 ≃ Fin 4 ⊕ Fin 6 where
  toFun := Sum.elim nK ![.inl 3, .inr 5, .inr 4, .inl 2, .inl 1, .inl 0]
  invFun := Sum.elim ![.inr 5, .inr 4, .inr 3, .inr 0]
    ![.inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 1]
  left_inv := by decide
  right_inv := by decide

def stepsA : List (List ℕ) := [[0, 1], [0, 1, 4], [0, 4, 5], [0, 2, 4, 5]]
def stepsK : List (List ℕ) := [[3, 2, 0], [2, 1], [4, 3, 0], [5, 2, 0], [4, 2, 1, 0], [5, 4, 0]]

lemma steps_bound_of {s : List (List ℕ)}
    (h : ∀ t : Fin s.length, ∀ i ∈ s[t], i < 4 + (t : ℕ)) (t : ℕ) (nb : List ℕ)
    (hh : s[t]? = some nb) : ∀ i ∈ nb, i < 4 + t := by
  obtain ⟨ht, e⟩ := List.getElem?_eq_some_iff.1 hh
  subst e; exact h ⟨t, ht⟩

variable {R : Type*} [CommRing R]

/-- Matrix of one period of the strip. -/
def MA (x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![(x - 3) * (x^3 - 9*x^2 + 31*x - 42), (x - 4) * (x - 3)^2, (x - 4) * (x - 3)^2;
    -2 * (x - 4) * (x - 3), (x - 3)^2, (x - 3)^2;
    -2 * (x - 4) * (x - 3), (x - 3)^2, (x - 3)^2]

/-- Matrix of the inner cap's layer. -/
def MK (x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![(x - 3)^2 * (x^2 - 7*x + 13) * (x^2 - 5*x + 11),
      (x - 3) * (x^4 - 13*x^3 + 67*x^2 - 162*x + 155), (x - 3)^2 * (x - 2) * (x^2 - 7*x + 15);
    (x - 7) * (x - 3)^2, (x - 5) * (x - 3), -2 * (x - 3)^2 * (x - 2);
    (x - 3)^2 * (x^3 - 12*x^2 + 48*x - 66), (x - 4) * (x - 3) * (2*x^2 - 13*x + 22),
      (x - 5) * (x - 3)^2 * (x - 2)]

/-- Pattern counts of the strip and of the inner cap. -/
def tabA : Fin 4 → Fin 3 → List ℕ
  | 0 => ![[2, 24, 29, 10, 1], [0, 4, 5, 1], [0, 4, 5, 1]]
  | 1 => ![[0, 2, 9, 6, 1], [0, 1, 3, 1], [0, 1, 3, 1]]
  | 2 => ![[0, 2, 9, 6, 1], [0, 1, 3, 1], [0, 1, 3, 1]]
  | 3 => ![[0, 0, 1, 2, 1], [0, 0, 1, 1], [0, 0, 1, 1]]

def tabK : Fin 4 → Fin 3 → List ℕ
  | 0 => ![[7, 125, 407, 396, 145, 21, 1], [3, 37, 86, 59, 14, 1], [6, 54, 105, 67, 15, 1]]
  | 1 => ![[0, 4, 58, 117, 70, 15, 1], [0, 2, 18, 23, 9, 1], [0, 2, 16, 25, 10, 1]]
  | 2 => ![[0, 5, 59, 126, 77, 16, 1], [0, 3, 24, 32, 11, 1], [0, 4, 26, 32, 11, 1]]
  | 3 => ![[0, 0, 1, 19, 27, 10, 1], [0, 0, 1, 8, 6, 1], [0, 0, 0, 6, 6, 1]]

theorem tabA_eq : ∀ p h, cnt (wB 3 2 1 0 h) stepsA (pat p).1 (pat p).2 = tabA p h := by
  decide +kernel

theorem tabK_eq : ∀ p h, cnt (wB 0 1 2 5 h) stepsK (pat p).1 (pat p).2 = tabK p h := by
  decide +kernel

lemma LA_check {q : ℕ} (r k : Fin 4 → Fin q) :
    ((LayOK LA (Sum.elim r k ∘ eA.symm) ∧ Cyc ((Sum.elim r k ∘ eA.symm) ∘ Sum.inl)) ↔
      (Cyc r ∧ chk stepsA [r 3, r 2, r 1, r 0] [k 0, k 1, k 2, k 3])) := by
  have h1 : LayOK LA (Sum.elim r k ∘ eA.symm) ↔
      (k 0 ≠ r 3 ∧ k 1 ≠ r 3 ∧ k 1 ≠ r 0 ∧ k 2 ≠ r 0 ∧ k 2 ≠ r 1 ∧ k 3 ≠ r 1 ∧ k 3 ≠ r 2 ∧
        k 0 ≠ r 2) ∧ (r 3 ≠ r 0 ∧ r 0 ≠ r 1 ∧ r 1 ≠ r 2 ∧ r 3 ≠ r 2) := by
    have a1 : (∀ i j, LA.eo i j = true → (Sum.elim r k ∘ eA.symm) (.inl i) ≠
        (Sum.elim r k ∘ eA.symm) (.inr j)) ↔ ∀ e ∈ ([(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2),
        (3, 3), (0, 3)] : List (Fin 4 × Fin 4)), (Sum.elim r k ∘ eA.symm) (.inl e.1) ≠
        (Sum.elim r k ∘ eA.symm) (.inr e.2) :=
      ⟨fun h e he => h e.1 e.2 (decide_eq_true he), fun h i j hij => h (i, j) (of_decide_eq_true hij)⟩
    have a2 : (∀ j j', LA.en j j' = true → j ≠ j' → (Sum.elim r k ∘ eA.symm) (.inr j) ≠
        (Sum.elim r k ∘ eA.symm) (.inr j')) ↔ ∀ e ∈ ([(0, 1), (1, 2), (2, 3), (0, 3)] :
        List (Fin 4 × Fin 4)), (Sum.elim r k ∘ eA.symm) (.inr e.1) ≠
        (Sum.elim r k ∘ eA.symm) (.inr e.2) := by
      constructor
      · intro h e he
        refine h e.1 e.2 (decide_eq_true he) ?_
        revert e; decide
      · exact fun h i j hij _ => h (i, j) (of_decide_eq_true hij)
    unfold LayOK
    rw [a1, a2]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact Iff.rfl
  have h2 : Cyc ((Sum.elim r k ∘ eA.symm) ∘ Sum.inl) ↔
      (k 0 ≠ k 1 ∧ k 1 ≠ k 2 ∧ k 2 ≠ k 3 ∧ k 3 ≠ k 0) := Iff.rfl
  have h3 : chk stepsA [r 3, r 2, r 1, r 0] [k 0, k 1, k 2, k 3] ↔
      (r 3 ≠ k 0 ∧ r 2 ≠ k 0) ∧ (k 0 ≠ k 1 ∧ r 3 ≠ k 1 ∧ r 0 ≠ k 1) ∧
      (k 1 ≠ k 2 ∧ r 1 ≠ k 2 ∧ r 0 ≠ k 2) ∧ (k 2 ≠ k 3 ∧ k 0 ≠ k 3 ∧ r 2 ≠ k 3 ∧ r 1 ≠ k 3) := by
    simp only [chk, stepsA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
  rw [h1, h2, h3]
  unfold Cyc
  constructor
  · intro h
    casesm* _ ∧ _
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      first | assumption | (symm; assumption)
  · intro h
    casesm* _ ∧ _
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      first | assumption | (symm; assumption)

theorem LA_matrix (q : ℕ) : LayerMatrix LA nA q (MA (q : ℤ)) := by
  refine layerMatrix_of_table eA (by decide) stepsA rfl
    (steps_bound_of (by simp only [stepsA]; decide)) 3 2 1 0 q ?_ _ ?_
  · intro ρ' κ
    refine ⟨LA_check ρ' κ, ?_⟩
    intro h
    have e : (List.ofFn κ).reverse ++ [ρ' 3, ρ' 2, ρ' 1, ρ' 0]
        = [κ (3 : Fin 4), κ (2 : Fin 4), κ (1 : Fin 4), κ (0 : Fin 4), ρ' 3, ρ' 2, ρ' 1, ρ' 0] := rfl
    match h with
    | 0 => rfl
    | 1 =>
      simp only [wS, e, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
      rfl
    | 2 =>
      simp only [wS, e, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
      rfl
  · intro p h
    rw [tabA_eq]
    fin_cases p <;> fin_cases h <;>
      simp [pat, tabA, ev, MA, patBas, Fin.sum_univ_three] <;> first | ring1 | (left; ring1)

lemma LK_check {q : ℕ} (r : Fin 4 → Fin q) (k : Fin 6 → Fin q) :
    ((LayOK LK (Sum.elim r k ∘ eK.symm) ∧ Cyc ((Sum.elim r k ∘ eK.symm) ∘ Sum.inl)) ↔
      (Cyc r ∧ chk stepsK [r 3, r 2, r 1, r 0] [k 0, k 1, k 2, k 3, k 4, k 5])) := by
  have h1 : LayOK LK (Sum.elim r k ∘ eK.symm) ↔
      (k 5 ≠ r 3 ∧ k 4 ≠ r 3 ∧ k 4 ≠ k 2 ∧ k 4 ≠ k 1 ∧ k 3 ≠ k 2 ∧ k 3 ≠ r 1 ∧ k 0 ≠ r 3 ∧
        k 0 ≠ r 1 ∧ k 0 ≠ r 0) ∧
      (r 3 ≠ k 1 ∧ r 2 ≠ r 3 ∧ r 0 ≠ r 3 ∧ k 2 ≠ k 1 ∧ r 2 ≠ k 2 ∧ r 1 ≠ k 2 ∧ r 2 ≠ k 1 ∧
        r 1 ≠ r 2 ∧ r 0 ≠ r 1) := by
    have a1 : (∀ i j, LK.eo i j = true → (Sum.elim r k ∘ eK.symm) (.inl i) ≠
        (Sum.elim r k ∘ eK.symm) (.inr j)) ↔ ∀ e ∈ ([(0, 3), (1, 3), (1, 4), (1, 5), (2, 4), (2, 1),
        (3, 3), (3, 1), (3, 0)] : List (Fin 4 × Fin 6)), (Sum.elim r k ∘ eK.symm) (.inl e.1) ≠
        (Sum.elim r k ∘ eK.symm) (.inr e.2) :=
      ⟨fun h e he => h e.1 e.2 (decide_eq_true he), fun h i j hij => h (i, j) (of_decide_eq_true hij)⟩
    have a2 : (∀ j j', LK.en j j' = true → j ≠ j' → (Sum.elim r k ∘ eK.symm) (.inr j) ≠
        (Sum.elim r k ∘ eK.symm) (.inr j')) ↔ ∀ e ∈ ([(3, 5), (2, 3), (0, 3), (4, 5), (2, 4), (1, 4),
        (2, 5), (1, 2), (0, 1)] : List (Fin 6 × Fin 6)), (Sum.elim r k ∘ eK.symm) (.inr e.1) ≠
        (Sum.elim r k ∘ eK.symm) (.inr e.2) := by
      constructor
      · intro h e he
        refine h e.1 e.2 (decide_eq_true he) ?_
        revert e; decide
      · exact fun h i j hij _ => h (i, j) (of_decide_eq_true hij)
    unfold LayOK
    rw [a1, a2]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact Iff.rfl
  have h2 : Cyc ((Sum.elim r k ∘ eK.symm) ∘ Sum.inl) ↔
      (k 5 ≠ k 4 ∧ k 4 ≠ k 3 ∧ k 3 ≠ k 0 ∧ k 0 ≠ k 5) := Iff.rfl
  have h3 : chk stepsK [r 3, r 2, r 1, r 0] [k 0, k 1, k 2, k 3, k 4, k 5] ↔
      (r 0 ≠ k 0 ∧ r 1 ≠ k 0 ∧ r 3 ≠ k 0) ∧ (r 2 ≠ k 1 ∧ r 3 ≠ k 1) ∧
      (r 1 ≠ k 2 ∧ r 2 ≠ k 2 ∧ k 1 ≠ k 2) ∧ (r 1 ≠ k 3 ∧ k 0 ≠ k 3 ∧ k 2 ≠ k 3) ∧
      (r 3 ≠ k 4 ∧ k 1 ≠ k 4 ∧ k 2 ≠ k 4 ∧ k 3 ≠ k 4) ∧ (r 3 ≠ k 5 ∧ k 0 ≠ k 5 ∧ k 4 ≠ k 5) := by
    simp only [chk, stepsK, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
  rw [h1, h2, h3]
  unfold Cyc
  constructor
  · intro h
    casesm* _ ∧ _
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_⟩ <;> first | assumption | (symm; assumption)
  · intro h
    casesm* _ ∧ _
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      first | assumption | (symm; assumption)

theorem LK_matrix (q : ℕ) : LayerMatrix LK nK q (MK (q : ℤ)) := by
  refine layerMatrix_of_table eK (by decide) stepsK rfl
    (steps_bound_of (by simp only [stepsK]; decide)) 0 1 2 5 q ?_ _ ?_
  · intro ρ' κ
    refine ⟨LK_check ρ' κ, ?_⟩
    intro h
    have e : (List.ofFn κ).reverse ++ [ρ' 3, ρ' 2, ρ' 1, ρ' 0]
        = [κ (5 : Fin 6), κ (4 : Fin 6), κ (3 : Fin 6), κ (2 : Fin 6), κ (1 : Fin 6), κ (0 : Fin 6),
          ρ' 3, ρ' 2, ρ' 1, ρ' 0] := rfl
    match h with
    | 0 => rfl
    | 1 =>
      simp only [wS, e, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
      rfl
    | 2 =>
      simp only [wS, e, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
      rfl
  · intro p h
    rw [tabK_eq]
    fin_cases p <;> fin_cases h <;>
      simp [pat, tabK, ev, MK, patBas, Fin.sum_univ_three] <;> ring

theorem MA_family : Family (fun _ _ x => MA x) where
  map _ _ _ _ f x i j := by fin_cases i <;> fin_cases j <;> simp [MA, map_ofNat]

lemma MK_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (i j : Fin 3) :
    f (MK x i j) = MK (f x) i j := by
  fin_cases i <;> fin_cases j <;> simp [MK, map_ofNat]

/-! ### The graphs -/

/-- Outer cap of the strip: a pendant vertex. -/
def OA : Layer 1 where
  eo i _ := capEo 0 i
  en _ _ := false
  rimPos := LA.rimPos
  pos := ![(12, 0)]
  sides := LA.sides

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem OA_fits : Fits LA OA 0 where
  good := by constructor <;> decide +kernel
  cap := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rim := rfl
  sides := rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem baseK : BaseGood 1 LK.rimPos LK.sides := by
  constructor <;> decide +kernel

/-- Chromatic value of the strip with `N` periods, over any commutative ring. -/
def uv (x : R) (N : ℕ) : R := (CC x * MA x ^ N * (MK x * BB R)) 0 1

lemma uv_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (N : ℕ) :
    f (uv x N) = uv (f x) N := by
  have h1 : f.mapMatrix (CC x) = CC (f x) := by ext i j; exact CC_map f x i j
  have h2 : f.mapMatrix (MA x) = MA (f x) := by ext i j; exact MA_family.map R S f x i j
  have h3 : f.mapMatrix (BB R) = BB S := by ext i j; exact BB_map f i j
  have h4 : f.mapMatrix (MK x) = MK (f x) := by ext i j; exact MK_map f x i j
  have : f.mapMatrix (CC x * MA x ^ N * (MK x * BB R)) = CC (f x) * MA (f x) ^ N * (MK (f x) * BB S) := by
    rw [map_mul, map_mul, map_mul, map_pow, h1, h2, h3, h4]
  unfold uv
  rw [← this]; rfl

theorem graphA (N : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (p : V → Plane) (P : Polynomial ℝ),
      Straight G p ∧ IsChromaticPolynomial G P ∧ ∀ x : ℝ, P.eval x = uv x N := by
  obtain ⟨p, hp⟩ := tower_drawn LA_good LA_closing (K := (base 1).step LK nK)
    ⟨_, step_drawn2 LK_good LK_closing (base_drawn baseK)⟩ N
  refine ⟨_, inferInstance, (tower LA nA ((base 1).step LK nK) N).glue OA, gp OA p,
    uv (Polynomial.X : Polynomial ℝ) N,
    glue_straight OA_fits.good (by rw [OA_fits.rim, OA_fits.sides]; exact hp), ?_, ?_⟩
  · intro q
    have h1 := cap_count OA_fits.cap
      (tower_state (LA_matrix q) (step_state (LK_matrix q) (base_state 1 q)) N)
    have h2 : (Nat.card (((tower LA nA ((base 1).step LK nK) N).glue OA).Coloring (Fin q)) : ℤ)
        = uv (q : ℤ) N := by
      rw [h1, uv, Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    have h3 := uv_map (Polynomial.evalRingHom (q : ℝ)) Polynomial.X N
    have h4 := uv_map (Int.castRingHom ℝ) (q : ℤ) N
    rw [← h2] at h4
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at h3
    rw [h3]
    simpa using h4.symm
  · intro x
    have h3 := uv_map (Polynomial.evalRingHom x) Polynomial.X N
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_X] using h3

/-! ### The sign -/

/-- Trace and determinant of the strip's `2 × 2` block. -/
def tA (x : R) : R := (x - 3) * (x^3 - 9*x^2 + 33*x - 48)
def dA (x : R) : R := 2 * (x - 3)^3 * (x - 2) * (x^2 - 5*x + 5)

lemma row_rec (x : R) (j : Fin 3) :
    (CC x * MA x * MA x) 0 j = tA x * (CC x * MA x) 0 j - dA x * CC x 0 j := by
  fin_cases j <;> simp [CC, MA, tA, dA, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma uv_rec (x : R) (N : ℕ) : uv x (N + 2) = tA x * uv x (N + 1) - dA x * uv x N := by
  have e2 : uv x (N + 2) = ((CC x * MA x * MA x) * (MA x ^ N * (MK x * BB R))) 0 1 := by
    rw [uv, pow_succ', pow_succ']; simp only [Matrix.mul_assoc]
  have e1 : uv x (N + 1) = ((CC x * MA x) * (MA x ^ N * (MK x * BB R))) 0 1 := by
    rw [uv, pow_succ']; simp only [Matrix.mul_assoc]
  have e0 : uv x N = (CC x * (MA x ^ N * (MK x * BB R))) 0 1 := by
    rw [uv, Matrix.mul_assoc]
  rw [e2, e1, e0, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply (M := CC x), mul_sum, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [row_rec]; ring

/-- A recurrence with positive real characteristic roots, started on the wrong side of the
smaller one, becomes negative. -/
lemma recurrence_neg {u : ℕ → ℝ} {T D : ℝ} (hrec : ∀ N, u (N + 2) = T * u (N + 1) - D * u N)
    (hT : 0 < T) (hD : 0 < D) (hΔ : 0 ≤ T^2 - 4 * D)
    (hF : 0 < (u 1)^2 - T * u 0 * u 1 + D * (u 0)^2) (hW : 2 * u 1 < T * u 0) : ∃ N, u N < 0 := by
  by_contra hcon
  push Not at hcon
  set r := √(T^2 - 4 * D) with hr
  have hr2 : r^2 = T^2 - 4 * D := Real.sq_sqrt hΔ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrT : r < T := by
    by_contra h; push Not at h
    nlinarith
  set μ := (T - r) / 2 with hμ
  set l := (T + r) / 2 with hl
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hμl : μ ≤ l := by rw [hμ, hl]; linarith
  have hsum : μ + l = T := by rw [hμ, hl]; ring
  have hprod : μ * l = D := by rw [hμ, hl]; linear_combination -hr2 / 4
  set v := u 1 - μ * u 0 with hv
  have hv0 : v < 0 := by
    by_contra h; push Not at h
    have h1 : v * (u 1 - l * u 0) = (u 1)^2 - T * u 0 * u 1 + D * (u 0)^2 := by
      rw [hv, ← hsum, ← hprod]; ring
    have h2 : v + (u 1 - l * u 0) = 2 * u 1 - T * u 0 := by rw [hv, ← hsum]; ring
    have h3 : u 1 - l * u 0 < 0 := by linarith
    nlinarith [mul_nonneg h (neg_nonneg.2 h3.le)]
  have hstep : ∀ N, u (N + 1) - μ * u N = l^N * v := by
    intro N
    induction N with
    | zero => simp [hv]
    | succ N ih =>
      rw [hrec N, pow_succ, ← hsum, ← hprod]
      linear_combination l * ih
  have hbound : ∀ N : ℕ, μ * u N ≤ μ^N * (μ * u 0 + N * v) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hstep N
      have h2 : l^N * v ≤ μ^N * v :=
        mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hμ0.le hμl N) hv0.le
      have h3 : u (N + 1) ≤ μ * u N + μ^N * v := by linarith
      calc μ * u (N + 1) ≤ μ * (μ * u N + μ^N * v) := by gcongr
        _ ≤ μ * (μ^N * (μ * u 0 + N * v) + μ^N * v) := by gcongr
        _ = μ^(N + 1) * (μ * u 0 + ((N + 1 : ℕ) : ℝ) * v) := by push_cast; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (μ * u 0 / (-v))
  rw [div_lt_iff₀ (neg_pos.2 hv0)] at hN
  have h1 : μ * u 0 + N * v < 0 := by linarith
  have h2 := hbound N
  have h3 : μ^N * (μ * u 0 + N * v) < 0 := mul_neg_of_pos_of_neg (pow_pos hμ0 N) h1
  have h4 := mul_nonneg hμ0.le (hcon N)
  linarith

lemma w8_pos {x : ℝ} (h0 : 3.622 ≤ x) (h1 : x < 4) :
    0 < x^8 - 22*x^7 + 220*x^6 - 1315*x^5 + 5158*x^4 - 13608*x^3 + 23568*x^2 - 24468*x + 11624 := by
  have a : 0 ≤ 500*x - 1811 := by linarith
  have b : 0 < 2000 - 500*x := by linarith
  have e : 94500^8 * (x^8 - 22*x^7 + 220*x^6 - 1315*x^5 + 5158*x^4 - 13608*x^3 + 23568*x^2 - 24468*x + 11624)
      = 15242453846845612060281 * (500*x - 1811)^0 * (2000 - 500*x)^8 + 156565364655082719855000 * (500*x - 1811)^1 * (2000 - 500*x)^7 + 688687065005187318000000 * (500*x - 1811)^2 * (2000 - 500*x)^6 + 1712235769835500875000000 * (500*x - 1811)^3 * (2000 - 500*x)^5 + 2651284602038625000000000 * (500*x - 1811)^4 * (2000 - 500*x)^4 + 2632302608250000000000000 * (500*x - 1811)^5 * (2000 - 500*x)^3 + 1642672500000000000000000 * (500*x - 1811)^6 * (2000 - 500*x)^2 + 590531250000000000000000 * (500*x - 1811)^7 * (2000 - 500*x)^1 + 93750000000000000000000 * (500*x - 1811)^8 * (2000 - 500*x)^0 := by ring
  have : 0 < 94500^8 * (x^8 - 22*x^7 + 220*x^6 - 1315*x^5 + 5158*x^4 - 13608*x^3 + 23568*x^2 - 24468*x + 11624) := by
    rw [e]; positivity
  exact pos_of_mul_pos_right this (by positivity)

lemma f9_pos {x : ℝ} (h0 : 3.622 ≤ x) (h1 : x < 4) :
    0 < x^9 - 28*x^8 + 357*x^7 - 2723*x^6 + 13709*x^5 - 47308*x^4 + 112040*x^3 - 175686*x^2 + 165350*x - 70960 := by
  have a : 0 ≤ 500*x - 1811 := by linarith
  have b : 0 < 2000 - 500*x := by linarith
  have e : 94500^9 * (x^9 - 28*x^8 + 357*x^7 - 2723*x^6 + 13709*x^5 - 47308*x^4 + 112040*x^3 - 175686*x^2 + 165350*x - 70960)
      = 2844810850528474075891 * (500*x - 1811)^0 * (2000 - 500*x)^9 + 3245879980813177959624000 * (500*x - 1811)^1 * (2000 - 500*x)^8 + 31478623866708900756750000 * (500*x - 1811)^2 * (2000 - 500*x)^7 + 132932204094789238125000000 * (500*x - 1811)^3 * (2000 - 500*x)^6 + 320305149956928937500000000 * (500*x - 1811)^4 * (2000 - 500*x)^5 + 483409888904250000000000000 * (500*x - 1811)^5 * (2000 - 500*x)^4 + 469207562250000000000000000 * (500*x - 1811)^6 * (2000 - 500*x)^3 + 286539328125000000000000000 * (500*x - 1811)^7 * (2000 - 500*x)^2 + 100757812500000000000000000 * (500*x - 1811)^8 * (2000 - 500*x)^1 + 15625000000000000000000000 * (500*x - 1811)^9 * (2000 - 500*x)^0 := by ring
  have : 0 < 94500^9 * (x^9 - 28*x^8 + 357*x^7 - 2723*x^6 + 13709*x^5 - 47308*x^4 + 112040*x^3 - 175686*x^2 + 165350*x - 70960) := by
    rw [e]; positivity
  exact pos_of_mul_pos_right this (by positivity)

/-- `uv x 1` without its factor `x (x - 1)^2`. -/
def uq (x : R) : R :=
  x^12 - 34*x^11 + 539*x^10 - 5275*x^9 + 35524*x^8 - 173481*x^7 + 629808*x^6 - 1711428*x^5 + 3450676*x^4 - 5026182*x^3 + 5009852*x^2 - 3060624*x + 864288

lemma uv0 (x : R) : uv x 0 = x * (x - 1)^2 * ((x - 3)^2 * (x - 2)
    * (x^5 - 14*x^4 + 84*x^3 - 272*x^2 + 472*x - 344)) := by
  simp [uv, CC, MK, BB, Matrix.mul_apply, Fin.sum_univ_three]; ring

lemma uv_W (x : R) : tA x * uv x 0 - 2 * uv x 1 = x * (x - 1)^2 * ((4 - x) * (x - 3)^2 * (x - 2)
    * (x^8 - 22*x^7 + 220*x^6 - 1315*x^5 + 5158*x^4 - 13608*x^3 + 23568*x^2 - 24468*x + 11624)) := by
  rw [uv0]
  simp [uv, CC, MA, MK, BB, tA, Matrix.mul_apply, Fin.sum_univ_three]; ring

lemma uv_F (x : R) : (uv x 1)^2 - tA x * uv x 0 * uv x 1 + dA x * (uv x 0)^2
    = (x * (x - 1)^2)^2 * (2 * (4 - x)^3 * (x - 3)^4 * (x - 2)^2 * (x^2 - 3*x + 1)
    * (x^9 - 28*x^8 + 357*x^7 - 2723*x^6 + 13709*x^5 - 47308*x^4 + 112040*x^3 - 175686*x^2
      + 165350*x - 70960)) := by
  have h1 : uv x 1 = x * (x - 1)^2 * uq x := by
    simp [uv, uq, CC, MA, MK, BB, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [uv0, h1]; unfold uq tA dA; ring

theorem neg_upper {x : ℝ} (h0 : 3.622 ≤ x) (h1 : x < 4) : Neg x := by
  have a1 : 0 < x - 3 := by linarith
  have a2 : 0 < x - 2 := by linarith
  have a3 : 0 < 4 - x := by linarith
  have a4 : 0 < x - 1 := by linarith
  have a5 : 0 < x := by linarith
  have a6 : 0 < x^2 - 5*x + 5 := by nlinarith
  have a7 : 0 < x^2 - 3*x + 1 := by nlinarith
  have a8 : 0 < x^3 - 9*x^2 + 33*x - 48 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sq_nonneg (x - 3))]
  have a9 : 0 ≤ x^4 - 10*x^3 + 43*x^2 - 106*x + 129 := by
    nlinarith [sq_nonneg (x^2 - 5*x + 6), sq_nonneg (x - 4), sq_nonneg (x - 3)]
  obtain ⟨N, hN⟩ := recurrence_neg (u := uv x) (uv_rec x)
    (by unfold tA; positivity) (by unfold dA; positivity)
    (by
      have : tA x ^ 2 - 4 * dA x = ((x - 4) * (x - 3))^2 * (x^4 - 10*x^3 + 43*x^2 - 106*x + 129) := by
        unfold tA dA; ring
      rw [this]; positivity)
    (by rw [uv_F]; have := f9_pos h0 h1; positivity)
    (by
      have := w8_pos h0 h1
      have h2 : 0 < tA x * uv x 0 - 2 * uv x 1 := by rw [uv_W]; positivity
      linarith)
  obtain ⟨V, hV, G, p, P, hG, hP, he⟩ := graphA N
  exact ⟨V, hV, G, p, P, hG, hP, by rw [he]; exact hN⟩

/-- **Negative values.** For every real `x` in `(3, 4)` other than `τ + 2 = (5 + √5) / 2` some
planar graph has a negative chromatic value at `x`. -/
theorem neg_of_ne {x : ℝ} (h0 : 3 < x) (h1 : x < 4) (hx : x ≠ (5 + √5) / 2) : Neg x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact neg_left h0 h
  · rcases le_total x 3.622 with h2 | h2
    · exact neg_right h h2
    · exact neg_upper h2 h1

end PCD
