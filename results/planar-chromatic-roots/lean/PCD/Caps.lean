import PCD.State

/-! # Closing a stack of rings from inside and outside -/

namespace PCD

open Finset

/-! ### Outer caps: one new vertex -/

/-- Rim vertices joined to the outer vertex. -/
def capEo : Fin 3 → Fin 4 → Bool
  | 0, i => i = 0
  | 1, i => i = 0 || i = 2
  | 2, i => i = 1 || i = 3

variable {R : Type*} [CommRing R]

/-- Pairings of the outer caps with the three basic functions. -/
def CC (x : R) : Matrix (Fin 3) (Fin 3) R :=
  !![(x - 1) * (x * (x - 1) * (x^2 - 3*x + 3)), (x - 1) * (x * (x - 1)^2),
      (x - 1) * (x * (x - 1)^2);
    (x - 2) * (x * (x - 1) * (x^2 - 3*x + 3)) + x * (x - 1)^2, (x - 1) * (x * (x - 1)^2),
      (x - 2) * (x * (x - 1)^2) + x * (x - 1);
    (x - 2) * (x * (x - 1) * (x^2 - 3*x + 3)) + x * (x - 1)^2,
      (x - 2) * (x * (x - 1)^2) + x * (x - 1), (x - 1) * (x * (x - 1)^2)]

def capSteps : Fin 3 → List (List ℕ)
  | 0 => [[], [0], [0], [0, 2], [3]]
  | 1 => [[], [0], [0], [0, 2], [3, 1]]
  | 2 => [[], [0], [0], [0, 2], [2, 0]]

open Classical in
lemma cap_pairing (o : Fin 3) (h : Fin 3) (q : ℕ) :
    (∑ ρ : Fin 4 → Fin q, ∑ t : Fin q,
      if (∀ i, capEo o i = true → ρ i ≠ t) ∧ Cyc ρ then bas h ρ else 0) = CC (q : ℤ) o h := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : IsEmpty (Fin 4 → Fin 0) := ⟨fun f => (f 0).elim0⟩
    rw [Finset.univ_eq_empty, sum_empty]
    fin_cases o <;> fin_cases h <;> simp [CC]
  · have h1 : ∀ F : (Fin 4 → Fin q) → Fin q → ℤ, (∑ ρ : Fin 4 → Fin q, ∑ t : Fin q, F ρ t)
        = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q, ∑ t : Fin q, F ![a, b, c, d] t := by
      intro F
      have key : ∀ {n : ℕ} (H : (Fin (n + 1) → Fin q) → ℤ),
          (∑ ρ, H ρ) = ∑ a : Fin q, ∑ r : Fin n → Fin q, H (Fin.cons a r) := by
        intro n H
        rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin q).sum_comp, Fintype.sum_prod_type]
        rfl
      rw [key]
      refine sum_congr rfl fun a _ => ?_
      rw [key]
      refine sum_congr rfl fun b _ => ?_
      rw [key]
      refine sum_congr rfl fun c _ => ?_
      rw [key]
      refine sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_unique]
      rfl
    rw [h1]
    have h2 : S (q := q) (wS 4 3 2 1 h) (capSteps o) [] = CC (q : ℤ) o h := by
      have := S_eq_ev (q := q) (wS 4 3 2 1 h) (wB 4 3 2 1 h)
        (fun D idx k a b => wS_map 4 3 2 1 h D idx k a b) (capSteps o) [] 0 (fun _ => ⟨0, hq⟩)
        (by intro a ha; exact absurd ha (Nat.not_lt_zero a)) (by simp) (by
          intro t nb hh i hi
          have ht : t < 5 := by
            by_contra hc
            rw [List.getElem?_eq_none (by fin_cases o <;> simp [capSteps] <;> omega)] at hh
            exact absurd hh (by simp)
          fin_cases o <;> interval_cases t <;> simp [capSteps] at hh <;> subst hh <;>
            simp at hi <;> simp <;> omega)
      rw [List.map_nil] at this
      rw [this]
      fin_cases o <;> fin_cases h <;>
        simp [capSteps, cnt, lsum, ladd, wB, ev, CC] <;> ring
    rw [← h2]
    have hsum : ∀ (P : Prop) (i₁ : Decidable P) (f : Fin q → ℤ),
        (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := by
      intro P _ f; split_ifs <;> simp
    have hite : ∀ (P Q : Prop) (i₁ : Decidable P) (i₂ : Decidable Q) (i₃ : Decidable (P ∧ Q))
        (y : ℤ), (if P then (if Q then y else 0) else 0) = if P ∧ Q then y else 0 := by
      intro P Q _ _ _ y; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    have h3 : S (q := q) (wS 4 3 2 1 h) (capSteps o) [] = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
        ∑ d : Fin q, ∑ t : Fin q, if chk (capSteps o) [] [a, b, c, d, t]
          then wS 4 3 2 1 h [t, d, c, b, a] else 0 := by
      have : ∃ s1 s2 s3 s4 s5, capSteps o = [s1, s2, s3, s4, s5] := by
        fin_cases o <;> exact ⟨_, _, _, _, _, rfl⟩
      obtain ⟨s1, s2, s3, s4, s5, e⟩ := this
      rw [e]
      simp only [S, chk, hsum, hite, and_true]
    rw [h3]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => sum_congr rfl fun t _ => ?_
    have hb : bas h ![a, b, c, d] = wS 4 3 2 1 h [t, d, c, b, a] := by
      match h with
      | 0 => rfl
      | 1 => simp [bas, wS]; exact ite_irr _ _ _ _
      | 2 => simp [bas, wS]; exact ite_irr _ _ _ _
    rw [hb]
    refine if_congr ?_ rfl rfl
    fin_cases o <;> simp [capEo, capSteps, chk, Cyc] <;>
      constructor <;> intro hh <;> simp_all [eq_comm]

/-- Data of an outer cap for a given rim: a new vertex joined to one or two rim vertices. -/
structure IsCap (O : Layer 1) (o : Fin 3) : Prop where
  eo : ∀ i j, O.eo i j = capEo o i
  en : ∀ j j', O.en j j' = false

lemma cap_layOK {O : Layer 1} {o : Fin 3} (hO : IsCap O o) {q : ℕ} (ρ : Fin 4 → Fin q)
    (τ : Fin 1 → Fin q) :
    LayOK O (Sum.elim ρ τ) ↔ ∀ i, capEo o i = true → ρ i ≠ τ 0 := by
  constructor
  · intro h i hi; exact h.1 i 0 (by rw [hO.eo]; exact hi)
  · intro h
    refine ⟨fun i j hij => ?_, fun j j' hij => by rw [hO.en] at hij; exact absurd hij (by simp)⟩
    rw [hO.eo] at hij
    have : j = 0 := Subsingleton.elim _ _
    subst this
    exact h i hij

theorem cap_count {K : Cfg} {O : Layer 1} {o : Fin 3} (hO : IsCap O o) {q : ℕ} {s : Fin 3 → ℤ}
    (hs : HasState K q s) :
    (Nat.card ((K.glue O).Coloring (Fin q)) : ℤ) = ∑ h, CC (q : ℤ) o h * s h := by
  classical
  have e0 : Nat.card ((K.glue O).Coloring (Fin q))
      = Nat.card {c : K.V ⊕ Fin 1 → Fin q // ∀ a b, (K.glue O).Adj a b → c a ≠ c b} := by
    refine Nat.card_congr ⟨fun c => ⟨c, fun a b h => c.valid h⟩,
      fun c => SimpleGraph.Coloring.mk c.1 fun {a b} h => c.2 a b h, fun c => ?_, fun c => ?_⟩
    · ext; rfl
    · rfl
  rw [e0, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  push_cast
  rw [← (Equiv.sumArrowEquivProdArrow K.V (Fin 1) (Fin q)).symm.sum_comp, Fintype.sum_prod_type]
  have e1 : ∀ (c : K.V → Fin q) (τ : Fin 1 → Fin q),
      (if ∀ a b, (K.glue O).Adj a b →
        ((Equiv.sumArrowEquivProdArrow K.V (Fin 1) (Fin q)).symm (c, τ)) a ≠
          ((Equiv.sumArrowEquivProdArrow K.V (Fin 1) (Fin q)).symm (c, τ)) b then (1 : ℤ) else 0)
      = if (∀ u v, K.G.Adj u v → c u ≠ c v) ∧ ∀ i, capEo o i = true → (c ∘ K.rim) i ≠ τ 0
        then 1 else 0 := by
    intro c τ
    refine if_congr ?_ rfl rfl
    rw [← cap_layOK hO (c ∘ K.rim) τ]
    exact proper_glue K O c τ
  simp only [e1]
  have e2 : ∀ c : K.V → Fin q, (∑ τ : Fin 1 → Fin q,
      if (∀ u v, K.G.Adj u v → c u ≠ c v) ∧ ∀ i, capEo o i = true → (c ∘ K.rim) i ≠ τ 0
        then (1 : ℤ) else 0) = ∑ t : Fin q,
      if (∀ u v, K.G.Adj u v → c u ≠ c v) ∧ ∀ i, capEo o i = true → (c ∘ K.rim) i ≠ t
        then (1 : ℤ) else 0 := by
    intro c
    exact (Equiv.funUnique (Fin 1) (Fin q)).sum_comp (fun t : Fin q =>
      if (∀ u v, K.G.Adj u v → c u ≠ c v) ∧ ∀ i, capEo o i = true → (c ∘ K.rim) i ≠ t
        then (1 : ℤ) else 0)
  simp only [e2]
  have e3 : (∑ c : K.V → Fin q, ∑ t : Fin q,
      if (∀ u v, K.G.Adj u v → c u ≠ c v) ∧ ∀ i, capEo o i = true → (c ∘ K.rim) i ≠ t
        then (1 : ℤ) else 0)
      = ∑ ρ : Fin 4 → Fin q, ∑ t : Fin q,
        if ∀ i, capEo o i = true → ρ i ≠ t then ext K ρ else 0 := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_fiberwise_of_maps_to (g := fun c : K.V → Fin q => c ∘ K.rim)
      (t := (univ : Finset (Fin 4 → Fin q))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_filter]
    unfold ext
    split_ifs with h
    · refine sum_congr rfl fun c _ => ?_
      by_cases hc : c ∘ K.rim = ρ
      · rw [if_pos hc]
        subst hc
        exact if_congr ⟨fun h' => ⟨h'.1, rfl⟩, fun h' => ⟨h'.1, h⟩⟩ rfl rfl
      · rw [if_neg hc, if_neg fun h' => hc h'.2]
    · refine sum_eq_zero fun c _ => ?_
      split_ifs with hc h'
      · subst hc; exact absurd h'.2 h
      · rfl
      · rfl
  rw [e3]
  have e4 : ∀ (ρ : Fin 4 → Fin q) (t : Fin q),
      (if ∀ i, capEo o i = true → ρ i ≠ t then ext K ρ else 0)
      = ∑ h, (if (∀ i, capEo o i = true → ρ i ≠ t) ∧ Cyc ρ then bas h ρ else 0) * s h := by
    intro ρ t
    rw [hs ρ]
    by_cases h1 : ∀ i, capEo o i = true → ρ i ≠ t <;> by_cases h2 : Cyc ρ
    · rw [if_pos h1, if_pos h2]
      exact sum_congr rfl fun h _ => by rw [if_pos ⟨h1, h2⟩]; ring
    · rw [if_pos h1, if_neg h2]
      exact (sum_eq_zero fun h _ => by rw [if_neg (fun hh => h2 hh.2)]; ring).symm
    · rw [if_neg h1]
      exact (sum_eq_zero fun h _ => by rw [if_neg (fun hh => h1 hh.1)]; ring).symm
    · rw [if_neg h1]
      exact (sum_eq_zero fun h _ => by rw [if_neg (fun hh => h1 hh.1)]; ring).symm
  simp only [e4]
  rw [sum_congr rfl fun ρ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← cap_pairing o h q, sum_mul]
  exact sum_congr rfl fun ρ _ => by rw [sum_mul]

/-! ### Inner caps: the rim itself, with at most one chord -/

/-- Edges of the inner cap: the 4-cycle, and the chord `02` or `13`. -/
def capAdj (b : Fin 3) (i j : Fin 4) : Bool :=
  (j = i + 1) || (i = j + 1) || (b = 1 && ((i = 0 && j = 2) || (i = 2 && j = 0))) ||
    (b = 2 && ((i = 1 && j = 3) || (i = 3 && j = 1)))

def base (b : Fin 3) : Cfg where
  V := Fin 4
  G := { Adj := fun i j => capAdj b i j = true
         symm := ⟨by revert b; decide⟩
         loopless := ⟨by revert b; decide⟩ }
  rim := id

/-- States of the inner caps, as columns. -/
def BB (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![1, 1, 1; 0, -1, 0; 0, 0, -1]

theorem base_state (b : Fin 3) (q : ℕ) : HasState (base b) q (fun h => BB ℤ h b) := by
  classical
  intro ρ
  have e : ext (base b) ρ = if ∀ i j, capAdj b i j = true → ρ i ≠ ρ j then 1 else 0 := by
    have h0 : ∀ (f : (Fin 4 → Fin q) → ℤ), (∀ c, c ≠ ρ → f c = 0) → ∑ c, f c = f ρ :=
      fun f hf => Finset.sum_eq_single ρ (fun c _ hc => hf c hc)
        (fun h => absurd (mem_univ _) h)
    have h1 := h0 (fun c => if (∀ i j, capAdj b i j = true → c i ≠ c j) ∧ c = ρ then 1 else 0)
      (fun c hc => if_neg fun h => hc h.2)
    have h2 : ext (base b) ρ = ∑ c : Fin 4 → Fin q,
        if (∀ i j, capAdj b i j = true → c i ≠ c j) ∧ c = ρ then (1 : ℤ) else 0 := by
      unfold ext
      exact Finset.sum_congr rfl fun c _ => ite_irr _ _ _ _
    rw [h2, h1]
    exact if_congr ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩ rfl rfl
  rw [e]
  have hiff : (∀ i j, capAdj b i j = true → ρ i ≠ ρ j) ↔
      Cyc ρ ∧ (b = 1 → ρ 0 ≠ ρ 2) ∧ (b = 2 → ρ 1 ≠ ρ 3) := by
    constructor
    · intro h
      refine ⟨⟨h 0 1 ?_, h 1 2 ?_, h 2 3 ?_, h 3 0 ?_⟩, ?_, ?_⟩
      · fin_cases b <;> rfl
      · fin_cases b <;> rfl
      · fin_cases b <;> rfl
      · fin_cases b <;> rfl
      · rintro rfl; exact h 0 2 (by decide)
      · rintro rfl; exact h 1 3 (by decide)
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ i j hij
      have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm; have h4' := h4.symm
      fin_cases b <;> fin_cases i <;> fin_cases j <;>
        first
          | assumption
          | exact h5 rfl
          | exact h6 rfl
          | exact (h5 rfl).symm
          | exact (h6 rfl).symm
          | exact absurd hij (by decide)
  rw [if_congr hiff rfl rfl]
  by_cases hc : Cyc ρ
  · fin_cases b <;> simp [hc, BB, bas, Fin.sum_univ_three] <;> split_ifs <;> simp_all
  · simp [hc]

/-- Finite conditions for the drawing of the inner caps. -/
structure BaseGood (b : Fin 3) (r : Fin 4 → ℤ × ℤ) (sides : List (ℤ × ℤ × ℤ)) : Prop where
  inj : ∀ i j, r i = r j → i = j
  off : ∀ i j k, capAdj b i j = true → k ≠ i → k ≠ j → Off (r i) (r j) (r k)
  apart : ∀ i j, capAdj b i j = true → ∀ k l, capAdj b k l = true → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    Apart (r i) (r j) (r k) (r l)
  hull : ∀ i, ∀ s ∈ sides, sv s (r i) ≤ s.2.2

theorem base_drawn {b : Fin 3} {r : Fin 4 → ℤ × ℤ} {sides : List (ℤ × ℤ × ℤ)}
    (h : BaseGood b r sides) : Drawn (base b) (fun i => toP (r i)) r sides := by
  refine ⟨⟨fun i j e => h.inj i j (toP_inj e), ?_, ?_⟩, fun i => rfl, ?_⟩
  · intro i j k hij hk
    by_contra hne
    push Not at hne
    exact not_mem_of_off (h.off i j k hij hne.1 hne.2) hk
  · intro i j k l hij hkl h1 h2 h3 h4
    exact disjoint_of_apart (h.apart i j hij k l hkl h1 h2 h3 h4)
  · intro i s hs
    rw [sr_toP]; exact_mod_cast h.hull i s hs

end PCD
