import HomCoding
import HomTransfer
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod

/-! A parsimonious CNF encoding of arbitrary pinned finite relational homomorphisms.
A variable for each source–target pair records its membership in the graph of the map. -/
namespace HomSAT

open HomTransfer HomHardness

variable {σ : Signature} {n m : ℕ} {P : Set (Fin n)}

abbrev Rule (S : Relations σ (Fin n)) (T : Relations σ (Fin m)) (P : Set (Fin n)) :=
  Fin n ⊕ (Fin n × {ab : Fin m × Fin m // ab.1 ≠ ab.2}) ⊕
    (Σ r : σ.Symbol, {x // S r x} × {c // ¬T r c}) ⊕ P

abbrev Bit (v : Fin (n*m) → Bool) (x : Fin n) (c : Fin m) : Bool :=
  v (finProdFinEquiv (x,c))

def clause {S : Relations σ (Fin n)} {T : Relations σ (Fin m)} (pin : P → Fin m) :
    Rule S T P → List (Fin (n*m) × Bool)
  | .inl x => List.ofFn fun c : Fin m => (finProdFinEquiv (x,c), true)
  | .inr (.inl (x,⟨(c,d),_⟩)) =>
      [(finProdFinEquiv (x,c),false),(finProdFinEquiv (x,d),false)]
  | .inr (.inr (.inl ⟨_,x,c⟩)) => List.ofFn fun i => (finProdFinEquiv (x.1 i,c.1 i), false)
  | .inr (.inr (.inr x)) => [(finProdFinEquiv (x.1,pin x),true)]

noncomputable def formula [Finite σ.Symbol] (S : Relations σ (Fin n))
    (T : Relations σ (Fin m)) (pin : P → Fin m) : CNF := by
  classical
  letI := Fintype.ofFinite (Rule S T P)
  exact ⟨n*m, Finset.univ.toList.map (clause (S := S) (T := T) pin)⟩

def Good (S : Relations σ (Fin n)) (T : Relations σ (Fin m)) (pin : P → Fin m)
    (v : Fin (n*m) → Bool) : Prop :=
  (∀ x, ∃ c, Bit v x c = true) ∧
  (∀ x c d, c ≠ d → Bit v x c = true → Bit v x d = false) ∧
  (∀ r x c, S r x → ¬T r c → ∃ i, Bit v (x i) (c i) = false) ∧
  (∀ x : P, Bit v x.val (pin x) = true)

private theorem all_clauses [Finite σ.Symbol] (S : Relations σ (Fin n))
    (T : Relations σ (Fin m)) (pin : P → Fin m) (v : Fin (n*m) → Bool) :
    (formula S T pin).accepts v = true ↔ ∀ u : Rule S T P,
      (clause pin u).any (fun lit => v lit.1 == lit.2) = true := by
  classical
  simp [formula, CNF.accepts]

theorem formula_correct [Finite σ.Symbol] (S : Relations σ (Fin n))
    (T : Relations σ (Fin m)) (pin : P → Fin m) (v : Fin (n*m) → Bool) :
    (formula S T pin).accepts v = true ↔ Good S T pin v := by
  rw [all_clauses]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x c d ne hc => ?_, fun r x c hx hc => ?_, fun x => ?_⟩
    · simpa [clause, Bit, List.any_eq_true, List.mem_ofFn] using h (.inl x)
    · simpa [clause, Bit, hc] using h (.inr (.inl (x,⟨(c,d),ne⟩)))
    · simpa [clause, Bit, List.any_eq_true, List.mem_ofFn] using
        h (.inr (.inr (.inl ⟨r,⟨x,hx⟩,⟨c,hc⟩⟩)))
    · simpa [clause, Bit] using h (.inr (.inr (.inr x)))
  · rintro ⟨h₁,h₂,h₃,h₄⟩ (x|u)
    · simpa [clause, Bit, List.any_eq_true, List.mem_ofFn] using h₁ x
    · rcases u with ⟨x,⟨⟨c,d⟩,ne⟩⟩|u
      · cases hc : Bit v x c
        · unfold Bit at hc
          simp [clause, hc]
        · have hd := h₂ x c d ne hc
          unfold Bit at hc hd
          simp [clause, hc, hd]
      · rcases u with ⟨r,⟨x,hx⟩,⟨c,hc⟩⟩|x
        · simpa [clause, Bit, List.any_eq_true, List.mem_ofFn] using h₃ r x c hx hc
        · simpa [clause, Bit] using h₄ x

def encodeMap (f : Fin n → Fin m) (i : Fin (n*m)) : Bool :=
  decide (f (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2)

@[simp] theorem bit_encodeMap (f : Fin n → Fin m) (x : Fin n) (c : Fin m) :
    Bit (encodeMap f) x c = decide (f x = c) := by simp [Bit, encodeMap]

theorem encodeMap_good {S : Relations σ (Fin n)} {T : Relations σ (Fin m)}
    {pin : P → Fin m} (f : PinnedHom S T pin) : Good S T pin (encodeMap f.val) := by
  classical
  refine ⟨fun x => ⟨f.val x, by simp⟩, ?_, ?_, ?_⟩
  · intro x c d hne hc
    simp only [bit_encodeMap, decide_eq_true_eq] at hc
    simp [hc,hne]
  · intro r x c hx hc
    by_contra! h
    apply hc
    have he : f.val ∘ x = c := by
      funext i
      simpa using h i
    exact he ▸ f.property.1 r x hx
  · intro x
    simp [f.property.2 x]

noncomputable def decodeMap {S : Relations σ (Fin n)} {T : Relations σ (Fin m)}
    {pin : P → Fin m} {v : Fin (n*m) → Bool} (h : Good S T pin v) (x : Fin n) : Fin m :=
  (h.1 x).choose

private theorem decode_spec {S : Relations σ (Fin n)} {T : Relations σ (Fin m)}
    {pin : P → Fin m} {v : Fin (n*m) → Bool} (h : Good S T pin v) (x : Fin n) :
    Bit v x (decodeMap h x) = true := (h.1 x).choose_spec

private theorem decode_eq {S : Relations σ (Fin n)} {T : Relations σ (Fin m)}
    {pin : P → Fin m} {v : Fin (n*m) → Bool} (h : Good S T pin v) {x : Fin n} {c : Fin m}
    (hc : Bit v x c = true) : decodeMap h x = c := by
  by_contra hn
  exact Bool.noConfusion (hc.symm.trans (h.2.1 x _ _ hn (decode_spec h x)))

noncomputable def decode {S : Relations σ (Fin n)} {T : Relations σ (Fin m)}
    {pin : P → Fin m} {v : Fin (n*m) → Bool} (h : Good S T pin v) : PinnedHom S T pin := by
  refine ⟨decodeMap h, ?_, fun x => decode_eq h (h.2.2.2 x)⟩
  intro r x hx
  by_contra hc
  obtain ⟨i,hi⟩ := h.2.2.1 r x _ hx hc
  exact Bool.noConfusion ((decode_spec h (x i)).symm.trans hi)

noncomputable def satEquiv [Finite σ.Symbol] (S : Relations σ (Fin n))
    (T : Relations σ (Fin m)) (pin : P → Fin m) :
    PinnedHom S T pin ≃ {v // (formula S T pin).accepts v = true} where
  toFun f := ⟨encodeMap f.val, (formula_correct _ _ _ _).2 (encodeMap_good f)⟩
  invFun v := decode ((formula_correct _ _ _ _).1 v.property)
  left_inv f := by
    apply Subtype.ext
    funext x
    exact decode_eq (encodeMap_good f) (by simp)
  right_inv v := by
    let h := (formula_correct _ _ _ _).1 v.property
    apply Subtype.ext
    funext i
    obtain ⟨⟨x,c⟩,rfl⟩ := finProdFinEquiv.surjective i
    change Bit (encodeMap (decodeMap h)) x c = Bit v.val x c
    rw [bit_encodeMap]
    cases hc : Bit v.val x c
    · apply decide_eq_false
      intro he
      have ht := decode_spec h x
      rw [he,hc] at ht
      contradiction
    · simp [decode_eq h hc]

theorem pinned_countSAT [Finite σ.Symbol] (p : ℕ) (S : Relations σ (Fin n))
    (T : Relations σ (Fin m)) (pin : P → Fin m) :
    Nat.card (PinnedHom S T pin) % p = countSAT p (formula S T pin) := by
  classical
  rw [Nat.card_congr (satEquiv S T pin), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

end HomSAT

#print axioms HomSAT.formula_correct
#print axioms HomSAT.pinned_countSAT
