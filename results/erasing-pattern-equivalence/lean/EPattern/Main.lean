import EPattern.Equivalence
import EPattern.Effective

/-! Undecidability of equivalence for erasing pattern languages. -/

namespace EPattern

theorem P_primrec : Primrec P := p_P
theorem Q_primrec : Primrec Q := p_Q

/-- If halting of two-counter machines is undecidable, then no computable function decides
equivalence of nonempty patterns over two letters. -/
theorem binary_equivalence_undecidable
    (halting : ¬ ComputablePred fun i : Machine × Config =>
      (StateTransition.eval (step i.1) i.2).Dom) :
    ¬ ∃ f : Pattern (Fin 2) × Pattern (Fin 2) → Bool, Computable f ∧
      ∀ p q, p ≠ [] → q ≠ [] → (f (p, q) = true ↔ language p = language q) := by
  rintro ⟨f, hf, h⟩
  refine halting ?_
  have hc : Computable fun i : Machine × Config => !f (P i, Q i) :=
    Primrec.not.to_comp.comp (hf.comp (P_primrec.pair Q_primrec).to_comp)
  have key : ∀ i : Machine × Config, (!f (P i, Q i)) = true ↔ Halts i.1 i.2 := by
    intro i
    have := (h (P i) (Q i) (P_ne_nil i) (Q_ne_nil i)).trans (language_eq_iff i)
    cases hv : f (P i, Q i) <;> simp_all
  refine ⟨fun i => decidable_of_iff _ (key i), hc.of_eq fun i => ?_⟩
  exact Bool.eq_iff_iff.mpr ((key i).trans (@decide_eq_true_iff _ (_)).symm)

/-- A pattern over `{0, …, k-1}` written with natural numbers as terminals. -/
def code {k : ℕ} (p : Pattern (Fin k)) : List (ℕ ⊕ ℕ) := p.map (Sum.map Fin.val id)

/-- The same when the alphabet size is part of the input. -/
theorem uniform_equivalence_undecidable
    (halting : ¬ ComputablePred fun i : Machine × Config =>
      (StateTransition.eval (step i.1) i.2).Dom) :
    ¬ ∃ f : ℕ × List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ) → Bool, Computable f ∧
      ∀ k, 2 ≤ k → ∀ p q : Pattern (Fin k), p ≠ [] → q ≠ [] →
        (f (k, code p, code q) = true ↔ language p = language q) := by
  rintro ⟨f, hf, h⟩
  have hcode : Primrec (code (k := 2)) := by
    have : Primrec fun p : Pattern (Fin 2) × (Fin 2 ⊕ ℕ) => (Sum.map Fin.val id p.2 : ℕ ⊕ ℕ) :=
      (Primrec.sumCasesOn .snd (Primrec.sumInl.comp (Primrec.fin_val.comp .snd)).to₂
        (Primrec.sumInr.comp .snd).to₂).of_eq fun a => by rcases h : a.2 <;> simp
    exact Primrec.list_map .id this.to₂
  refine binary_equivalence_undecidable halting ⟨fun x => f (2, code x.1, code x.2), ?_, h 2 le_rfl⟩
  exact hf.comp (Primrec.pair (.const 2)
    (.pair (hcode.comp .fst) (hcode.comp .snd))).to_comp

end EPattern
