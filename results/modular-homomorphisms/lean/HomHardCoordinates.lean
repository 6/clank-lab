import HomSquareFreeDichotomy

open HomTransfer HomHardness HomHardness.CommonInput HomExplicitSAT HomRelCode
namespace HomGraphComposite
noncomputable section

theorem empty_to_oracle (A : CountingProblem)
    (hA : GivesAnswers A (standardOracle A)) : PolyTuringLe emptyProblem A := by
  refine ⟨hA, ⟨0,0,fun _ => .halt 0⟩,0,0,?_⟩
  intro x
  exact Empty.elim x

theorem inFP_to_oracle (A B : CountingProblem) (hA : InFP A)
    (hB : GivesAnswers B (standardOracle B)) (b : ℕ) (hb : ∀ x, B.value x ≤ b) :
    PolyTuringLe A B :=
  PolyTuringLe.trans_bounded _ _ _ ((inFP_iff_empty A).mp hA)
    (empty_to_oracle B hB) 0 b (fun x => Empty.elim x) hb

def hardIndex {n : ℕ} (d : Fin n → Bool) :
    Fin (Fintype.card {i : Fin n // d i = false}) ≃ {i : Fin n // d i = false} :=
  (Fintype.equivFin _).symm

def hardSATFamily (m : ℕ) (d : Fin m.primeFactors.card → Bool) : CountingProblem :=
  taggedFamily (fun j : Fin (Fintype.card {i : Fin m.primeFactors.card // d i = false}) =>
    satProblem (HomCRT.primeIndex m (hardIndex d j).val).val)

theorem hardIndex_empty_iff {n : ℕ} (d : Fin n → Bool) :
    Fintype.card {i : Fin n // d i = false} = 0 ↔ ∀ i, d i = true := by
  rw [Fintype.card_eq_zero_iff]
  constructor
  · intro he i
    cases hi : d i with
    | true => rfl
    | false => exact False.elim (he.false ⟨i,hi⟩)
  · intro he
    exact ⟨fun x => by have ht := he x.val; rw [x.property] at ht; cases ht⟩

theorem hardSATFamily_modulus_one (d : Fin (1 : ℕ).primeFactors.card → Bool) :
    IsEmpty (hardSATFamily 1 d).Input := by
  have he : Fintype.card {i : Fin (1 : ℕ).primeFactors.card // d i = false} = 0 := by
    apply (hardIndex_empty_iff d).mpr
    intro i
    have hi := i.isLt
    simp at hi
  refine ⟨fun x => ?_⟩
  have hi := x.1.isLt
  exact Nat.not_lt_zero _ (lt_of_lt_of_eq hi he)

variable {σ : Signature.{0}} {h : ℕ}
variable (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
variable (bad : ∀ r, List (Row σ r h))

include hs in
theorem composite_hard_coordinates (m : ℕ) (hm : 0 < m)
    (d : Fin m.primeFactors.card → Bool)
    (easy : ∀ i, d i = true → InFP (plainProblem symbols bad (HomCRT.factor m i)))
    (upper : ∀ i, d i = false →
      PolyTuringLe (plainProblem symbols bad (HomCRT.factor m i))
        (satProblem (HomCRT.primeIndex m i).val))
    (lower : ∀ i, d i = false →
      PolyTuringLe (satProblem (HomCRT.primeIndex m i).val)
        (plainProblem symbols bad (HomCRT.factor m i))) :
    PolyTuringLe (plainProblem symbols bad m) (hardSATFamily m d) ∧
    PolyTuringLe (hardSATFamily m d) (plainProblem symbols bad m) := by
  classical
  let B := hardSATFamily m d
  have hB : GivesAnswers B (standardOracle B) :=
    givesAnswers_of_injective _ (taggedFamily_encode_injective _ (fun _ => cnf_encode_injective))
  have hb : ∀ x, B.value x ≤ m := by
    rintro ⟨j,x⟩
    have hi := (HomCRT.primeIndex m (hardIndex d j).val).property
    exact (sat_bound (Nat.prime_of_mem_primeFactors hi).pos x).trans
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hi))
  have heach (i : Fin m.primeFactors.card) :
      PolyTuringLe (plainProblem symbols bad (HomCRT.factor m i)) B := by
    cases hd : d i with
    | true => exact inFP_to_oracle _ _ (easy i hd) hB m hb
    | false =>
      let j := (hardIndex d).symm ⟨i,hd⟩
      have hj : (hardIndex d j).val = i := by simp [j]
      have hproj : PolyTuringLe (satProblem (HomCRT.primeIndex m i).val) B := by
        have ht := polyTuringLe_projection
          (fun j => satProblem (HomCRT.primeIndex m (hardIndex d j).val).val)
          (fun _ => cnf_encode_injective) j
        simpa only [hj] using ht
      exact PolyTuringLe.trans_bounded _ _ _ (upper i hd) hproj
        (HomCRT.primeIndex m i).val m
        (sat_bound (Nat.prime_of_mem_primeFactors (HomCRT.primeIndex m i).property).pos) hb
  constructor
  · have ht := polyTuringLe_taggedFamily B
      (fun i => plainProblem symbols bad (HomCRT.factor m i)) hB heach
    apply PolyTuringLe.trans_bounded _ _ _
      (plain_mod_to_primePowers symbols hs bad m hm) ht m m _ hb
    rintro ⟨i,x⟩
    exact (plain_bound symbols bad (HomCRT.factor_pos m i) x).trans (HomCRT.factor_le m hm i)
  · apply polyTuringLe_taggedFamily _ _
      (givesAnswers_of_injective _ (prefix_injective (input_prefix symbols hs)))
    intro j
    exact composite_hard symbols hs bad m hm (hardIndex d j).val _
      (lower (hardIndex d j).val (hardIndex d j).property)

end
end HomGraphComposite
