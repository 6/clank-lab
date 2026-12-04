import HomTransfer
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic.Ring

namespace HomTransfer

universe u v w

variable {σ : Signature.{u}} {X : Type v} {A : Type w}

abbrev Hom (S : Relations σ X) (T : Relations σ A) :=
  {f : X → A // Preserves S T f}

/-- The induced structure on a vertex subset keeps precisely the original tuples on it. -/
def induced (T : Relations σ A) (s : Finset A) : Relations σ (↥s) :=
  fun r t => T r (Subtype.val ∘ t)

private theorem mem_finsetInf {α β : Type*} [Fintype α] [DecidableEq α]
    {s : Finset β} {g : β → Finset α} {x : α} :
    x ∈ s.inf g ↔ ∀ a ∈ s, x ∈ g a := by
  simp only [← Finset.singleton_subset_iff, ← Finset.le_eq_subset, Finset.le_inf_iff]

private noncomputable def avoids (S : Relations σ X) (T : Relations σ A)
    [Fintype (Hom S T)] (a : A) : Finset (Hom S T) := by
  classical
  exact Finset.univ.filter (fun f => ∀ x, f.1 x ≠ a)

private theorem mem_avoids (S : Relations σ X) (T : Relations σ A)
    [Fintype (Hom S T)] (a : A) (f : Hom S T) :
    f ∈ avoids S T a ↔ ∀ x, f.1 x ≠ a := by
  classical
  simp [avoids]

private noncomputable def omitting (S : Relations σ X) (T : Relations σ A)
    [Fintype (Hom S T)] [DecidableEq (Hom S T)] (omitted : Finset A) : Finset (Hom S T) :=
  omitted.inf (avoids S T)

private theorem mem_omitting (S : Relations σ X) (T : Relations σ A)
    [Fintype (Hom S T)] [DecidableEq (Hom S T)] (omitted : Finset A) (f : Hom S T) :
    f ∈ omitting S T omitted ↔ ∀ x, f.1 x ∉ omitted := by
  classical
  simp only [omitting, mem_finsetInf, mem_avoids]
  constructor
  · exact fun h x hx => h (f.1 x) hx x rfl
  · intro h a ha x he
    exact h x (he.symm ▸ ha)

private noncomputable def ontoFinset (S : Relations σ X) (T : Relations σ A)
    [Fintype A] [Fintype (Hom S T)] [DecidableEq (Hom S T)] : Finset (Hom S T) :=
  (Finset.univ : Finset A).inf (fun a => (avoids S T a)ᶜ)

private theorem mem_ontoFinset (S : Relations σ X) (T : Relations σ A)
    [Fintype A] [Fintype (Hom S T)] [DecidableEq (Hom S T)] (f : Hom S T) :
    f ∈ ontoFinset S T ↔ Function.Surjective f.1 := by
  classical
  simp only [ontoFinset, mem_finsetInf, Finset.mem_univ, true_implies,
    Finset.mem_compl, mem_avoids, not_forall, not_not, Function.Surjective]

private noncomputable def ontoEquiv (S : Relations σ X) (T : Relations σ A)
    [Fintype A] [Fintype (Hom S T)] [DecidableEq (Hom S T)] :
    ↥(ontoFinset S T) ≃ SurjHom S T where
  toFun f := ⟨f.1.1, f.1.2, (mem_ontoFinset S T f.1).1 f.2⟩
  invFun f := ⟨⟨f.1, f.2.1⟩, (mem_ontoFinset S T _).2 f.2.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Maps avoiding an omitted set are the maps into its induced complement. -/
private noncomputable def omittingEquiv (S : Relations σ X) (T : Relations σ A)
    [Fintype A] [Fintype (Hom S T)] [DecidableEq (Hom S T)] [DecidableEq A]
    (omitted : Finset A) :
    ↥(omitting S T omitted) ≃ Hom S (induced T (Finset.univ \ omitted)) where
  toFun f :=
    ⟨fun x => ⟨f.1.1 x, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (mem_omitting S T omitted f.1).1 f.2 x⟩⟩, f.1.2⟩
  invFun f :=
    ⟨⟨Subtype.val ∘ f.1, f.2⟩, (mem_omitting S T omitted _).2
      (fun x => (Finset.mem_sdiff.mp (f.1 x).2).2)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private noncomputable def univEquiv (S : Relations σ X) (T : Relations σ A) [Fintype A] :
    Hom S (induced T Finset.univ) ≃ Hom S T where
  toFun f := ⟨Subtype.val ∘ f.1, f.2⟩
  invFun f := ⟨fun x => ⟨f.1 x, Finset.mem_univ _⟩, f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem card_finset {α : Type*} (s : Finset α) : Nat.card ↥s = s.card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The alternating proper induced counts, with one term per omitted nonempty vertex set. -/
noncomputable def properContribution (S : Relations σ X) (T : Relations σ A)
    [Fintype A] [DecidableEq A] : ℤ :=
  ∑ omitted ∈ ((Finset.univ : Finset A).powerset.erase ∅),
    (-1 : ℤ) ^ omitted.card * (Nat.card (Hom S (induced T (Finset.univ \ omitted))) : ℤ)

/-- The term omitting no vertices is the original homomorphism count. -/
theorem surj_eq_hom_add_proper (S : Relations σ X) (T : Relations σ A)
    [Fintype X] [Fintype A] [DecidableEq A] :
    (Nat.card (SurjHom S T) : ℤ) = (Nat.card (Hom S T) : ℤ) + properContribution S T := by
  classical
  letI : Fintype (Hom S T) := Fintype.ofFinite _
  have h : ((ontoFinset S T).card : ℤ) =
      ∑ omitted ∈ (Finset.univ : Finset A).powerset,
        (-1 : ℤ) ^ omitted.card * ((omitting S T omitted).card : ℤ) := by
    simpa only [ontoFinset, omitting] using
      Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset A) (avoids S T)
  have hleft := (card_finset (ontoFinset S T)).symm.trans (Nat.card_congr (ontoEquiv S T))
  have hright (omitted : Finset A) := (card_finset (omitting S T omitted)).symm.trans
    (Nat.card_congr (omittingEquiv S T omitted))
  simp only [hleft, hright] at h
  rw [h, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset (Finset.univ : Finset A))]
  have he : Nat.card (Hom S (induced T (Finset.univ \ ∅))) = Nat.card (Hom S T) :=
    (congrArg (fun vertices : Finset A => Nat.card (Hom S (induced T vertices)))
      Finset.sdiff_empty).trans (Nat.card_congr (univEquiv S T))
  simp only [Finset.card_empty, pow_zero, one_mul, he]
  exact add_comm (properContribution S T) (Nat.card (Hom S T) : ℤ)

/-- All summands in the carry use fewer vertices than the current template. -/
theorem properContribution_card_lt [Fintype A] [DecidableEq A] {omitted : Finset A}
    (h : omitted ∈ (Finset.univ : Finset A).powerset.erase ∅) :
    Nat.card ↥((Finset.univ : Finset A) \ omitted) < Nat.card A := by
  rw [card_finset, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.subset_univ _)
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1))

/-- The additive period of a coefficient multiplied by the automorphism count modulo q. -/
def coefficientPeriod (q autCount : ℕ) : ℕ := q / q.gcd autCount

theorem coefficientPeriod_pos {q : ℕ} (hq : 0 < q) (autCount : ℕ) :
    0 < coefficientPeriod q autCount :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)

theorem coefficientPeriod_mul_dvd (q autCount : ℕ) :
    q ∣ coefficientPeriod q autCount * autCount := by
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right q autCount
  refine ⟨k, ?_⟩
  calc
    coefficientPeriod q autCount * autCount =
        coefficientPeriod q autCount * (q.gcd autCount * k) :=
      congrArg (coefficientPeriod q autCount * ·) hk
    _ = q * k := by
      rw [← Nat.mul_assoc]
      unfold coefficientPeriod
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left q autCount)]

/-- Equality of weighted diagonals forces equality of their least coefficient residues. -/
theorem coefficient_remainders_eq {q autCount c d : ℕ} (hq : 0 < q)
    (h : Nat.ModEq q (c * autCount) (d * autCount)) :
    c % coefficientPeriod q autCount = d % coefficientPeriod q autCount :=
  h.cancel_right_div_gcd hq

/-- Among least coefficient residues, exactly zero gives a vanishing weighted diagonal. -/
theorem coefficient_weight_dvd_iff_zero {q autCount c : ℕ} (hq : 0 < q)
    (hc : c < coefficientPeriod q autCount) :
    q ∣ c * autCount ↔ c = 0 := by
  constructor
  · intro hd
    have h : Nat.ModEq q (c * autCount) (0 * autCount) := by
      simpa only [Nat.zero_mul] using Nat.modEq_zero_iff_dvd.mpr hd
    simpa only [Nat.mod_eq_of_lt hc, Nat.zero_mod] using coefficient_remainders_eq hq h
  · rintro rfl
    simp

/-- Retain the least residue modulo q/gcd(q, |Aut(T)|), carrying the remainder
to proper induced substructures while preserving evaluation modulo q. -/
theorem normalize_coefficient (S : Relations σ X) (T : Relations σ A)
    [Fintype X] [Fintype A] [DecidableEq A] (q c : ℕ) :
    let period := coefficientPeriod q (Nat.card (Iso T T))
    let retained := c % period
    let carry := period * (c / period)
    Int.ModEq (q : ℤ) ((c : ℤ) * Nat.card (Hom S T))
      ((retained : ℤ) * Nat.card (Hom S T) - (carry : ℤ) * properContribution S T) := by
  dsimp only
  let period := coefficientPeriod q (Nat.card (Iso T T))
  let retained := c % period
  let carry := period * (c / period)
  let hcount := Nat.card (Hom S T)
  let scount := Nat.card (SurjHom S T)
  change Int.ModEq (q : ℤ) ((c : ℤ) * hcount)
    ((retained : ℤ) * hcount - (carry : ℤ) * properContribution S T)
  have hc : (retained : ℤ) + (carry : ℤ) = (c : ℤ) := by
    exact_mod_cast Nat.mod_add_div c period
  have hsurj : (scount : ℤ) = (hcount : ℤ) + properContribution S T :=
    surj_eq_hom_add_proper S T
  have hd : q ∣ carry * scount := by
    obtain ⟨k, hk⟩ := auto_card_dvd_surjHom_card S T
    change q ∣ (period * (c / period)) * Nat.card (SurjHom S T)
    rw [hk]
    have hr : (period * (c / period)) * (Nat.card (Iso T T) * k) =
        (period * Nat.card (Iso T T)) * (c / period * k) := by ac_rfl
    rw [hr]
    exact dvd_mul_of_dvd_left (coefficientPeriod_mul_dvd q _) _
  have hz : Int.ModEq (q : ℤ) ((carry : ℤ) * scount) 0 := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact_mod_cast hd
  have he : (c : ℤ) * hcount = (retained : ℤ) * hcount -
      (carry : ℤ) * properContribution S T + (carry : ℤ) * scount := by
    rw [hsurj, ← hc]
    ring
  rw [he]
  simpa only [add_zero] using (Int.ModEq.refl (_ : ℤ)).add hz

end HomTransfer

#print axioms HomTransfer.surj_eq_hom_add_proper
#print axioms HomTransfer.properContribution_card_lt
#print axioms HomTransfer.coefficientPeriod_pos
#print axioms HomTransfer.coefficientPeriod_mul_dvd
#print axioms HomTransfer.coefficient_remainders_eq
#print axioms HomTransfer.normalize_coefficient
#print axioms HomTransfer.coefficient_weight_dvd_iff_zero
