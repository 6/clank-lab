import HomEffectiveIso
import HomEffectiveNormalization
import HomUnique

namespace HomTransfer.EffectiveIso

universe u
variable {σ : Signature.{u}} [Fintype σ.Symbol] {n : ℕ}
variable (H : Rows (σ:=σ) n)

theorem canonical_card (s : Finset (Fin n)) : (canonical H s).card = s.card := by
  obtain ⟨e⟩ := canonical_iso H s
  have hc := Nat.card_congr e.1
  simpa only [natCard_finset] using hc.symm

theorem representatives_nodup : (representatives H).Nodup := by
  exact (List.nodup_dedup _).mergeSort

theorem representatives_sorted :
    (representatives H).Pairwise (fun s t => s.card ≤ t.card) := by
  simpa only [decide_eq_true_eq] using
    (List.sorted_mergeSort (le := fun (s t : Finset (Fin n)) => decide (s.card ≤ t.card))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at *
        exact Nat.le_trans hab hbc)
      (fun a b => by
        simpa only [Bool.or_eq_true, decide_eq_true_eq] using Nat.le_total a.card b.card)
      (((subsets n).map (canonical H)).dedup))

def index (s : Finset (Fin n)) : Fin (representatives H).length :=
  ⟨(representatives H).idxOf (canonical H s),
    List.idxOf_lt_length (mem_representatives H s)⟩

def indexed (i : Fin (representatives H).length) : Finset (Fin n) :=
  (representatives H).get i

theorem indexed_index (s : Finset (Fin n)) : indexed H (index H s) = canonical H s :=
  List.idxOf_get _

theorem index_indexed (i : Fin (representatives H).length) : index H (indexed H i) = i := by
  apply Fin.ext
  change (representatives H).idxOf (canonical H ((representatives H).get i)) = i.val
  rw [representative_canonical H (List.get_mem _ _)]
  exact List.get_idxOf (representatives_nodup H) i

theorem indexed_card_mono {i j : Fin (representatives H).length} (hij : i ≤ j) :
    (indexed H i).card ≤ (indexed H j).card := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact List.pairwise_iff_getElem.mp (representatives_sorted H)
      i.val j.val i.isLt j.isLt hlt
  · exact le_rfl

theorem index_lt_of_card_lt {s t : Finset (Fin n)} (h : s.card < t.card) :
    (index H s).val < (index H t).val := by
  by_contra hh
  have hi : index H t ≤ index H s := Nat.le_of_not_gt hh
  have hc := indexed_card_mono H hi
  rw [indexed_index, indexed_index, canonical_card, canonical_card] at hc
  exact (Nat.not_le_of_gt h) hc

/-- Chosen isomorphisms are retrieved from the executable finite-map search. -/
def canonicalIso (s : Finset (Fin n)) :
    Iso (induced (relations H) s) (induced (relations H) (indexed H (index H s))) :=
  (firstInducedIso H s (indexed H (index H s))).get (by
    apply (firstInducedIso_isSome_iff H _ _).mpr
    rw [indexed_index]
    exact canonical_iso H s)

/-- Flattening an induced subset is computable in both directions. -/
def flattenIsoEffective {s : Finset (Fin n)} (t : Finset (↥s)) :
    Iso (induced (induced (relations H) s) t) (induced (relations H) (flattenSubset t)) := by
  let forward : ↥t → ↥(flattenSubset t) := fun x =>
    ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  let backward : ↥(flattenSubset t) → ↥t := fun x =>
    ⟨⟨x.val, by
        obtain ⟨a, ha, ea⟩ := Finset.mem_map.mp x.property
        simpa only [← ea] using a.property⟩, by
      obtain ⟨a, ha, ea⟩ := Finset.mem_map.mp x.property
      have he : (⟨x.val, by simpa only [← ea] using a.property⟩ : ↥s) = a := Subtype.ext ea.symm
      simpa only [he] using ha⟩
  exact ⟨⟨forward, backward, fun _ => Subtype.ext (Subtype.ext rfl),
    fun _ => Subtype.ext rfl⟩, fun _ _ => Iff.rfl⟩

def template (i : Fin (representatives H).length) : Template σ where
  Vertex := ↥(indexed H i)
  relations := induced (relations H) (indexed H i)

def omittedSubset (i : Fin (representatives H).length) (o : (template H i).Omitted) :
    Finset (Fin n) := flattenSubset (Finset.univ \ o.val)

/-- A fully effective ordered representative table constructed from the numbered host rows. -/
def table : RepresentativeTable σ (representatives H).length where
  template := template H
  representative i o := index H (omittedSubset H i o)
  before i o := by
    have hc : (omittedSubset H i o).card < (indexed H i).card := by
      rw [omittedSubset, flattenSubset_card]
      have hh := properContribution_card_lt o.property
      simpa only [template, natCard_finset] using hh
    have hi := index_lt_of_card_lt H hc
    simpa only [index_indexed] using hi
  inducedIso i o :=
    (flattenIsoEffective H (Finset.univ \ o.val)).trans (canonicalIso H (omittedSubset H i o))
  distinct i j h := by
    have he := representative_distinct H (List.get_mem _ _) (List.get_mem _ _) h
    exact (List.nodup_iff_injective_get.mp (representatives_nodup H)) he

instance tableRelationsDecidable (i : Fin (representatives H).length) (r : σ.Symbol)
    (t : Fin (σ.arity r) → ((table H).template i).Vertex) :
    Decidable (((table H).template i).relations r t) := inferInstanceAs
      (Decidable (H r (fun k => (t k).val) = true))

/-- All arithmetic input is now computed from the original host rows alone. -/
def arithmeticData : EffectiveNormalization.Data (representatives H).length :=
  EffectiveNormalization.ofTable (table H)

theorem arithmeticData_certifies :
    EffectiveNormalization.Certifies (arithmeticData H) (table H) :=
  EffectiveNormalization.ofTable_certifies (table H)

def normalCoefficients (q : ℕ) : Fin (representatives H).length → ℤ :=
  (arithmeticData H).normalize q (RepresentativeTable.unitCoefficient (index H Finset.univ))

/-- Host-only precomputation output, as a finite list of explicit subsets and coefficients. -/
def spectrum (q : ℕ) : List (Finset (Fin n) × ℤ) :=
  ((List.finRange (representatives H).length).filter
    fun i => decide (0 < normalCoefficients H q i)).map
      fun i => (indexed H i, normalCoefficients H q i)

/-- Given any computable finite row-classifier, its joint survivor test is executable
from H,p,a alone. No fixed-host advice or target preselection is an input. -/
def hostDecision (p a : ℕ) (good : Finset (Fin n) → Bool) : Bool :=
  (arithmeticData H).allSurvivors (p^a)
    (RepresentativeTable.unitCoefficient (index H Finset.univ)) (fun i => good (indexed H i))

theorem normalCoefficients_eq (q : ℕ) :
    normalCoefficients H q = (table H).sweep q (representatives H).length le_rfl
      (RepresentativeTable.unitCoefficient (index H Finset.univ)) :=
  (arithmeticData_certifies H).normalize_eq q _

theorem hostDecision_iff (p a : ℕ) (good : Finset (Fin n) → Bool) :
    hostDecision H p a good = true ↔
      ∀ i, 0 < normalCoefficients H (p^a) i → good (indexed H i) = true := by
  exact EffectiveNormalization.Data.allSurvivors_iff _ _ _ _

theorem normalCoefficients_normal_form {q : ℕ} (hq : 0 < q)
    {X : Type*} [Fintype X] (S : Relations σ X) :
    Int.ModEq (q : ℤ) ((table H).evaluation S (normalCoefficients H q))
      (Nat.card (Hom S (relations H)) : ℤ) ∧
    ∀ i, (table H).InRange q (normalCoefficients H q) i := by
  rw [normalCoefficients_eq]
  have hr := (table H).sweep_normal_form S hq
    (RepresentativeTable.unitCoefficient (index H Finset.univ))
  have he : (table H).evaluation S (RepresentativeTable.unitCoefficient (index H Finset.univ)) =
      (Nat.card (Hom S (relations H)) : ℤ) := by
    simp only [RepresentativeTable.evaluation, RepresentativeTable.unitCoefficient,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact congrArg Int.ofNat (((canonicalIso H Finset.univ).symm.trans
      (fullSubsetIso (relations H))).hom_card S)
  rw [he] at hr
  exact hr

/-- The output is the unique canonical-range vector for the host's complete hom-count
function, in this deterministic representative order. This supplies ordering-independent
meaning without relying on the noncomputable old quotient representatives. -/
theorem normalCoefficients_unique {q : ℕ} (hq : 0 < q)
    (c : Fin (representatives H).length → ℤ)
    (hc : ∀ i, (table H).InRange q c i)
    (he : ∀ (X : Type) [Finite X] (S : Relations σ X),
      Int.ModEq (q : ℤ) ((table H).evaluation S c) (Nat.card (Hom S (relations H)) : ℤ)) :
    normalCoefficients H q = c := by
  apply (table H).reduced_coefficients_unique hq
    (normalCoefficients H q) c
    (normalCoefficients_normal_form H hq (fun r (_ : Fin (σ.arity r) → Fin 0) => False)).2 hc
  intro X hX S
  letI : Fintype X := Fintype.ofFinite X
  exact (normalCoefficients_normal_form H hq S).1.trans (he X S).symm

#print axioms HomTransfer.EffectiveIso.table
#print axioms HomTransfer.EffectiveIso.hostDecision_iff
#print axioms HomTransfer.EffectiveIso.normalCoefficients_normal_form
#print axioms HomTransfer.EffectiveIso.normalCoefficients_unique
end HomTransfer.EffectiveIso
