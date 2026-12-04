import HomNormalized
import Mathlib.Data.Fintype.Perm

namespace HomTransfer.EffectiveNormalization

universe u w

/-- Finite arithmetic input, in the representative table's fixed descending order. -/
structure Data (n : ℕ) where
  automorphisms : Fin n → ℕ
  omissionWeight : Fin n → Fin n → ℤ

namespace Data
variable {n : ℕ} (d : Data n)

def period (q : ℕ) (i : Fin n) : ℕ := coefficientPeriod q (d.automorphisms i)

def step (q : ℕ) (i : Fin n) (c : Fin n → ℤ) (j : Fin n) : ℤ :=
  let a := RepresentativeTable.canonical q (c i)
  let p := d.period q i
  c j + (if j = i then (a % p : ℕ) - c i else 0) -
    ((p * (a / p) : ℕ) : ℤ) * d.omissionWeight i j

def sweep (q : ℕ) : (k : ℕ) → k ≤ n → (Fin n → ℤ) → Fin n → ℤ
  | 0, _, c => c
  | k + 1, hk, c => sweep q k (Nat.le_of_succ_le hk)
      (d.step q ⟨k, hk⟩ c)

def normalize (q : ℕ) (c : Fin n → ℤ) : Fin n → ℤ := d.sweep q n le_rfl c

def coefficients (q : ℕ) (c : Fin n → ℤ) : List ℤ := List.ofFn (d.normalize q c)

/-- This finite support test is executable, with no choice of a preselected host. -/
def survivor (q : ℕ) (c : Fin n → ℤ) (i : Fin n) : Bool :=
  decide (0 < d.normalize q c i)

/-- Any finite host classification can be checked at all and only surviving indices. -/
def allSurvivors (q : ℕ) (c : Fin n → ℤ) (good : Fin n → Bool) : Bool :=
  decide (∀ i, d.survivor q c i = true → good i = true)

theorem allSurvivors_iff (q : ℕ) (c : Fin n → ℤ) (good : Fin n → Bool) :
    d.allSurvivors q c good = true ↔ ∀ i, 0 < d.normalize q c i → good i = true := by
  simp [allSurvivors, survivor]

theorem coefficients_length (q : ℕ) (c : Fin n → ℤ) :
    (d.coefficients q c).length = n := by simp [coefficients]

end Data

variable {σ : Signature.{u}} {n : ℕ}

/-- Certification compares finite input integers to the pure mathematical table. -/
structure Certifies (d : Data n) (tab : RepresentativeTable.{u,w} σ n) : Prop where
  automorphisms : ∀ i, d.automorphisms i =
    Nat.card (Iso (tab.template i).relations (tab.template i).relations)
  omissionWeight : ∀ i j, d.omissionWeight i j = tab.mergedWeight i j

namespace Certifies
variable {d : Data n} {tab : RepresentativeTable.{u,w} σ n} (h : Certifies d tab)
include h

theorem step_eq (q : ℕ) (i : Fin n) (c : Fin n → ℤ) :
    d.step q i c = tab.step q i c := by
  funext j
  simp only [Data.step, Data.period, RepresentativeTable.step, RepresentativeTable.period,
    h.automorphisms, h.omissionWeight]

theorem sweep_eq (q : ℕ) (k : ℕ) (hk : k ≤ n) (c : Fin n → ℤ) :
    d.sweep q k hk c = tab.sweep q k hk c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [Data.sweep, RepresentativeTable.sweep, h.step_eq]
    exact ih _ _

theorem normalize_eq (q : ℕ) (c : Fin n → ℤ) :
    d.normalize q c = tab.sweep q n le_rfl c := h.sweep_eq q n le_rfl c

theorem survivor_eq (q : ℕ) (c : Fin n → ℤ) (i : Fin n) :
    d.survivor q c i = true ↔ 0 < tab.sweep q n le_rfl c i := by
  simp only [Data.survivor, decide_eq_true_eq, h.normalize_eq]

end Certifies

/-- For an effective finite representative table, the arithmetic data itself is computed:
automorphisms are enumerated and all nonempty omissions contribute with their signs. -/
def ofTable [Fintype σ.Symbol] (tab : RepresentativeTable.{u,w} σ n)
    [dec : ∀ i r t, Decidable ((tab.template i).relations r t)] : Data n where
  automorphisms i := by
    letI (r : σ.Symbol) (t : Fin (σ.arity r) → (tab.template i).Vertex) :
        Decidable ((tab.template i).relations r t) := dec i r t
    exact Fintype.card (Iso (tab.template i).relations (tab.template i).relations)
  omissionWeight i j := ∑ omitted : (tab.template i).Omitted,
    if tab.representative i omitted = j then (-1 : ℤ) ^ omitted.1.card else 0

theorem ofTable_certifies [Fintype σ.Symbol] (tab : RepresentativeTable.{u,w} σ n)
    [dec : ∀ i r t, Decidable ((tab.template i).relations r t)] :
    Certifies (ofTable tab) tab where
  automorphisms i := by simp only [ofTable, Nat.card_eq_fintype_card]
  omissionWeight i j := by rfl

/-- Exact comparison of the finite Boolean classification test with the pure sweep. -/
theorem ofTable_allSurvivors_iff [Fintype σ.Symbol]
    (tab : RepresentativeTable.{u,w} σ n)
    [dec : ∀ i r t, Decidable ((tab.template i).relations r t)]
    (q : ℕ) (c : Fin n → ℤ) (good : Fin n → Bool) :
    (ofTable tab).allSurvivors q c good = true ↔
      ∀ i, 0 < tab.sweep q n le_rfl c i → good i = true := by
  rw [Data.allSurvivors_iff, (ofTable_certifies tab).normalize_eq]

/-- The comparison uses exactly HomNormalized's indices and initial full-host coefficient.
This is conditional on a certified effective table, not a claim that the quotient-based
allInducedByTuples construction is executable. -/
theorem normalizedCoefficient_eq [Fintype σ.Symbol] {A : Type} [Fintype A]
    (H : Relations σ A) (q : ℕ) (d : Data (numInduced H))
    (h : Certifies d (allInducedByTuples H)) :
    d.normalize q (RepresentativeTable.unitCoefficient
      (inducedIndex H (classTotalTuples H) Finset.univ)) = normalizedCoefficient H q := by
  exact h.normalize_eq q _

#print axioms HomTransfer.EffectiveNormalization.Certifies.normalize_eq
#print axioms HomTransfer.EffectiveNormalization.ofTable_certifies
#print axioms HomTransfer.EffectiveNormalization.ofTable_allSurvivors_iff
#print axioms HomTransfer.EffectiveNormalization.normalizedCoefficient_eq
end HomTransfer.EffectiveNormalization
