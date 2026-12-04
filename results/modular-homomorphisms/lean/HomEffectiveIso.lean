import HomRepresentative
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange

namespace HomTransfer.EffectiveIso

universe u

/-- All numbered finite maps, in a fixed recursive order, including empty domains. -/
def maps : (m n : ℕ) → List (Fin m → Fin n)
  | 0, _ => [Fin.elim0]
  | m + 1, n => (maps m n).flatMap fun f =>
      (List.finRange n).map fun y => Fin.cases y f

theorem mem_maps {m n : ℕ} (f : Fin m → Fin n) : f ∈ maps m n := by
  induction m with
  | zero =>
    have h : f = Fin.elim0 := funext fun x => Fin.elim0 x
    simp [maps, h]
  | succ m ih =>
    simp only [maps, List.mem_flatMap, List.mem_map]
    refine ⟨fun i => f i.succ, ih _, f 0, List.mem_finRange _, ?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Returns the first candidate with a proof that it passes the decidable test. -/
def firstWitness {α : Type*} (P : α → Prop) [DecidablePred P] :
    List α → Option {x // P x}
  | [] => none
  | x :: xs => if h : P x then some ⟨x, h⟩ else firstWitness P xs

theorem firstWitness_isSome {α : Type*} (P : α → Prop) [DecidablePred P]
    (xs : List α) : (firstWitness P xs).isSome = true ↔ ∃ x ∈ xs, P x := by
  induction xs with
  | nil => simp [firstWitness]
  | cons x xs ih =>
    by_cases h : P x
    · simp [firstWitness, h]
    · simp [firstWitness, h, ih]

variable {σ : Signature.{u}} [Fintype σ.Symbol]

/-- Explicit Boolean relational rows, on a numbered finite vertex set. -/
abbrev Rows (n : ℕ) := (r : σ.Symbol) → (Fin (σ.arity r) → Fin n) → Bool

def relations {n : ℕ} (T : Rows (σ:=σ) n) : Relations σ (Fin n) :=
  fun r t => T r t = true

def Witness {m n : ℕ} (T : Rows (σ:=σ) m) (U : Rows (σ:=σ) n)
    (fg : (Fin m → Fin n) × (Fin n → Fin m)) : Prop :=
  (∀ x, fg.2 (fg.1 x) = x) ∧ (∀ y, fg.1 (fg.2 y) = y) ∧
    ∀ r t, U r (fg.1 ∘ t) = T r t

instance witnessDecidable {m n : ℕ} (T : Rows (σ:=σ) m) (U : Rows (σ:=σ) n) :
    DecidablePred (Witness T U) := by
  intro fg
  unfold Witness
  infer_instance

def ofWitness {m n : ℕ} (T : Rows (σ:=σ) m) (U : Rows (σ:=σ) n)
    (fg : {fg // Witness T U fg}) : Iso (relations T) (relations U) :=
  ⟨⟨fg.1.1, fg.1.2, fg.2.1, fg.2.2.1⟩, fun r t => by
    change U r (fg.1.1 ∘ t) = true ↔ T r t = true
    rw [fg.2.2.2]⟩

def candidates (m n : ℕ) : List ((Fin m → Fin n) × (Fin n → Fin m)) :=
  (maps m n).flatMap fun f => (maps n m).map fun g => (f, g)

theorem mem_candidates {m n : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin m) :
    (f, g) ∈ candidates m n := by
  simp only [candidates, List.mem_flatMap, List.mem_map]
  exact ⟨f, mem_maps f, g, mem_maps g, rfl⟩

def firstIso {m n : ℕ} (T : Rows (σ:=σ) m) (U : Rows (σ:=σ) n) :
    Option (Iso (relations T) (relations U)) :=
  (firstWitness (Witness T U) (candidates m n)).map (ofWitness T U)

theorem firstIso_isSome_iff {m n : ℕ} (T : Rows (σ:=σ) m) (U : Rows (σ:=σ) n) :
    (firstIso T U).isSome = true ↔ Nonempty (Iso (relations T) (relations U)) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    exact ⟨e⟩
  · rintro ⟨e⟩
    have hw : Witness T U ((e.1 : Fin m → Fin n), (e.1.symm : Fin n → Fin m)) := by
      refine ⟨e.1.left_inv, e.1.right_inv, ?_⟩
      intro r t
      have h := e.2 r t
      change U r (e.1 ∘ t) = true ↔ T r t = true at h
      exact Bool.eq_iff_iff.mpr h
    have hs := (firstWitness_isSome (Witness T U) (candidates m n)).mpr
      ⟨_, mem_candidates _ _, hw⟩
    unfold firstIso
    cases he : firstWitness (Witness T U) (candidates m n) with
    | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hs
    | some w => rfl

/-- All induced vertex subsets, explicitly enumerated by finite binary maps. -/
def subsets (n : ℕ) : List (Finset (Fin n)) :=
  (maps n 2).map fun f => Finset.univ.filter fun x => f x = 0

theorem mem_subsets {n : ℕ} (s : Finset (Fin n)) : s ∈ subsets n := by
  apply List.mem_map.mpr
  refine ⟨(fun x => if x ∈ s then 0 else 1), mem_maps _, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x ∈ s <;> simp [hx]

/-- Number an induced subset in increasing vertex order. -/
def subsetRows {n : ℕ} (H : Rows (σ:=σ) n) (s : Finset (Fin n)) : Rows (σ:=σ) s.card :=
  fun r t => H r (fun i => (s.orderIsoOfFin rfl (t i)).val)

def subsetIso {n : ℕ} (H : Rows (σ:=σ) n) (s : Finset (Fin n)) :
    Iso (relations (subsetRows H s)) (induced (relations H) s) :=
  ⟨(s.orderIsoOfFin rfl).toEquiv, fun _ _ => Iff.rfl⟩

/-- Constructive isomorphism selector on every pair of induced subsets, including empty ones. -/
def firstInducedIso {n : ℕ} (H : Rows (σ:=σ) n) (s t : Finset (Fin n)) :
    Option (Iso (induced (relations H) s) (induced (relations H) t)) :=
  (firstIso (subsetRows H s) (subsetRows H t)).map
    fun e => (subsetIso H s).symm.trans (e.trans (subsetIso H t))

theorem firstInducedIso_isSome_iff {n : ℕ} (H : Rows (σ:=σ) n)
    (s t : Finset (Fin n)) :
    (firstInducedIso H s t).isSome = true ↔
      Nonempty (Iso (induced (relations H) s) (induced (relations H) t)) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    exact ⟨e⟩
  · rintro ⟨e⟩
    have hn : Nonempty (Iso (relations (subsetRows H s)) (relations (subsetRows H t))) :=
      ⟨(subsetIso H s).trans (e.trans (subsetIso H t).symm)⟩
    have hs := (firstIso_isSome_iff _ _).mpr hn
    unfold firstInducedIso
    cases he : firstIso (subsetRows H s) (subsetRows H t) with
    | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hs
    | some w => rfl

/-- Effective truth test; the proposition mentions the actual induced relational structures. -/
def isomorphic {n : ℕ} (H : Rows (σ:=σ) n) (s t : Finset (Fin n)) : Bool :=
  (firstInducedIso H s t).isSome

theorem isomorphic_iff {n : ℕ} (H : Rows (σ:=σ) n) (s t : Finset (Fin n)) :
    isomorphic H s t = true ↔
      Nonempty (Iso (induced (relations H) s) (induced (relations H) t)) :=
  firstInducedIso_isSome_iff H s t

/-- The first explicitly enumerated subset isomorphic to the input subset. -/
def canonical {n : ℕ} (H : Rows (σ:=σ) n) (s : Finset (Fin n)) : Finset (Fin n) :=
  ((subsets n).find? (isomorphic H s)).getD ∅

theorem canonical_iso {n : ℕ} (H : Rows (σ:=σ) n) (s : Finset (Fin n)) :
    Nonempty (Iso (induced (relations H) s) (induced (relations H) (canonical H s))) := by
  have hs : ((subsets n).find? (isomorphic H s)).isSome = true :=
    List.find?_isSome.mpr ⟨s, mem_subsets s, (isomorphic_iff H s s).mpr ⟨Iso.refl _⟩⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
  change Nonempty (Iso (induced (relations H) s)
    (induced (relations H) (((subsets n).find? (isomorphic H s)).getD ∅)))
  rw [ht]
  exact (isomorphic_iff H s t).mp (List.find?_some ht)

theorem canonical_congr {n : ℕ} (H : Rows (σ:=σ) n) {s t : Finset (Fin n)}
    (h : Nonempty (Iso (induced (relations H) s) (induced (relations H) t))) :
    canonical H s = canonical H t := by
  have hp : isomorphic H s = isomorphic H t := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [isomorphic_iff, isomorphic_iff]
    obtain ⟨e⟩ := h
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  simp only [canonical, hp]

theorem canonical_idempotent {n : ℕ} (H : Rows (σ:=σ) n) (s : Finset (Fin n)) :
    canonical H (canonical H s) = canonical H s :=
  (canonical_congr H (canonical_iso H s)).symm

/-- Deterministic distinct representatives, sorted with all smaller vertex sets first. -/
def representatives {n : ℕ} (H : Rows (σ:=σ) n) : List (Finset (Fin n)) :=
  (((subsets n).map (canonical H)).dedup).mergeSort (fun s t => s.card ≤ t.card)

theorem mem_representatives {n : ℕ} (H : Rows (σ:=σ) n) (s : Finset (Fin n)) :
    canonical H s ∈ representatives H := by
  simp only [representatives, List.mem_mergeSort, List.mem_dedup, List.mem_map]
  exact ⟨s, mem_subsets s, rfl⟩

theorem representative_canonical {n : ℕ} (H : Rows (σ:=σ) n) {s : Finset (Fin n)}
    (hs : s ∈ representatives H) : canonical H s = s := by
  simp only [representatives, List.mem_mergeSort, List.mem_dedup, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact canonical_idempotent H t

theorem representative_distinct {n : ℕ} (H : Rows (σ:=σ) n) {s t : Finset (Fin n)}
    (hs : s ∈ representatives H) (ht : t ∈ representatives H)
    (h : Nonempty (Iso (induced (relations H) s) (induced (relations H) t))) : s = t := by
  rw [← representative_canonical H hs, ← representative_canonical H ht]
  exact canonical_congr H h

#print axioms HomTransfer.EffectiveIso.firstIso_isSome_iff
#print axioms HomTransfer.EffectiveIso.firstInducedIso_isSome_iff
#print axioms HomTransfer.EffectiveIso.representative_distinct
end HomTransfer.EffectiveIso
