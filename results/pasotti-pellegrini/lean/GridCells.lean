import GridAllocation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Binary cells of an odd grid

A coordinate is either absent (the central symbol), or has a pair index
and a sign. A cell fixes all pair indices. Its signs range over the
powerset of the occupied coordinates. Matching records the multiset of
endpoints, so gluing matchings preserves exact coverage.
-/

namespace GridParity
open Finset

variable {I X Y : Type*}

def Matching (R : I → X → X → Prop) (V : Multiset X) (m : Multiset I) : Prop :=
  ∃ E : Multiset (X × X), V = E.map Prod.fst + E.map Prod.snd ∧
    Multiset.Rel (fun i p => R i p.1 p.2) m E

variable {R : I → X → X → Prop} {V W : Multiset X} {m n : Multiset I}

theorem Matching.empty : Matching R 0 0 := ⟨0, by simp, .zero⟩

theorem Matching.edge {i : I} {x y : X} (h : R i x y) :
    Matching R ({x} + {y}) {i} :=
  ⟨{(x,y)}, by simp, .cons h .zero⟩

theorem Matching.add (h : Matching R V m) (k : Matching R W n) :
    Matching R (V + W) (m + n) := by
  obtain ⟨E, rfl, he⟩ := h
  obtain ⟨F, rfl, hf⟩ := k
  refine ⟨E + F, ?_, he.add hf⟩
  rw [Multiset.map_add, Multiset.map_add]
  ac_rfl

theorem Matching.map {S : I → Y → Y → Prop} (h : Matching R V m)
    (f : X → Y) (hf : ∀ i x y, R i x y → S i (f x) (f y)) : Matching S (V.map f) m := by
  obtain ⟨E, rfl, he⟩ := h
  refine ⟨E.map (Prod.map f f), ?_, Multiset.rel_map_right.mpr ?_⟩
  · simp [Multiset.map_map]
  · exact he.mono fun i _ p _ h => hf i p.1 p.2 h

variable [DecidableEq I]

def bitEdge (i : I) (x y : Finset I) : Prop := ∀ k, k ≠ i → (k ∈ x ↔ k ∈ y)

/-- Statement to be supplied by the binary determinant argument. -/
def Binary (I : Type*) [DecidableEq I] : Prop :=
  ∀ (s : Finset I), 2 ≤ s.card → ∀ w : Multiset I,
    w.card = 2 ^ (s.card - 2) → (∀ i ∈ w, i ∈ s) →
    Matching bitEdge s.powerset.val (w + w)

variable [Fintype I] {b : I → ℕ}

abbrev Cell (b : I → ℕ) := ∀ i, Option (Fin (b i))
abbrev Point (b : I → ℕ) := ∀ i, Option (Fin (b i) × Bool)

def support (c : Cell b) : Finset I := univ.filter fun i => c i ≠ none

def vertex (c : Cell b) (t : Finset I) : Point b :=
  fun i => (c i).map fun a => (a, decide (i ∈ t))

def vertices (c : Cell b) : Multiset (Point b) :=
  (support c).powerset.val.map (vertex c)

def axis (i : I) (x y : Point b) : Prop := ∀ k, k ≠ i → x k = y k

def credit (s : Finset I) : Multiset I :=
  if s.card = 1 then s.val else 0

def units (s : Finset I) : Multiset (Finset I) :=
  if 2 ≤ s.card then Multiset.replicate (2 ^ (s.card - 2)) s else 0

def credits (p : Multiset (Cell b)) : Multiset I := p.bind (fun c => credit (support c))

def stock (p : Multiset (Cell b)) : Multiset (Finset I) := p.bind (fun c => units (support c))

omit [Fintype I] in
lemma power_one (i : I) :
    ({i} : Finset I).powerset.val = {∅} + ({({i} : Finset I)} : Multiset _) := by
  have he : ({i} : Finset I).powerset = {∅, {i}} := by
    rw [show ({i} : Finset I) = insert i ∅ by rfl, powerset_insert, powerset_empty]
    simp
  rw [he, insert_val_of_notMem (by simp), singleton_val, Multiset.singleton_add]

omit [Fintype I] in
lemma power_two {i j : I} (h : i ≠ j) :
    ({i,j} : Finset I).powerset.val =
      {∅} + ({({j} : Finset I)} + ({({i} : Finset I)} +
        ({({i,j} : Finset I)} : Multiset (Finset I)))) := by
  have he : ({i,j} : Finset I).powerset = {∅, {j}, {i}, {i,j}} := by
    rw [show ({i,j} : Finset I) = insert i (insert j ∅) by rfl,
      powerset_insert, powerset_insert, powerset_empty]
    ext s
    simp
    tauto
  have h₀ : (∅ : Finset I) ≠ {i,j} := fun he => by
    have := congrArg Finset.card he
    simp [h] at this
  have h₁ : ({j} : Finset I) ≠ {i,j} := fun he => by
    have := congrArg Finset.card he
    simp [h] at this
  have h₂ : ({i} : Finset I) ≠ {i,j} := fun he => by
    have := congrArg Finset.card he
    simp [h] at this
  rw [he, insert_val_of_notMem (by simp [h₀]), insert_val_of_notMem (by simp [h₁, h.symm]),
    insert_val_of_notMem (by simp [h₂]), singleton_val]
  simp only [Multiset.singleton_add]

omit [Fintype I] in
theorem vertex_axis (c : Cell b) (i : I) (x y : Finset I) (h : bitEdge i x y) :
    axis i (vertex c x) (vertex c y) := by
  intro k hk
  simp [vertex, h k hk]

theorem fill_cell (binary : Binary I) (c : Cell b) (hne : (support c).Nonempty)
    (w : Multiset I) (h : Multiset.Rel (fun s i => i ∈ s) (units (support c)) w) :
    Matching axis (vertices c) (credit (support c) + (w + w)) := by
  have hpos := card_pos.mpr hne
  unfold units at h
  unfold vertices credit
  by_cases hs : (support c).card = 1
  · rw [ite_eq_right (by omega), Multiset.rel_zero_left] at h
    obtain ⟨i, hi⟩ := card_eq_one.mp hs
    rw [ite_eq_left hs, hi, power_one, h, singleton_val, add_zero, add_zero,
      Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton]
    exact .edge (vertex_axis c i ∅ {i} (by intro k hk; simp [hk]))
  have htwo : 2 ≤ (support c).card := by omega
  rw [ite_eq_left htwo] at h
  rw [ite_eq_right hs, zero_add]
  have hw : ∀ i ∈ w, i ∈ support c := by
    intro i hi
    obtain ⟨s, hs', hi'⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr h) hi
    exact Multiset.eq_of_mem_replicate hs' ▸ (show i ∈ s from hi')
  have hc := (Multiset.card_eq_card_of_rel h).symm.trans (Multiset.card_replicate _ _)
  exact (binary _ htwo w hc hw).map (vertex c) (vertex_axis c)

theorem fill_even (binary : Binary I) (p : Multiset (Cell b))
    (hne : ∀ c ∈ p, (support c).Nonempty) (w : Multiset I)
    (h : Multiset.Rel (fun s i => i ∈ s) (stock p) w) :
    Matching axis (p.bind vertices) (credits p + (w + w)) := by
  induction p using Multiset.induction_on generalizing w with
  | empty =>
    have : w = 0 := by simpa [stock] using h
    simpa [this, credits] using (Matching.empty (R := axis (b := b)))
  | @cons c p ih =>
    rw [stock, Multiset.cons_bind] at h
    obtain ⟨u, v, hu, hv, rfl⟩ := Multiset.rel_add_left.mp h
    have h₁ := fill_cell binary c (hne c (by simp)) u hu
    have h₂ := ih (fun d hd => hne d (by simp [hd])) v hv
    rw [Multiset.cons_bind, credits, Multiset.cons_bind]
    convert h₁.add h₂ using 1
    unfold credits
    ac_rfl

end GridParity
