import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic

/- In the anchor application take rows in increasing order and columns
   in decreasing order. True means change the first coordinate. -/
namespace TwoAnchors
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {E F : Finset (α × β)}

def Move (row : Bool) (p q : α × β) : Prop :=
  if row then p.1 < q.1 ∧ p.2 = q.2 else p.1 = q.1 ∧ p.2 < q.2

def Stair (E : Finset (α × β)) (p : α × β) (row : Bool) : ℕ → Prop
  | 0 => p ∈ E
  | k+1 => p ∈ E ∧ ∃ q, Move row p q ∧ Stair E q (!row) k

theorem Stair.extend {p : α × β} {row : Bool} {k : ℕ}
    (h : Stair F p row k) (hs : F ⊆ E)
    (hn : ∀ p ∈ F, ∀ b, ∃ q ∈ E, Move b p q) :
    Stair E p row (k+1) := by
  induction k generalizing p row with
  | zero =>
    change p ∈ F at h
    obtain ⟨q, hq, hm⟩ := hn p h row
    exact ⟨hs h, q, hm, hq⟩
  | succ k ih =>
    obtain ⟨hp, q, hm, hq⟩ := h
    exact ⟨hs hp, q, hm, ih hq⟩

theorem peel (A : Finset α) (B : Finset β)
    (hs : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B) :
    ∃ F ⊆ E, E.card ≤ F.card + (A.card + B.card) ∧
      ∀ p ∈ F, ∀ b, ∃ q ∈ E, Move b p q := by
  classical
  let last (b : Bool) := E.filter fun p => ¬ ∃ q ∈ E, Move b p q
  have ha : (last false).card ≤ A.card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp ↦ (hs p (mem_filter.mp hp).1).1) ?_
    intro p hp q hq he
    obtain ⟨hp', np⟩ := mem_filter.mp hp
    obtain ⟨hq', nq⟩ := mem_filter.mp hq
    exact Prod.ext he (le_antisymm
      (le_of_not_gt fun h => nq ⟨p, hp', he.symm, h⟩)
      (le_of_not_gt fun h => np ⟨q, hq', he, h⟩))
  have hb : (last true).card ≤ B.card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp ↦ (hs p (mem_filter.mp hp).1).2) ?_
    intro p hp q hq he
    obtain ⟨hp', np⟩ := mem_filter.mp hp
    obtain ⟨hq', nq⟩ := mem_filter.mp hq
    exact Prod.ext (le_antisymm
      (le_of_not_gt fun h => nq ⟨p, hp', h, he.symm⟩)
      (le_of_not_gt fun h => np ⟨q, hq', h, he⟩)) he
  let D := last false ∪ last true
  have hd : D ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard : D.card ≤ A.card + B.card :=
    (card_union_le _ _).trans (Nat.add_le_add ha hb)
  refine ⟨E \ D, sdiff_subset, ?_, ?_⟩
  · exact (card_sdiff_add_card_eq_card hd).symm.le.trans (Nat.add_le_add_left hcard _)
  intro p hp b
  obtain ⟨he, nd⟩ := mem_sdiff.mp hp
  by_contra no
  have hh : p ∈ last b := mem_filter.mpr ⟨he, no⟩
  apply nd
  cases b
  · exact mem_union.mpr (Or.inl hh)
  · exact mem_union.mpr (Or.inr hh)

/-- There is a staircase with k moves (k+1 edges) for each choice
    of first move, and even a common starting edge. -/
theorem staircase (A : Finset α) (B : Finset β) (k : ℕ)
    (hs : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B)
    (hc : k * (A.card + B.card) < E.card) :
    ∃ p, ∀ b, Stair E p b k := by
  induction k generalizing E with
  | zero =>
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hc)
    exact ⟨p, fun _ ↦ hp⟩
  | succ k ih =>
    obtain ⟨F, fs, bound, hn⟩ := peel A B hs
    rw [Nat.succ_mul] at hc
    obtain ⟨p, hp⟩ := ih (E := F) (fun x hx => hs x (fs hx)) (by omega)
    exact ⟨p, fun b => (hp b).extend fs hn⟩

/-- The actual sequence of edges. -/
def phase (b : Bool) : ℕ → Bool
  | 0 => b
  | i + 1 => !(phase b i)

theorem phase_flip (b : Bool) (i : ℕ) : phase (!b) i = !(phase b i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [phase, ih]

structure Walk (E : Finset (α × β)) (b : Bool) (k : ℕ) where
  edges : ℕ → α × β
  mem : ∀ i ≤ k, edges i ∈ E
  step : ∀ i < k, Move (phase b i) (edges i) (edges (i+1))

theorem Stair.toWalk {b : Bool} {k : ℕ} {p : α × β}
    (h : Stair E p b k) : ∃ w : Walk E b k, w.edges 0 = p := by
  induction k generalizing b p with
  | zero =>
    exact ⟨⟨fun _ ↦ p, fun _ _ ↦ h, fun _ hi ↦ by omega⟩, rfl⟩
  | succ k ih =>
    obtain ⟨hp, q, hm, hq⟩ := h
    obtain ⟨w, hw⟩ := ih hq
    let seq := fun i ↦ match i with
      | 0 => p
      | i+1 => w.edges i
    refine ⟨⟨seq, ?_, ?_⟩, rfl⟩
    · rintro (_ | i) hi
      · exact hp
      · exact w.mem i (by omega)
    · rintro (_ | i) hi
      · change Move b p (w.edges 0)
        rwa [hw]
      · change Move (!(phase b i)) (w.edges i) (w.edges (i+1))
        rw [← phase_flip]
        exact w.step i (by omega)

variable {b : Bool} {k i j : ℕ}

theorem Walk.ordered (w : Walk E b k) (h : i ≤ j) (hj : j ≤ k) :
    (w.edges i).1 ≤ (w.edges j).1 ∧ (w.edges i).2 ≤ (w.edges j).2 := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ j _ ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have hh := w.step j (by omega)
    cases e : phase b j <;> rw [e] at hh
    · exact ⟨h₁.trans (le_of_eq hh.1), h₂.trans hh.2.le⟩
    · exact ⟨h₁.trans hh.1.le, h₂.trans (le_of_eq hh.2)⟩

/-- Every nonadjacent pair is strictly increasing in both coordinates,
    i.e. strictly nested when columns use the dual order. -/
theorem Walk.nested (w : Walk E b k) (h : i+2 ≤ j) (hj : j ≤ k) :
    (w.edges i).1 < (w.edges j).1 ∧ (w.edges i).2 < (w.edges j).2 := by
  have p := w.step i (by omega)
  have q := w.step (i+1) (by omega)
  obtain ⟨h₁, h₂⟩ := w.ordered h hj
  rw [phase] at q
  cases e : phase b i <;> rw [e] at p q
  · exact ⟨(lt_of_eq_of_lt p.1 q.1).trans_le h₁, p.2.trans_le (q.2.le.trans h₂)⟩
  · exact ⟨p.1.trans_le (q.1.le.trans h₁), (lt_of_eq_of_lt p.2 q.2).trans_le h₂⟩

theorem exists_walk (A : Finset α) (B : Finset β) (k : ℕ) (b : Bool)
    (hs : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B)
    (hc : k * (A.card + B.card) < E.card) : Nonempty (Walk E b k) := by
  obtain ⟨p, hp⟩ := staircase A B k hs hc
  obtain ⟨w, _⟩ := (hp b).toWalk
  exact ⟨w⟩

#print axioms exists_walk
#print axioms Walk.nested

end TwoAnchors
