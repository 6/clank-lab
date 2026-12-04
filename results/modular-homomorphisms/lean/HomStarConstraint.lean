import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Card

open scoped BigOperators

namespace HomStarConstraint

variable {V A : Type*}

/-- A star has one center and any finite number of leaves. -/
def Adj (a b : Option A) : Prop :=
  (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none)

def IsColoring (G : SimpleGraph V) (b : V → Bool) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → b x = !b y

private theorem bool_agree_edge {x y z w : Bool} (hxy : x = !y) (hzw : z = !w) :
    (x = z ↔ y = w) := by
  rw [hxy, hzw]
  exact ⟨Bool.not_inj, congrArg Bool.not⟩

/-- On a connected component a Boolean coloring is fixed by one vertex. -/
theorem coloring_eq_of_root {G : SimpleGraph V} {b c : V → Bool}
    (hb : IsColoring G b) (hc : IsColoring G c) {u v : V}
    (h : G.Reachable u v) (he : b u = c u) : b v = c v := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => exact he
  | @cons u v w e q ih =>
      exact ih ((bool_agree_edge (hb e) (hc e)).mp he)

/-- Every proper Boolean coloring of a connected graph is one of two orientations. -/
theorem coloring_two_orientations {G : SimpleGraph V} (hG : G.Connected)
    {b c : V → Bool} (hb : IsColoring G b) (hc : IsColoring G c) :
    c = b ∨ c = (fun x => !b x) := by
  obtain ⟨u⟩ := hG.nonempty
  by_cases hu : c u = b u
  · exact Or.inl (funext fun v => coloring_eq_of_root hc hb (hG.preconnected u v) hu)
  · right
    have hcomp : IsColoring G (fun x => !b x) := by
      intro x y e
      simpa only [Bool.not_not] using congrArg Bool.not (hb e)
    have he : c u = !b u := by cases hcu : c u <;> cases hbu : b u <;> simp_all
    exact funext fun v => coloring_eq_of_root hc hcomp (hG.preconnected u v) he

abbrev Maps (G : SimpleGraph V) (Q : V → Option A → Prop) :=
  { f : V → Option A // (∀ ⦃x y⦄, G.Adj x y → Adj (f x) (f y)) ∧
    ∀ x, Q x (f x) }

noncomputable def center (a : Option A) : Bool := by
  classical
  exact decide (a = none)

theorem center_edge {a b : Option A} (h : Adj a b) : center a = !center b := by
  classical
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [center, ha, hb]

abbrev Allowed (b : V → Bool) (Q : V → Option A → Prop) (x : V) :=
  { z : Option A // center z = b x ∧ Q x z }

private theorem adj_of_center {a b : Option A} (h : center a = !center b) : Adj a b := by
  classical
  cases a <;> cases b <;> simp_all [center, Adj]

noncomputable def orientedMap {G : SimpleGraph V} {b : V → Bool}
    (hb : IsColoring G b) {Q : V → Option A → Prop}
    (f : ∀ x, Allowed b Q x) : Maps G Q :=
  ⟨fun x => (f x).1, by
    constructor
    · intro x y e
      apply adj_of_center
      rw [(f x).2.1, (f y).2.1]
      exact hb e
    · intro x
      exact (f x).2.2⟩

private theorem orientedMap_injective {G : SimpleGraph V} {b : V → Bool}
    (hb : IsColoring G b) {Q : V → Option A → Prop} :
    Function.Injective (orientedMap hb (Q := Q)) := by
  intro f g h
  funext x
  apply Subtype.ext
  exact congrFun (congrArg Subtype.val h) x

/-- Two orientation products give exactly the pinned maps into a star. -/
noncomputable def connectedEquiv {G : SimpleGraph V} (hG : G.Connected)
    {b : V → Bool} (hb : IsColoring G b) (Q : V → Option A → Prop) :
    Maps G Q ≃
      (∀ x, Allowed b Q x) ⊕ (∀ x, Allowed (fun x => !b x) Q x) := by
  classical
  have hcomp : IsColoring G (fun x => !b x) := by
    intro x y e
    simpa only [Bool.not_not] using congrArg Bool.not (hb e)
  refine (Equiv.ofBijective (fun f => Sum.elim (orientedMap hb) (orientedMap hcomp) f) ?_).symm
  constructor
  · intro f g h
    cases f with
    | inl f =>
      cases g with
      | inl g => exact congrArg Sum.inl (orientedMap_injective hb h)
      | inr g =>
          obtain ⟨u⟩ := hG.nonempty
          have he := congrArg (fun z : Maps G Q => center (z.1 u)) h
          have bad : b u = (!b u) := (f u).2.1.symm.trans (he.trans (g u).2.1)
          cases hbu : b u <;> simp_all
    | inr f =>
      cases g with
      | inr g => exact congrArg Sum.inr (orientedMap_injective hcomp h)
      | inl g =>
          obtain ⟨u⟩ := hG.nonempty
          have he := congrArg (fun z : Maps G Q => center (z.1 u)) h
          have bad : (!b u) = b u := (f u).2.1.symm.trans (he.trans (g u).2.1)
          cases hbu : b u <;> simp_all
  · intro f
    have hf : IsColoring G (fun x => center (f.1 x)) := fun _ _ h => center_edge (f.2.1 h)
    rcases coloring_two_orientations hG hb hf with he | he
    · refine ⟨Sum.inl (fun x => ⟨f.1 x, ?_, f.2.2 x⟩), ?_⟩
      · exact congrFun he x
      · exact Subtype.ext rfl
    · refine ⟨Sum.inr (fun x => ⟨f.1 x, ?_, f.2.2 x⟩), ?_⟩
      · exact congrFun he x
      · exact Subtype.ext rfl

/-- The formula has two products over source vertices. Every factor is at
most the target size and checks only that vertex's pin. -/
theorem connected_count [Fintype V] [Fintype A] {G : SimpleGraph V}
    (hG : G.Connected) {b : V → Bool} (hb : IsColoring G b)
    (Q : V → Option A → Prop) :
    Nat.card (Maps G Q) =
      (∏ x, Nat.card (Allowed b Q x)) +
      (∏ x, Nat.card (Allowed (fun x => !b x) Q x)) := by
  classical
  simpa only [Nat.card_sum, Nat.card_pi] using
    Nat.card_congr (connectedEquiv hG hb Q)

end HomStarConstraint


#print axioms HomStarConstraint.connected_count
