import Mark

namespace TwoAnchors
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

/-- Two distinguished orders and a third order on their common antichains.
    All bounds refer to sizes in vertices. -/
def Orders (S : Finset α) (R : Bool → α → α → Prop) (c z : ℕ) : Prop :=
  (∀ u, OrderedOn S (R u)) ∧ ∃ Z, OrderedOn S Z ∧ Bounded S Z z ∧
    Bounded S (fun i j => ¬ R false i j ∧ ¬ R true i j ∧ ¬ Z i j) c

def HasChain (S : Finset α) (R : α → α → Prop) (t : ℕ) : Prop :=
  ∃ X ⊆ S, X.card = t ∧ Homogeneous X R

theorem bounded_of_missing {S : Finset α} {R : α → α → Prop} {t : ℕ}
    (h : ¬ HasChain S R t) : Bounded S R t := by
  intro T ht hh
  by_contra h'
  obtain ⟨X, hx, hcard⟩ := exists_subset_card_eq (le_of_not_ge h' : t ≤ T.card)
  exact h ⟨X, hx.trans ht, hcard, fun x h₁ y h₂ => hh x (hx h₁) y (hx h₂)⟩

theorem Orders.alternative {S : Finset α} {R : Bool → α → α → Prop} {c z a b : ℕ}
    (h : Orders S R c z) (v : Bool) (hs : c*z*a*b < S.card) :
    HasChain S (R v) a ∨ HasChain S (R (!v)) b := by
  obtain ⟨ht, Z, tr, hz, hi⟩ := h
  by_cases l : HasChain S (R v) a
  · exact .inl l
  by_cases r : HasChain S (R (!v)) b
  · exact .inr r
  exfalso
  apply hs.not_ge
  have hb := bounded_of_missing l
  have hb' := bounded_of_missing r
  cases v
  · have h' := triple_partition (ht false) (ht true) tr hb hb' hz hi
    rw [show c*z*a*b = c*z*b*a by ring]
    exact h'
  · exact triple_partition (ht false) (ht true) tr hb' hb hz hi

def steps (p q : ℕ) (u v : Bool) := if u = v then p else q

/-- First and second homogeneous sets, the second anchor, and an actual
    staircase of eligible entries, for both initial directions. -/
def Grid (S : Finset α) (T : Bool → Finset β)
    (A : Bool → α → α → Prop) (B : Bool → α → Bool → β → β → Prop)
    (E : Bool → α → β → Prop) (p q : ℕ) : Prop :=
  ∃ (u v : Bool) (a : α) (X : Finset α) (Y : Finset β),
    X ⊆ S ∧ a ∈ X ∧ Y ⊆ T u ∧ Homogeneous X (A u) ∧ Homogeneous Y (B u a v) ∧
    ∀ b, ∃ F : Finset (α × β), Nonempty (Walk F b (steps p q u v)) ∧
      ∀ e ∈ F, e.1 ∈ X ∧ e.2 ∈ Y ∧ E u e.1 e.2 ∧ E u a e.2 ∧ side v e.1 a

open scoped Classical in
/-- Finite matrix selection for the path/cycle tradeoff.
    The same column type v₀ remains available on each dense neighborhood.
    In the drawing, use the reverse order on columns. -/
theorem extract_grid {S : Finset α} {T : Bool → Finset β}
    {A : Bool → α → α → Prop} {B : Bool → α → Bool → β → β → Prop}
    {E : Bool → α → β → Prop} {c z n d p q : ℕ}
    (v₀ : Bool) (hd : 0 < d) (hq : q ≤ p)
    (size : 2*d*(c*z*spanSize d q*spanSize d p) < n)
    (hs : n ≤ 2*d*S.card) (ht : ∀ u, (T u).card ≤ n)
    (he : ∀ u x, x ∈ S → n ≤ d * ((T u).filter (E u x)).card)
    (ho : Orders S A c z)
    (hc : ∀ u x, x ∈ S → ∀ Y ⊆ T u, (∀ y ∈ Y, E u x y) →
      Orders Y (B u x) c z)
    (color : ∀ u x, x ∈ S → ∀ Y ⊆ T u, (∀ y ∈ Y, E u x y) →
      n ≤ 2*d*Y.card → HasChain Y (B u x v₀) (spanSize d q)) :
    Grid S T A B E p q := by
  have many {m} (h : n ≤ 2*d*m) : c*z*spanSize d q*spanSize d p < m := by
    exact Nat.lt_of_mul_lt_mul_left (size.trans_le h)
  obtain ⟨u, X, sub, card, hom⟩ : ∃ u, HasChain S (A u) (spanSize d (steps p q u v₀)) := by
    rcases ho.alternative (!v₀) (many hs) with h | h
    · exact ⟨!v₀, by simpa [steps]⟩
    · exact ⟨v₀, by simpa [steps] using h⟩
  obtain ⟨a, ha, M, hm, hms, marks⟩ :=
    choose_mark hd (ht u) card (E := E u) (fun x hx => he u x (sub hx))
  have inc (y) (hy : y ∈ M) : E u a y := (mem_filter.mp (marks y hy).1).2
  have both : ∃ v, HasChain M (B u a v) (spanSize d (steps p q u v)) ∧
      steps p q u v ≤ steps p q u v₀ := by
    by_cases hh : u = v₀
    · rcases (hc u a (sub ha) M hm inc).alternative (!u) (many hms) with h | h
      · refine ⟨!u, ?_, ?_⟩
        · simpa [steps]
        · simpa [steps, hh] using hq
      · exact ⟨u, by simpa [steps] using h, by simp [steps, hh]⟩
    · exact ⟨v₀, by simpa [steps, hh] using color u a (sub ha) M hm inc hms, le_rfl⟩
  obtain ⟨v, ⟨Y, hy, ys, homog⟩, bound⟩ := both
  refine ⟨u, v, a, X, Y, sub, ha, hy.trans hm, hom, homog, ?_⟩
  intro b
  exact flank_stair v b bound hd card ys (fun y h => marks y (hy h))

#print axioms extract_grid

end TwoAnchors
