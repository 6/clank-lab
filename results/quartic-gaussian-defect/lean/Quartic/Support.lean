import Mathlib.Data.Finset.Card

/-! Block support before any numerical specialization. Each term in the cube of
a mean on edge `{a,b}` chooses three endpoints; a quartic column appends one
multiplier block. The statements are invariant under every relabelling. -/

namespace QuarticSupport

variable {B : Type*} [DecidableEq B]

private theorem edge_card (a b : B) : ({a, b} : Finset B).card ≤ 2 := by
  exact (Finset.card_insert_le _ _).trans (by simp)

private theorem triple_card (a b h : B) : ({a, b, h} : Finset B).card ≤ 3 := by
  have h₁ := Finset.card_insert_le a ({b, h} : Finset B)
  have h₂ := edge_card b h
  omega

/-- A projected cubic on two blocks can come only from that edge. -/
theorem cubic_pair (a b x y z : B) (hx : x ∈ ({a,b} : Finset B))
    (hy : y ∈ ({a,b} : Finset B)) (hz : z ∈ ({a,b} : Finset B))
    (hc : ({x,y,z} : Finset B).card = 2) :
    ({x,y,z} : Finset B) = {a,b} := by
  apply Finset.eq_of_subset_of_card_le _ (hc ▸ edge_card a b)
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

/-- After external multiplier coefficients vanish, quartic two-block rows
receive mean terms only from that same edge. -/
theorem internal_quartic_pair (a b x y z h : B)
    (hx : x ∈ ({a,b} : Finset B)) (hy : y ∈ ({a,b} : Finset B))
    (hz : z ∈ ({a,b} : Finset B)) (hh : h ∈ ({a,b} : Finset B))
    (hc : ({x,y,z,h} : Finset B).card = 2) :
    ({x,y,z,h} : Finset B) = {a,b} := by
  apply Finset.eq_of_subset_of_card_le _ (hc ▸ edge_card a b)
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz
  · exact hh

/-- Every surviving three-block row uses both endpoints of the edge and a
multiplier from the third block. This holds for arbitrarily many blocks. -/
theorem quartic_triple (a b x y z h : B)
    (hx : x ∈ ({a,b} : Finset B)) (hy : y ∈ ({a,b} : Finset B))
    (hz : z ∈ ({a,b} : Finset B)) (hc : ({x,y,z,h} : Finset B).card = 3) :
    ({x,y,z,h} : Finset B) = {a,b,h} ∧ h ∉ ({a,b} : Finset B) := by
  have enlarge : ({a,b} : Finset B) ⊆ {a,b,h} := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at *
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have heq : ({x,y,z,h} : Finset B) = {a,b,h} := by
    apply Finset.eq_of_subset_of_card_le _ (hc ▸ triple_card a b h)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact enlarge hx
    · exact enlarge hy
    · exact enlarge hz
    · simp
  refine ⟨heq, ?_⟩
  intro hh
  have sub : ({x,y,z,h} : Finset B) ⊆ {a,b} := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
    · exact hh
  have hs := (Finset.card_le_card sub).trans (edge_card a b)
  omega

end QuarticSupport
