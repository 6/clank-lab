import Et0l.Geometry.Junction.One

/-!
# Junctions in Case A: walks

Cutting a link where a property fails for the first time, components, and short links.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge

section Graph
variable {V : Type} {Y : SimpleGraph V} {S T : Set V} {a b : V}

/-- A link from a point with the property `P` to a point without it has a first step out of `P`. -/
theorem split {P : V → Prop} (h : Link Y S a b) (ha : P a) (hb : ¬ P b) :
    ∃ x x', Link Y {y | y ∈ S ∧ P y} a x ∧ Y.Adj x x' ∧ x' ∈ S ∧ ¬ P x' := by
  obtain ⟨w, hw⟩ := h
  induction w with
  | nil => exact absurd ha hb
  | @cons a c b hac w ih =>
    have haS : a ∈ S := hw a (by simp)
    have hcS : c ∈ S := hw c (by simp)
    by_cases hc : P c
    · obtain ⟨x, x', h1, h2⟩ := ih hc hb fun x hx => hw x (by simp [hx])
      exact ⟨x, x', Link.cons hac ⟨haS, ha⟩ h1, h2⟩
    · exact ⟨a, c, Link.refl ⟨haS, ha⟩, hac, hcS, hc⟩

/-- The component of `a` in `S`. -/
def comp (Y : SimpleGraph V) (S : Set V) (a : V) : Set V := {y | Link Y S a y}

theorem comp_sub : comp Y S a ⊆ S := fun _ h => h.right

theorem link_comp (h : Link Y S a b) : Link Y (comp Y S a) a b := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun x hx => (link_of_mem w hx).mono fun y hy => hw y hy⟩

end Graph

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- A shortest walk: its points are close to both ends. -/
theorem link_short (hφ : IsSymmGen φ) {g h : G} {r : ℕ} (H : dst φ g h ≤ r) :
    Link (cay φ) {x | dst φ g x ≤ r ∧ dst φ h x ≤ r} g h :=
  (link_dst hφ g h).mono fun x hx => ⟨hx.1.trans H, by rw [dst_comm hφ]; exact hx.2.trans H⟩

/-- Balls are connected to their centres. -/
theorem link_ball' (hφ : IsSymmGen φ) {g h : G} {r : ℕ} (H : dst φ g h ≤ r) :
    Link (cay φ) {x | dst φ g x ≤ r} g h := (link_short hφ H).mono fun _ hx => hx.1

theorem adj_dst (hφ : IsSymmGen φ) {g h : G} (H : (cay φ).Adj g h) : dst φ g h ≤ 1 :=
  ((cay_adj hφ).1 H).2

end Et0l.JunctionA
