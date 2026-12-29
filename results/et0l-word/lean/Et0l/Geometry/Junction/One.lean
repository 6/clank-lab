import Et0l.Geometry.Junction

/-!
# Junctions at a vertex of degree one

The connection is a ball, and the tracks stay as they are. This holds in both cases.
-/

namespace Et0l.Junction

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- Balls about `1` are connected. -/
theorem link_ball (hφ : IsSymmGen φ) {Q : ℕ} {g h : G} (hg : dst φ 1 g ≤ Q) (hh : dst φ 1 h ≤ Q) :
    Link (cay φ) {x | dst φ 1 x ≤ Q} g h := by
  have key : ∀ g, dst φ 1 g ≤ Q → Link (cay φ) {x | dst φ 1 x ≤ Q} 1 g := fun g hg =>
    (link_dst hφ 1 g).mono fun x hx => hx.1.trans hg
  exact (key g hg).symm.trans (key h hh)

theorem connect_one (hφ : IsSymmGen φ) {n t t' T Q r : ℕ} {R : Fin 1 → ℕ}
    {D : Fin 1 → Bool → Set G} {y : Fin 1 → G} {u : Fin 1 → ℕ → G} {σ : Fin 1 → Bool}
    {S : Fin 1 → Bool → Set G} {e : Fin 1 → Bool → G} (hy : ∀ p, dst φ 1 (y p) ≤ r)
    (hQ : ∀ p, r + R p ≤ Q) (h : Arrive φ 1 n t' T R D y u σ S e) :
    Connect φ 1 t T Q S e (fun _ => true) S fun _ => {x | dst φ 1 x ≤ Q} := by
  have end_ : ∀ p τ, ∃ a, dst φ 1 a ≤ Q ∧ Link (cay φ) (S p τ) a (e p τ) := by
    intro p τ
    obtain ⟨a, -, h1, h2⟩ := h.link p τ
    refine ⟨y p * a, ?_, h2⟩
    have h3 := dst_tri hφ 1 (y p) (y p * a)
    have h4 := dst_mul (φ := φ) (y p) 1 a
    rw [mul_one] at h4
    have := hy p
    have := hQ p
    omega
  exact ⟨fun _ _ => subset_rfl, fun _ _ hg => hg, fun _ _ hg _ hh => link_ball hφ hg hh,
    fun q => end_ q _, fun q => end_ _ _, fun q q' hq => absurd (Subsingleton.elim q q') hq⟩

end Et0l.Junction
