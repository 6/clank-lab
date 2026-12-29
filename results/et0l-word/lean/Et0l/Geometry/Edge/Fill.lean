import Et0l.Geometry.Edge.Statement

/-!
# Fillings

The parts of two tracks near the piece `L` are replaced by bounded ones. The record of a pair of
sets says how they meet a fixed ball. There are finitely many records, so one bound serves all
members of a family that look like a suitable member in a large ball.
-/

namespace Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- Two finite sets near `L` with the separation that the tracks have. -/
structure Fil (φ : Fin k → G) (L : Set G) (D : Bool → Set G) (B R s : ℕ) (s₀ : Bool)
    (F : Bool → Set G) : Prop where
  fin : ∀ τ, (F τ).Finite
  sub : ∀ τ, ∀ g ∈ F τ, dst φ 1 g ≤ B ∨ g ∈ Nb φ R L
  apart : ∀ g ∈ F false, ∀ g' ∈ F true, s < dst φ g g'
  term : ∀ τ, ∀ g ∈ F τ, ∀ d ∈ D (xor s₀ !τ), s < dst φ g d

/-- a ball as a type -/
abbrev Bl (φ : Fin k → G) (B : ℕ) : Type := {g : G // dst φ 1 g ≤ B}

/-- the possible records -/
abbrev Rcd (φ : Fin k → G) (B : ℕ) : Type :=
  Bool → Set (Bl φ B) × Set (Bl φ B × Bl φ B) × Set (Bl φ B)

/-- the record of a pair of sets -/
def rcd (φ : Fin k → G) (D : Bool → Set G) (B : ℕ) (s₀ : Bool) (F : Bool → Set G) : Rcd φ B :=
  fun τ => ({x | x.1 ∈ F τ}, {x | Link (cay φ) (F τ) x.1 x.2},
    {x | ∃ d ∈ D (xor s₀ τ), Link (cay φ) (F τ) x.1 d})

theorem fill_uniform (hφ : IsSymmGen φ) (E : EndFam φ) (B R : ℕ) :
    ∃ (i₀ : E.ι) (W m : ℕ), ∀ i, E.Agree i₀ m i → ∀ s₀ F, Fil φ (E.L i) (E.D i) B R E.β.s s₀ F →
      ∃ F', Fil φ (E.L i) (E.D i) B R E.β.s s₀ F' ∧
        rcd φ (E.D i) B s₀ F' = rcd φ (E.D i) B s₀ F ∧ ∀ τ, ∀ g ∈ F' τ, dst φ 1 g ≤ W := by
  classical
  have := E.ne
  have : Finite (Bl φ B) := (finite_dst hφ 1 B).to_subtype
  let Real : E.ι → Set (Bool × Rcd φ B) := fun i => {r | ∃ F,
    Fil φ (E.L i) (E.D i) B R E.β.s r.1 F ∧ rcd φ (E.D i) B r.1 F = r.2}
  -- a member with the largest number of records
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, (Real i).ncard ≤ (Real i₀).ncard := by
    have hb : ∀ i, (Real i).ncard ≤ Nat.card (Bool × Rcd φ B) := fun i =>
      Set.ncard_le_card _
    have hbd : BddAbove (Set.range fun i => (Real i).ncard) := ⟨_, by rintro _ ⟨i, rfl⟩; exact hb i⟩
    obtain ⟨i₀, h⟩ := Nat.sSup_mem (Set.range_nonempty fun i => (Real i).ncard) hbd
    exact ⟨i₀, fun i => by
      have := le_csSup hbd ⟨i, rfl⟩
      rw [← h] at this; exact this⟩
  -- one filling for each record
  have hW : ∃ W, ∀ r ∈ Real i₀, ∃ F, Fil φ (E.L i₀) (E.D i₀) B R E.β.s r.1 F ∧
      rcd φ (E.D i₀) B r.1 F = r.2 ∧ ∀ τ, ∀ g ∈ F τ, dst φ 1 g ≤ W := by
    have one : ∀ r : Bool × Rcd φ B, ∃ W, r ∈ Real i₀ → ∃ F,
        Fil φ (E.L i₀) (E.D i₀) B R E.β.s r.1 F ∧
        rcd φ (E.D i₀) B r.1 F = r.2 ∧ ∀ τ, ∀ g ∈ F τ, dst φ 1 g ≤ W := by
      intro r
      by_cases h : r ∈ Real i₀
      · obtain ⟨F, h1, h2⟩ := h
        have hf := (h1.fin false).union (h1.fin true)
        refine ⟨hf.toFinset.sup (dst φ 1), fun _ => ⟨F, h1, h2, fun τ g hg => ?_⟩⟩
        refine Finset.le_sup (f := dst φ 1) (hf.mem_toFinset.2 ?_)
        cases τ
        · exact .inl hg
        · exact .inr hg
      · exact ⟨0, fun h' => (h h').elim⟩
    choose W hW using one
    have := Fintype.ofFinite (Bool × Rcd φ B)
    refine ⟨Finset.univ.sup W, fun r hr => ?_⟩
    obtain ⟨F, h1, h2, h3⟩ := hW r hr
    exact ⟨F, h1, h2, fun τ g hg => (h3 τ g hg).trans (Finset.le_sup (Finset.mem_univ r))⟩
  obtain ⟨W, hW⟩ := hW
  refine ⟨i₀, W, W + R + E.β.s, fun i hi s₀ F hF => ?_⟩
  -- fillings of size `W` for `i₀` are fillings for `i`
  have tra : ∀ s₀ F, Fil φ (E.L i₀) (E.D i₀) B R E.β.s s₀ F → (∀ τ, ∀ g ∈ F τ, dst φ 1 g ≤ W) →
      Fil φ (E.L i) (E.D i) B R E.β.s s₀ F ∧ rcd φ (E.D i) B s₀ F = rcd φ (E.D i₀) B s₀ F := by
    intro s₀ F h1 h2
    refine ⟨⟨h1.fin, fun τ g hg => (h1.sub τ g hg).imp_right ?_, h1.apart, fun τ g hg d hd => ?_⟩, ?_⟩
    · rintro ⟨a, ha, h3⟩
      refine ⟨a, ((hi a ?_).1).2 ha, h3⟩
      have := dst_tri hφ 1 g a
      have := h2 τ g hg
      rw [dst_comm hφ] at h3
      omega
    · by_contra hcon
      have h4 := dst_tri hφ 1 g d
      have := h2 τ g hg
      have := h1.term τ g hg d (((hi d (by omega)).2 _).1 hd)
      omega
    · funext τ
      simp only [rcd, Prod.mk.injEq, true_and]
      ext x
      constructor
      · rintro ⟨d, hd, h3⟩
        exact ⟨d, ((hi d ((h2 τ d h3.right).trans (by omega))).2 _).1 hd, h3⟩
      · rintro ⟨d, hd, h3⟩
        exact ⟨d, ((hi d ((h2 τ d h3.right).trans (by omega))).2 _).2 hd, h3⟩
  have hsub : Real i₀ ⊆ Real i := by
    intro r hr
    obtain ⟨F, h1, h2, h3⟩ := hW r hr
    obtain ⟨h4, h5⟩ := tra r.1 F h1 h3
    exact ⟨F, h4, h5.trans h2⟩
  have heq : Real i₀ = Real i := Set.eq_of_subset_of_ncard_le hsub (hi₀ i) (Set.toFinite _)
  have hr : (s₀, rcd φ (E.D i) B s₀ F) ∈ Real i₀ := by rw [heq]; exact ⟨F, hF, rfl⟩
  obtain ⟨F', h1, h2, h3⟩ := hW _ hr
  obtain ⟨h4, h5⟩ := tra s₀ F' h1 h3
  exact ⟨F', h4, h5.trans h2, h3⟩

end Et0l.Edge
