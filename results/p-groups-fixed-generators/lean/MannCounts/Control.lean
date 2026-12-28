import MannCounts.Bridge

/-! # Controls on the definition of `numGroups`

These are not used in the proof. They check that `GenGroup n d` modulo isomorphism is what the
headline statement says it is. -/

namespace Mann

/-- Every group of order `n` with `d` generators is represented. -/
theorem represented {n d : ℕ} (H : Type) [Group H] (hn : 0 < n) (hH : Nat.card H = n)
    (g : Fin d → H) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∃ G : GenGroup n d, Nonempty (@MulEquiv H (Fin n) _ G.1.toMul) := by
  have hs := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hg
  obtain ⟨G, g', h⟩ := exists_struct hn ⟨(FreeGroup.lift g).ker, inferInstance,
    (index_ker_lift g hg).trans hH⟩
  obtain ⟨G, a, ha⟩ := G
  have hfin : Finite (Fin n) := inferInstance
  have hi : (@MonoidHom.ker _ _ _ G.toMulOneClass (@FreeGroup.lift (Fin d) (Fin n) G g')).index =
      Nat.card (@MonoidHom.range _ _ _ G (@FreeGroup.lift (Fin d) (Fin n) G g')) :=
    @Subgroup.index_ker _ _ _ G _
  have htop : @Subgroup.closure (Fin n) G (Set.range g') = ⊤ := by
    rw [← @FreeGroup.range_lift_eq_closure _ _ G]
    refine @Subgroup.eq_top_of_card_eq _ G _ _ ?_
    rw [← hi]
    change (kerOf G g').index = _
    rw [h, index_ker_lift g hg, hH]; simp
  exact ⟨⟨G, a, ha⟩, @equiv_of_ker_eq _ _ _ _ G g g' hg htop h.symm⟩

/-- There is one group of order `1`. -/
theorem numGroups_one (d : ℕ) : numGroups 1 d = 1 := by
  have h1 : Subsingleton (GenGroup 1 d) := ⟨fun G H => Subtype.ext (by
    apply Group.ext; funext a b; exact Subsingleton.elim _ _)⟩
  obtain ⟨G, _⟩ := represented (n := 1) (d := d) Unit one_pos (by simp) (fun _ => ())
    (Subsingleton.elim _ _)
  have : Unique (Quotient (isoSetoid 1 d)) :=
    ⟨⟨Quotient.mk _ G⟩, fun q => by
      induction q using Quotient.inductionOn with
      | h H => rw [Subsingleton.elim H G]; rfl⟩
  exact Nat.card_unique

/-- With no generators, only the trivial group appears. -/
theorem numGroups_zero_gen {n : ℕ} (hn : 1 < n) : numGroups n 0 = 0 := by
  have : IsEmpty (GenGroup n 0) := ⟨fun ⟨G, g, hg⟩ => by
    have h1 : (⊤ : @Subgroup (Fin n) G) = ⊥ := by
      rw [← hg, Set.range_eq_empty, @Subgroup.closure_empty _ G]
    have h2 : ∀ a : Fin n, a = G.one := fun a =>
      (@Subgroup.mem_bot _ G a).1 (h1 ▸ @Subgroup.mem_top _ G a)
    have h3 := (h2 ⟨0, by omega⟩).trans (h2 ⟨1, hn⟩).symm
    simp at h3⟩
  have : IsEmpty (Quotient (isoSetoid n 0)) :=
    ⟨fun q => Quotient.inductionOn q fun G => isEmptyElim G⟩
  exact Nat.card_of_isEmpty

end Mann
