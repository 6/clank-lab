import Mathlib

/-! # Part A: the topology of Step 3 -/

open Set Filter Topology

namespace WedgeShock

/-- **Part A (Step 3).** In a noncompact space, if `K` is compact with connected complement and
`E` is compact with `frontier E ⊆ K`, then `E ⊆ K`. -/
theorem subset_of_frontier_subset {X : Type*} [TopologicalSpace X] [T2Space X] [NoncompactSpace X]
    {E K : Set X} (hE : IsCompact E) (hK : IsCompact K) (hc : IsConnected Kᶜ)
    (hf : frontier E ⊆ K) : E ⊆ K := by
  by_contra hne
  obtain ⟨x, hxE, hxK⟩ := not_subset.1 hne
  have hcover : Kᶜ ⊆ interior E ∪ Eᶜ := by
    intro y hy
    by_cases hyE : y ∈ E
    · left
      by_contra hyi
      exact hy (hf ⟨subset_closure hyE, hyi⟩)
    · exact Or.inr hyE
  have hxi : x ∈ interior E := (hcover hxK).resolve_right (fun h => h hxE)
  have hsub : Kᶜ ⊆ interior E :=
    hc.isPreconnected.subset_left_of_subset_union isOpen_interior hE.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover ⟨x, hxK, hxi⟩
  have huniv : (univ : Set X) = E ∪ K := by
    symm
    rw [eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ K
    · exact Or.inr hy
    · exact Or.inl (interior_subset (hsub hy))
  exact noncompact_univ X (huniv ▸ hE.union hK)

end WedgeShock
