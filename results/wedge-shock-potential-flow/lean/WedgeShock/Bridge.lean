import Mathlib

/-! # Part C: the connectedness argument of Step 4 -/

open Set Filter Topology

namespace WedgeShock

/-- A preconnected set inside the union of two disjoint open sets cannot meet both. -/
theorem no_bridge_between_opens {X : Type*} [TopologicalSpace X] {UA UV S : Set X}
    (oA : IsOpen UA) (oV : IsOpen UV) (hd : Disjoint UA UV) (hS : IsPreconnected S)
    (hsub : S ⊆ UA ∪ UV) (hA : (S ∩ UA).Nonempty) (hV : (S ∩ UV).Nonempty) : False := by
  obtain ⟨z, -, hzA, hzV⟩ := hS UA UV oA oV hsub hA hV
  exact hd.le_bot ⟨hzA, hzV⟩

/-- **Part C (Step 4).** Preconnected sets `S i` that are eventually inside every open
neighbourhood of `A ∪ V`, with `A`, `V` disjoint and compact, cannot meet every
neighbourhood of `A` and every neighbourhood of `V`. -/
theorem no_connected_bridge {X ι : Type*} [TopologicalSpace X] [T2Space X] {l : Filter ι} [NeBot l]
    {A V : Set X} (hA : IsCompact A) (hV : IsCompact V) (hAV : Disjoint A V)
    (S : ι → Set X) (hS : ∀ᶠ i in l, IsPreconnected (S i))
    (hU : ∀ U, IsOpen U → A ∪ V ⊆ U → ∀ᶠ i in l, S i ⊆ U)
    (hmA : ∀ U, IsOpen U → A ⊆ U → ∀ᶠ i in l, (S i ∩ U).Nonempty)
    (hmV : ∀ U, IsOpen U → V ⊆ U → ∀ᶠ i in l, (S i ∩ U).Nonempty) : False := by
  obtain ⟨UA, UV, oA, oV, sA, sV, hd⟩ := SeparatedNhds.of_isCompact_isCompact hA hV hAV
  obtain ⟨i, h1, h2, h3, h4⟩ :=
    (hS.and ((hU _ (oA.union oV) (union_subset_union sA sV)).and
      ((hmA _ oA sA).and (hmV _ oV sV)))).exists
  exact no_bridge_between_opens oA oV hd h1 h2 h3 h4

/-- **Part C as used in Step 4.** `S i` are preconnected (there, gradient images of
the open segments `P₂P₃`), and `a i`, `v i` are only in the *closure* of `S i` (there, the endpoint
values). `A` may be a point or empty: if it is empty, `haA` is already contradictory. -/
theorem no_connected_bridge_closure {X ι : Type*} [TopologicalSpace X] [T2Space X] {l : Filter ι}
    [NeBot l] {A V : Set X} (hA : IsCompact A) (hV : IsCompact V) (hAV : Disjoint A V)
    (S : ι → Set X) (hS : ∀ᶠ i in l, IsPreconnected (S i))
    (hU : ∀ U, IsOpen U → A ∪ V ⊆ U → ∀ᶠ i in l, S i ⊆ U)
    (a v : ι → X) (ha : ∀ᶠ i in l, a i ∈ closure (S i)) (hv : ∀ᶠ i in l, v i ∈ closure (S i))
    (haA : ∀ U, IsOpen U → A ⊆ U → ∀ᶠ i in l, a i ∈ U)
    (hvV : ∀ U, IsOpen U → V ⊆ U → ∀ᶠ i in l, v i ∈ U) : False := by
  have key : ∀ (B : Set X) (b : ι → X), (∀ᶠ i in l, b i ∈ closure (S i)) →
      (∀ U, IsOpen U → B ⊆ U → ∀ᶠ i in l, b i ∈ U) →
      ∀ U, IsOpen U → B ⊆ U → ∀ᶠ i in l, (S i ∩ U).Nonempty := by
    intro B b hb hbB U oU hBU
    filter_upwards [hb, hbB U oU hBU] with i h1 h2
    rw [inter_comm]
    exact mem_closure_iff.1 h1 U oU h2
  exact no_connected_bridge hA hV hAV S hS hU (key A a ha haA) (key V v hv hvV)

end WedgeShock
