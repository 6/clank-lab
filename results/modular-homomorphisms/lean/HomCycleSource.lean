import HomCyclePins
namespace HomHardness.Blocks.CycleEncoding
open HomTransfer HomRelCode HomExplicitSAT BipartiteInput GeneralPathEncoding PinnedPathMachine
variable (g : BipartiteInput) (k : ℕ) [NeZero k]
theorem mem_cyclePairs (u v : GV g k) :
    (code g k u,code g k v) ∈ cyclePairs g k ↔
      ∃ x i, u=(x,Sum.inl i) ∧ v=(x,Sum.inl (i+1)) := by
  constructor
  · intro h
    obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨x,h⟩ := List.mem_ofFn.mp hm
    exact ⟨base g x,ZMod.finEquiv k i,((code g k).injective (congrArg Prod.fst h)).symm,
      ((code g k).injective (congrArg Prod.snd h)).symm⟩
  · rintro ⟨x,i,rfl,rfl⟩
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_ofFn.mpr ⟨(ZMod.finEquiv k).symm i,rfl⟩,List.mem_ofFn.mpr ⟨finSumFinEquiv x,?_⟩⟩
    simp [base]
theorem mem_leafPairs (u v : GV g k) :
    (code g k u,code g k v) ∈ leafPairs g k ↔
      ∃ x i, u=(x,Sum.inl i) ∧ v=(x,Sum.inr i) := by
  constructor
  · intro h
    obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨x,h⟩ := List.mem_ofFn.mp hm
    exact ⟨base g x,ZMod.finEquiv k i,((code g k).injective (congrArg Prod.fst h)).symm,
      ((code g k).injective (congrArg Prod.snd h)).symm⟩
  · rintro ⟨x,i,rfl,rfl⟩
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_ofFn.mpr ⟨(ZMod.finEquiv k).symm i,rfl⟩,List.mem_ofFn.mpr ⟨finSumFinEquiv x,?_⟩⟩
    simp [base]
theorem mem_sourcePairs (u v : GV g k) :
    (code g k u,code g k v) ∈ sourcePairs g k ↔
      ∃ i : Fin g.left, ∃ j : Fin g.right, g.edge i j=true ∧
        u=(Sum.inl i,Sum.inl 0) ∧ v=(Sum.inr j,Sum.inl 0) := by
  simp only [sourcePairs,List.mem_ofFn]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨(edgeEquiv g e).val.1,(edgeEquiv g e).val.2,?_,
      ((code g k).injective (congrArg Prod.fst h)).symm,
      ((code g k).injective (congrArg Prod.snd h)).symm⟩
    simpa only [BipartiteInput.edgeSet,Finset.mem_filter,Finset.mem_univ,true_and] using (edgeEquiv g e).prop
  · rintro ⟨i,j,h,rfl,rfl⟩
    let e : g.edgeSet := ⟨(i,j),by simpa only [BipartiteInput.edgeSet,Finset.mem_filter,Finset.mem_univ,true_and] using h⟩
    exact ⟨(edgeEquiv g).symm e,by simp [e]⟩
theorem outputRows_adj (u v : GV g k) :
    (code g k u,code g k v) ∈ outputRows g k ↔ CycleGadgetAdj g.graph u v := by
  simp only [outputRows,List.mem_append,both_mem,Prod.swap_prod_mk,mem_cyclePairs,mem_leafPairs,mem_sourcePairs]
  constructor
  · rintro (((hc|hl)|(hc|hl))|(hs|hs))
    · obtain ⟨x,i,rfl,rfl⟩:=hc; exact .cycle x i
    · obtain ⟨x,i,rfl,rfl⟩:=hl; exact .leaf x i
    · obtain ⟨x,i,rfl,rfl⟩:=hc; exact .cycleRev x i
    · obtain ⟨x,i,rfl,rfl⟩:=hl; exact .leafRev x i
    · obtain ⟨i,j,h,rfl,rfl⟩:=hs; exact .source h
    · obtain ⟨i,j,h,rfl,rfl⟩:=hs; exact .source h
  · intro h
    cases h with
    | cycle x i => exact Or.inl (Or.inl (Or.inl ⟨x,i,rfl,rfl⟩))
    | cycleRev x i => exact Or.inl (Or.inr (Or.inl ⟨x,i,rfl,rfl⟩))
    | leaf x i => exact Or.inl (Or.inl (Or.inr ⟨x,i,rfl,rfl⟩))
    | leafRev x i => exact Or.inl (Or.inr (Or.inr ⟨x,i,rfl,rfl⟩))
    | @source x y h =>
      cases x with
      | inl i => cases y with
        | inl j => exact h.elim
        | inr j => exact Or.inr (Or.inl ⟨i,j,h,rfl,rfl⟩)
      | inr j => cases y with
        | inl i => exact Or.inr (Or.inr ⟨i,j,h,rfl,rfl⟩)
        | inr i => exact h.elim
end HomHardness.Blocks.CycleEncoding
