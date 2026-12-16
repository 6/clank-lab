import Mathlib.Topology.Homotopy.Lifting

/- A common trivialization for the permutation and cube covers. -/
namespace Marin.Paths
open Set Topology Filter
noncomputable section

theorem finiteSheets {E B L : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace B] [Finite L] (p : C(E,B)) (sur : Function.Surjective p)
    (op : IsOpenMap p) (a : L → C(E,E)) (i : L) (id : ∀ x, a i x = x)
    (inv : ∀ l, ∃ b : C(E,E), Function.LeftInverse b (a l) ∧ Function.RightInverse b (a l))
    (fiber : ∀ x y, p x = p y ↔ ∃ l, a l x = y)
    (free : ∀ x, Function.Injective fun l => a l x) : IsCoveringMap p := by
  classical
  letI : TopologicalSpace L := ⊥
  letI : DiscreteTopology L := ⟨rfl⟩
  have fixed (l) (x) : p (a l x) = p x := ((fiber _ _).mpr ⟨l,rfl⟩).symm
  apply IsFiberBundle.isCoveringMap (F := L)
  intro z
  obtain ⟨x,rfl⟩ := sur z
  letI : Nonempty E := ⟨x⟩
  have one (l : L) : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, a l y ∈ U → a l y = y := by
    by_cases h : a l x = x
    · rw [show l = i from free x (h.trans (id x).symm)]
      exact ⟨univ,isOpen_univ,mem_univ _,fun y _ _ => id y⟩
    obtain ⟨u,v,c,d,e,f,g⟩ := t2_separation (Ne.symm h)
    exact ⟨u ∩ a l ⁻¹' v,c.inter (d.preimage (a l).continuous),
      ⟨e,f⟩,fun _ hy hz => (Set.disjoint_left.mp g hz.1 hy.2).elim⟩
  choose U₀ op₀ mem sep using one
  let U := ⋂ l, U₀ l
  have uo : IsOpen U := isOpen_iInter_of_finite op₀
  have hx : x ∈ U := mem_iInter.mpr mem
  have inj : U.InjOn p := by
    intro y hy w hw h
    obtain ⟨l,rfl⟩ := (fiber y w).mp h
    exact (sep l y (mem_iInter.mp hy l) (mem_iInter.mp hw l)).symm
  let V := p '' U
  have vo : IsOpen V := op _ uo
  let e := PartialHomeomorph.ofContinuousOpen (inj.toPartialEquiv p U)
    p.continuous.continuousOn op uo
  have existsSheet (y : E) : ∃ l : L, p y ∈ V → a l (e.symm (p y)) = y := by
    by_cases h : p y ∈ V
    · obtain ⟨l,hl⟩ := (fiber _ y).mp (e.right_inv h)
      exact ⟨l,fun _ => hl⟩
    exact ⟨i,fun m => (h m).elim⟩
  choose sheet lift using existsSheet
  have label (l : L) (y : E) (hy : y ∈ U) : sheet (a l y) = l := by
    have h := lift (a l y) (by rw [fixed]; exact ⟨y,hy,rfl⟩)
    rw [fixed, show e.symm (p y) = y from e.left_inv hy] at h
    exact free y h
  have cont : ContinuousOn sheet (p ⁻¹' V) := by
    intro y hy
    obtain ⟨b,bl,br⟩ := inv (sheet y)
    have mem : b y ∈ U := by
      have hh := congrArg b (lift y hy)
      rw [bl _] at hh
      rw [← hh]
      exact e.map_target hy
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := sheet y)).congr_of_eventuallyEq
    filter_upwards [(uo.preimage b.continuous).mem_nhds mem] with w hw
    exact (congrArg sheet (br w)).symm.trans (label (sheet y) _ hw)
  let action : E × L → E := fun q => a q.2 q.1
  have act : Continuous action := continuous_prod_of_discrete_right.mpr (fun l => (a l).continuous)
  let t : PartialHomeomorph E (B × L) := {
    toFun := fun y => (p y,sheet y)
    invFun := fun q => action (e.symm q.1,q.2)
    source := p ⁻¹' V
    target := V ×ˢ univ
    map_source' := fun _ h => ⟨h,mem_univ _⟩
    map_target' := by
      rintro ⟨y,l⟩ ⟨h,_⟩
      change p (a l (e.symm y)) ∈ V
      rw [fixed,show p (e.symm y) = y from e.right_inv h]
      exact h
    left_inv' := lift
    right_inv' := by
      rintro ⟨y,l⟩ ⟨h,_⟩
      exact Prod.ext ((fixed _ _).trans (e.right_inv h)) (label l _ (e.map_target h))
    open_source := vo.preimage p.continuous
    open_target := vo.prod isOpen_univ
    continuousOn_toFun := p.continuous.continuousOn.prodMk cont
    continuousOn_invFun := act.comp_continuousOn
      ((e.continuousOn_symm.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
        continuous_snd.continuousOn)
  }
  exact ⟨⟨t,V,vo,rfl,rfl,fun _ _ => rfl⟩,x,hx,rfl⟩

end
end Marin.Paths
