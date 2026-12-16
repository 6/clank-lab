import Deck
namespace Marin.Paths
open Set Topology Filter
noncomputable section
variable (r : Root)

def W := Set.range axes
instance : Finite W := by unfold W; infer_instance
instance : TopologicalSpace W := ⊥
instance : DiscreteTopology W := ⟨rfl⟩
def word (s : W) := Classical.choose s.property
lemma realizes (s : W) : axes (word s) = s.val := Classical.choose_spec s.property

lemma separate (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.InjOn (proj r) := by
  have one (s : W) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, move r (word s) y ∈ U → move r (word s) y = y := by
    by_cases h : move r (word s) x = x
    · exact ⟨univ,isOpen_univ,mem_univ _,fun y _ _ =>
        same_move r (w := []) (funext (free r h)) y⟩
    obtain ⟨u,v,a,b,c,d,e⟩ := t2_separation (Ne.symm h)
    exact ⟨u ∩ move r (word s) ⁻¹' v,a.inter (b.preimage (move r _).continuous),
      ⟨c,d⟩,fun _ hy hz => (Set.disjoint_left.mp e hz.1 hy.2).elim⟩
  choose U op mem sep using one
  refine ⟨⋂ s, U s,isOpen_iInter_of_finite op,mem_iInter.mpr mem,?_⟩
  intro y hy z hz h
  obtain ⟨w,hw⟩ := (fiber r y z).mp h
  let s : W := ⟨axes w,w,rfl⟩
  have eq := (same_move r (w := w) (realizes s) y).trans hw
  exact (sep s y (mem_iInter.mp hy s) (eq.symm ▸ mem_iInter.mp hz s)).symm.trans eq

lemma proj_open : IsOpenMap (proj r) := by
  intro U op
  have q : IsQuotientMap (proj r) := isQuotientMap_quotient_mk'
  refine (congrArg (fun t => @IsOpen _ t (proj r '' U)) q.eq_coinduced).mpr (show IsOpen (proj r ⁻¹' (proj r '' U)) from ?_)
  have eq : proj r ⁻¹' (proj r '' U) = ⋃ w, move r w ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨w,hw⟩ := (fiber r x y).mp h.symm
      exact mem_iUnion.mpr ⟨w,show move r w x ∈ U from hw.symm ▸ hy⟩
    · intro h
      obtain ⟨w,hw⟩ := mem_iUnion.mp h
      exact ⟨_,hw,invariant r w x⟩
  rw [eq]
  exact isOpen_iUnion fun w => op.preimage (move r w).continuous

theorem covering : IsCoveringMap (proj r) := by
  classical
  letI : Nonempty X := ⟨base⟩
  apply IsFiberBundle.isCoveringMap (F := W)
  intro b
  obtain ⟨x,rfl⟩ : ∃ x, proj r x = b := Quotient.exists_rep b
  obtain ⟨U,op,hx,inj⟩ := separate r x
  let V := proj r '' U
  have vo : IsOpen V := proj_open r _ op
  let e := PartialHomeomorph.ofContinuousOpen (inj.toPartialEquiv (proj r) U)
    (proj r).continuous.continuousOn (proj_open r) op
  have existsSheet (y : X) : ∃ s : W, proj r y ∈ V →
      move r (word s) (e.symm (proj r y)) = y := by
    by_cases h : proj r y ∈ V
    · obtain ⟨w,hw⟩ := (fiber r _ y).mp (e.right_inv h)
      let s : W := ⟨axes w,w,rfl⟩
      exact ⟨s,fun _ => (same_move r (w := w) (realizes s) _).trans hw⟩
    · exact ⟨⟨axes [],[],rfl⟩,fun m => (h m).elim⟩
  choose sheet lift using existsSheet
  have label (s : W) (y : X) (hy : y ∈ U) : sheet (move r (word s) y) = s := by
    have h := lift (move r (word s) y) (by rw [invariant]; exact ⟨y,hy,rfl⟩)
    rw [invariant, show e.symm (proj r y) = y from e.left_inv hy] at h
    exact Subtype.ext ((realizes _).symm.trans ((axes_eq r h).trans (realizes s)))
  have cont : ContinuousOn sheet (proj r ⁻¹' V) := by
    intro y hy
    let w := word (sheet y)
    have mem : move r w.reverse y ∈ U := by
      have hh := congrArg (move r w.reverse) (lift y hy)
      change move r w.reverse (move r w _) = _ at hh
      rw [reverse] at hh
      rw [← hh]
      exact e.map_target hy
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := sheet y)).congr_of_eventuallyEq
    filter_upwards [(op.preimage (move r w.reverse).continuous).mem_nhds mem] with z hz
    have h := label (sheet y) _ hz
    have eq : move r w (move r w.reverse z) = z := by simpa using reverse r w.reverse z
    exact (congrArg sheet eq).symm.trans h
  let action : X × W → X := fun p => move r (word p.2) p.1
  have act : Continuous action := continuous_prod_of_discrete_right.mpr
    (fun s => (move r (word s)).continuous)
  let t : PartialHomeomorph X (Y r × W) := {
    toFun := fun y => (proj r y,sheet y)
    invFun := fun p => action (e.symm p.1,p.2)
    source := proj r ⁻¹' V
    target := V ×ˢ univ
    map_source' := fun _ h => ⟨h,mem_univ _⟩
    map_target' := by
      rintro ⟨y,s⟩ ⟨h,_⟩
      change proj r (move r (word s) (e.symm y)) ∈ V
      rw [invariant,show proj r (e.symm y) = y from e.right_inv h]
      exact h
    left_inv' := lift
    right_inv' := by
      rintro ⟨y,s⟩ ⟨h,_⟩
      exact Prod.ext ((invariant r _ _).trans (e.right_inv h)) (label s _ (e.map_target h))
    open_source := vo.preimage (proj r).continuous
    open_target := vo.prod isOpen_univ
    continuousOn_toFun := (proj r).continuous.continuousOn.prodMk cont
    continuousOn_invFun := act.comp_continuousOn
      ((e.continuousOn_symm.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
        continuous_snd.continuousOn)
  }
  exact ⟨⟨t,V,vo,rfl,rfl,fun _ _ => rfl⟩,x,hx,rfl⟩

#print axioms covering
end
end Marin.Paths
