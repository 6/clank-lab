import Scene

namespace TwoAnchors
open Finset
variable {V : Type} {R : Ranks V} {o b i j y z x : V}
  {S X Y : Finset V} {T : Bool → Finset V} {t : Table V} {u v : Bool}
  {c p zmax m : ℕ}

theorem Orders.transfer {a d : LinearOrder V} {A : Bool → V → V → Prop}
    (h : @Orders V a Y A c zmax)
    (lt : ∀ i ∈ Y, ∀ j ∈ Y, @LT.lt V d.toLT i j ↔ @LT.lt V a.toLT i j) :
    @Orders V d Y A c zmax := by
  obtain ⟨h,Z,hz,zb,ob⟩ := h
  have trans {L : V → V → Prop} (hh : @OrderedOn V a Y L) : @OrderedOn V d Y L := by
    intro i hi j hj k hk ij jk
    exact hh i hi j hj k hk ((lt _ hi _ hj).mp ij) ((lt _ hj _ hk).mp jk)
  have bd {L : V → V → Prop} {n} (hh : @Bounded V a Y L n) : @Bounded V d Y L n := by
    intro U sub hom
    exact hh U sub fun i hi j hj ij => hom _ hi _ hj ((lt _ (sub hi) _ (sub hj)).mpr ij)
  exact ⟨fun r => trans (h r),Z,trans hz,bd zb,bd ob⟩

theorem HasChain.transfer {a d : LinearOrder V} {A : V → V → Prop}
    (h : @HasChain V a Y A m)
    (lt : ∀ i ∈ Y, ∀ j ∈ Y, @LT.lt V d.toLT i j ↔ @LT.lt V a.toLT i j) :
    @HasChain V d Y A m := by
  obtain ⟨U,sub,card,hom⟩ := h
  exact ⟨U,sub,card,fun i hi j hj ij => hom _ hi _ hj ((lt _ (sub hi) _ (sub hj)).mp ij)⟩

variable (s : Scene S R t o b X T)
include s

theorem Scene.move (hx : x ∈ X) (sub : Y ⊆ T u) :
    ∀ i ∈ Y, ∀ j ∈ Y,
      @LT.lt V (backward s.num o b).toLT i j ↔ @LT.lt V (backward s.num o x).toLT i j := by
  intro i hi j hj
  have d (y) (hy : y ∈ Y) : R.cmp o b x y = !u := by
    have a := s.sep u x hx y (sub hy)
    cases u
    · exact (Ranks.cut s.num o b x y).mpr a
    · rw [Bool.not_true,Bool.eq_false_iff]
      exact fun eq => (show up R S.card o b y x from a).not_gt ((Ranks.cut s.num o b x y).mp eq)
  change up R S.card o b j i ↔ up R S.card o x j i
  unfold up
  rw [← Ranks.cut s.num,← Ranks.cut s.num,
    nextCut R o b x j i (s.disjoint hx (sub hj)) (s.disjoint hx (sub hi))
      ((d _ hj).trans (d _ hi).symm)]

theorem Scene.orders (hx : x ∈ X) (sub : Y ⊆ T u) (hc : 1 ≤ c) (cap : CycleCap S t c) :
    @Orders V (backward s.num o b) Y (Rear t o x) c (c+1) := by
  have hy : Y ⊆ others S o x := by
    intro i hi
    obtain ⟨h₁,h₂,_⟩ := s.col u i (sub hi)
    exact others_mem.mpr ⟨h₁,h₂,s.disjoint hx (sub hi)⟩
  have q := rearOrders s.num s.g s.ho (s.row _ hx).2.1 hc cap
  exact (@Orders.subset V (backward s.num o x) _ _ _ _ _ q hy).transfer (s.move hx sub)

open scoped Classical in
theorem Scene.witness {K : Paint V} (hc : 1 ≤ c) (hp : c ≤ p) (cap : CycleCap S t c)
    (size : gridBound c p < S.card)
    (rich : Rich S s.num c K (Rear t))
    (rows : S.card ≤ 2*density*X.card)
    (degree : ∀ u x, x ∈ X → S.card ≤ density * ((T u).filter (Link R K o b v x)).card) :
    @Witness V Vᵒᵈ (forward s.num o b) (backward s.num o b) (ribbon t o b) X T (2*p) c := by
  let E := fun (_ : Bool) => Link R K o b v
  have sub : X ⊆ others S o b := by
    intro i hi
    obtain ⟨a,d,e⟩ := s.row _ hi
    exact others_mem.mpr ⟨a,d,e.symm⟩
  have ht (w) : (T w).card ≤ S.card :=
    card_le_card (show T w ⊆ S from fun i h => (s.col w i h).1)
  have row := @Orders.subset V (forward s.num o b) _ _ _ _ _
    (frontOrders s.num s.g s.ho s.ob hc cap) sub
  have col (w x) (hx : x ∈ X) (Y) (hy : Y ⊆ T w) (_ : ∀ y ∈ Y, E w x y) :=
    s.orders hx hy hc cap
  have dense (w x) (hx : x ∈ X) (Y) (hy : Y ⊆ T w)
      (he : ∀ y ∈ Y, E w x y) (hs : S.card ≤ 2*density*Y.card) :
      @HasChain V (backward s.num o b) Y (Rear t o x v) (spanSize density (2*c)) := by
    obtain ⟨a,d,_⟩ := s.row _ hx
    have hh := rich o s.ho x a d v Y (fun y h => (he y h).1) hs
    exact hh.transfer (s.move hx hy)
  have grid := @extract_grid V V (forward s.num o b) (backward s.num o b) X T
    (Front t o b) (fun _ => Rear t o) E c (c+1) S.card density (2*p) (2*c)
    v (by decide) (by omega) size rows ht degree row col dense
  exact @realize V Vᵒᵈ (forward s.num o b) (backward s.num o b) (ribbon t o b) X T
    E (2*p) c s.locality (fun _ _ hx _ hy e => s.eligibility hx hy e.2) grid

#print axioms Scene.witness
end TwoAnchors
