import Fiber

/-! Extract a segment between independent ends. We only need the
first-coordinate projection and its kernel. A count of lines and
an assumption about the order of the quotient are unnecessary. -/
namespace Triad.Affine

variable {V M : Type} {n : Nat} {E : V → V → Prop} {D : Domain V M}
  {W : Marks D n} {S : MapN V n → Prop} {x y v : Fin n → V}

namespace Marks

/-- A nonempty walk, with all intermediate positions determining the
label. No simplicity assumption. -/
inductive Segment (W : Marks D n) (S : MapN V n → Prop) (E : V → V → Prop)
    (x : Fin n → V) : (Fin n → V) → Prop
  | edge {y : Fin n → V} : (Edge E x y ∨ Edge E y x) → Segment W S E x y
  | step {v y : Fin n → V} : Segment W S E x v → W.Plane S v →
      (Edge E v y ∨ Edge E y v) → Segment W S E x y

structure Ends (W : Marks D n) (S : MapN V n → Prop) (E : V → V → Prop)
    (x y : Fin n → V) : Prop where
  first : Varies S x
  last : Varies S y
  vertical : W.Vertical S x
  wide : W.Wide S y
  interior : Segment W S E x y

namespace Lifted
variable (L : W.Lifted E S) (d : D.Divisor (Poly E))
include L d

theorem slice (minimal : D.Minimal (Poly E))
    (p q : Fin n → V) (inside : ∀ s, S s → D.B (s p) ∧ D.B (s q))
    (onto : ∀ a b, ∃ s, S s ∧ D.q (s p) = a ∧ D.q (s q) = b)
    {s} (hs : S s) (b : M) : ∃ t, S t ∧ s p = t p ∧ D.q (t q) = b := by
  let U := fun z => ∃ t, S t ∧ z = t p ∧ D.q (t q) = b
  have closed : Closed (Poly E) U := by
    intro o ho a ha
    obtain ⟨F⟩ := d.linear o ho
    let t := fun i => Classical.choose (ha i)
    have h := fun i => Classical.choose_spec (ha i)
    refine ⟨compose o t,L.closed _ ho t (fun i => (h i).1),
      congrArg o.f (funext fun i => (h i).2.1),?_⟩
    unfold compose
    rw [F.descends _ (fun i => (inside _ (h i).1).2)]
    exact (congrArg F.f (funext fun i => (h i).2.2)).trans (F.idem b)
  have full : D.Covers U := by
    intro a
    obtain ⟨t,ht,f,g⟩ := onto a b
    exact ⟨t p,⟨t,ht,rfl,g⟩,f⟩
  refine minimal.small U closed full ?_ _ (inside s hs).1
  rintro z ⟨t,ht,rfl,_⟩
  exact (inside _ ht).1

theorem atX (minimal : D.Minimal (Poly E)) : W.Vertical S W.X := by
  intro b s hs
  obtain ⟨t,ht,e,f⟩ := L.slice d minimal W.X W.Y
    (fun s h => ⟨(W.sum d s (L.solution s h)).1,(W.sum d s (L.solution s h)).2.1⟩)
    (fun a b => by
      obtain ⟨s,h,u⟩ := L.onto (a,b)
      exact ⟨s,h,congrArg Prod.fst u,congrArg Prod.snd u⟩)
    hs (D.g.add b (W.label s).2)
  refine ⟨t,ht,e,Prod.ext ?_ f⟩
  exact (congrArg D.q e.symm).trans (D.g.left _).symm

theorem atY (minimal : D.Minimal (Poly E)) : W.Wide S W.Y := by
  intro a
  refine ⟨D.g.zero,?_⟩
  intro s hs
  obtain ⟨t,ht,e,f⟩ := L.slice d minimal W.Y W.X
    (fun s h => ⟨(W.sum d s (L.solution s h)).2.1,(W.sum d s (L.solution s h)).1⟩)
    (fun a b => by
      obtain ⟨s,h,u⟩ := L.onto (b,a)
      exact ⟨s,h,congrArg Prod.snd u,congrArg Prod.fst u⟩)
    hs (D.g.add a (W.label s).1)
  refine ⟨t,ht,e,Prod.ext f ?_⟩
  exact (congrArg D.q e.symm).trans (D.g.left _).symm

omit L d in
theorem span (l : W.Vertical S x) (r : W.Wide S y) (p q) :
    ∃ z, W.Related S x p z ∧ W.Related S y z q := by
  obtain ⟨b,h⟩ := r (D.g.add q.1 (D.g.neg p.1))
  let k := D.g.add q.2 (D.g.neg b)
  refine ⟨(p.1,k),?_,?_⟩
  · unfold Related Group.diff
    rw [D.g.inv]
    exact l _
  · have e : D.g.add q.2 (D.g.neg k) = b := by
      apply D.g.cancel _ _ k
      rw [D.g.sub_add,D.g.comm b]
      exact (D.g.sub_add _ _).symm
    unfold Related Group.diff
    rw [e]
    exact h

omit d in
theorem incompatible (vary : Varies S v) (l : W.Vertical S v) (r : W.Wide S v) : False := by
  obtain ⟨s,t,hs,ht,ne⟩ := vary
  let U := fun u => S u ∧ s v = u v
  have closed : Sub E U := by
    intro o ho a ha
    refine ⟨L.closed _ ho a (fun i => (ha i).1),?_⟩
    exact (o.idem _).symm.trans (congrArg o.f (funext fun i => (ha i).2))
  have full : W.Full U := by
    intro q
    obtain ⟨p,a,b⟩ := span l r (W.label s) q
    obtain ⟨u,hu,su,e⟩ := move a hs rfl
    obtain ⟨w,hw,uw,f⟩ := move b hu e
    exact ⟨w,⟨hw,su.trans uw⟩,f⟩
  exact ne (L.minimal U closed full (fun _ h => h.1) t ht).2

theorem transition (minimal : D.Minimal (Poly E)) : ∃ x y, W.Ends S E x y := by
  have start := L.atX d minimal
  have stop := L.atY d minimal
  have aux (v) (path : Path E S W.X v) :
      (∃ x y, W.Ends S E x y) ∨
      ∃ x, W.Vertical S x ∧ Varies S x ∧ (x = v ∨ W.Segment S E x v ∧ W.Plane S v) ∧
        ¬ W.Wide S v := by
    induction path with
    | start h => exact .inr ⟨_,start,h,.inl rfl,L.incompatible h start⟩
    | @next u v _ edge hv ih =>
      rcases ih with done | ⟨x,l,hx,prev,_⟩
      · exact .inl done
      have seg : W.Segment S E x v := by
        rcases prev with rfl | ⟨seg,p⟩
        · exact .edge edge
        · exact .step seg p edge
      by_cases w : W.Wide S v
      · exact .inl ⟨x,v,hx,hv,l,w,seg⟩
      rcases L.casesAt d v with p | a | b
      · exact .inr ⟨x,l,hx,.inr ⟨seg,p⟩,w⟩
      · exact .inr ⟨v,a,hv,.inl rfl,w⟩
      · exact (w b).elim
  rcases aux W.Y (L.connected d) with done | ⟨_,_,_,_,no⟩
  · exact done
  · exact (no stop).elim

#print axioms transition
#print axioms span
end Lifted
end Marks

theorem liftTransition (external : FiniteDivisorTheorem V) (finite : Listed V)
    (E : V → V → Prop) (tay : ∃ o, Poly E o ∧ Taylor o) (failure : ¬ MeetSD (Poly E)) :
    ∃ (M : Type) (D : Domain V M) (n : Nat) (W : Marks D n) (S : MapN V n → Prop) (x y : Fin n → V),
      D.Divisor (Poly E) ∧ D.Minimal (Poly E) ∧ W.Lifted E S ∧ W.Ends S E x y ∧
      (∀ p q, ∃ z, W.Related S x p z ∧ W.Related S y z q) ∧
      (∀ v s, S s → ∀ j, W.Related S v (W.label s) j →
        ∃ t, S t ∧ s v = t v ∧ W.label t = j) := by
  obtain ⟨M,D,n,W,S,d,m,L,_⟩ := minimalLift external finite E tay failure
  obtain ⟨x,y,h⟩ := L.transition d m
  exact ⟨M,D,n,W,S,x,y,d,m,L,h,Marks.Lifted.span h.vertical h.wide,
    fun _ _ hs _ r => Marks.Lifted.move r hs rfl⟩

#print axioms liftTransition
end Triad.Affine
