import Splice

/-! At a fixed position of the power a label translation possible once
is possible everywhere. This instantiates the minimality argument of
the lead's transfer lemma for the concrete algebra of maps. -/

namespace Triad.Affine
variable {V M : Type} {n : Nat} {E : V → V → Prop} {D : Domain V M}
  {W : Marks D n} {S : MapN V n → Prop}

namespace Group
variable (g : Group M)

def origin := (g.zero,g.zero)
def plus (x y : M × M) := (g.add x.1 y.1,g.add x.2 y.2)
def diff (x y : M × M) := (g.add x.1 (g.neg y.1),g.add x.2 (g.neg y.2))

theorem left (x : M) : g.add g.zero x = x := (g.comm _ _).trans (g.right _)
theorem sub_add (x y : M) : g.add (g.add x (g.neg y)) y = x := by
  rw [g.assoc,g.comm (g.neg y),g.inv,g.right]

theorem diff_add (x y : M × M) : g.plus (g.diff x y) y = x := by
  simp only [plus,diff,g.sub_add]

theorem erase (x y : M × M) : g.plus (g.diff x x) y = y := by
  simp only [plus,diff,g.inv,g.left]

end Group

namespace Marks.Lifted
variable (L : W.Lifted E S) (d : D.Divisor (Poly E))
include L

theorem term_closed {t : Term V (Fin 3)} (ht : t.uses (Poly E))
    (a : Fin 3 → MapN V n) (ha : ∀ i, S (a i)) :
    S (fun v => t.eval (fun o => o.f) (fun i => a i v)) := by
  induction t with
  | var i => exact ha i
  | app o args ih => exact L.closed o ht.1 _ (fun i => ih i (ht.2 i))

def three {α : Type} (x y z : α) (i : Fin 3) : α :=
  if i = 0 then x else if i = 1 then y else z

include d

theorem mix {a b t : MapN V n} (ha : S a) (hb : S b) (ht : S t)
    {v : Fin n → V} (same : a v = b v) :
    ∃ u w, S u ∧ S w ∧ u v = w v ∧ W.label u = W.label t ∧
      W.label w = D.g.plus (D.g.diff (W.label b) (W.label a)) (W.label t) := by
  obtain ⟨m,hm,act⟩ := d.malcev
  let f := fun x p => m.eval (fun o => o.f) (fun i => three x a t i p)
  have ok (x) (hx : S x) : ∀ i, S (three x a t i) := by
    intro i
    unfold three
    split
    · exact hx
    split <;> assumption
  have out (x) (hx : S x) : W.label (f x) =
      D.g.plus (D.g.diff (W.label x) (W.label a)) (W.label t) := by
    apply Prod.ext
    · exact act _ (fun i => (W.sum d _ (L.solution _ (ok x hx i))).1)
    · exact act _ (fun i => (W.sum d _ (L.solution _ (ok x hx i))).2.1)
  refine ⟨f a,f b,L.term_closed hm _ (ok _ ha),L.term_closed hm _ (ok _ hb),?_,
    (out a ha).trans (D.g.erase _ _),out b hb⟩
  apply congrArg (m.eval (fun o => o.f))
  funext i
  unfold three
  split <;> first | exact same | rfl

theorem act {o : Op V} (F : D.Action o) {a : Fin o.n → MapN V n} (ha : ∀ i, S (a i)) :
    W.label (compose o a) =
      (F.f (fun i => (W.label (a i)).1),F.f (fun i => (W.label (a i)).2)) :=
  Prod.ext (F.descends _ (fun i => (W.sum d _ (L.solution _ (ha i))).1))
    (F.descends _ (fun i => (W.sum d _ (L.solution _ (ha i))).2.1))

theorem transfer {v : Fin n → V} {a b : MapN V n} (ha : S a) (hb : S b) (hv : a v = b v) :
    ∀ s, S s → ∃ t, S t ∧ s v = t v ∧
      W.label t = D.g.plus (D.g.diff (W.label b) (W.label a)) (W.label s) := by
  let p := D.g.diff (W.label b) (W.label a)
  let U := fun s => S s ∧ ∃ t, S t ∧ s v = t v ∧ W.label t = D.g.plus p (W.label s)
  have closed : Sub E U := by
    intro o ho x hx
    obtain ⟨F⟩ := d.linear o ho
    let y := fun i => Classical.choose (hx i).2
    have hy := fun i => Classical.choose_spec (hx i).2
    refine ⟨L.closed _ ho x (fun i => (hx i).1),compose o y,
      L.closed _ ho y (fun i => (hy i).1),congrArg o.f (funext fun i => (hy i).2.1),?_⟩
    rw [L.act d F (a := y) (fun i => (hy i).1),L.act d F (fun i => (hx i).1)]
    have shift (i) : W.label (y i) = D.g.plus p (W.label (x i)) := (hy i).2.2
    simp only [shift,Group.plus,F.additive,F.idem]
  have full : W.Full U := by
    intro k
    obtain ⟨t,ht,e⟩ := L.onto k
    obtain ⟨u,w,hu,hw,eq,f,g⟩ := L.mix d ha hb ht hv
    exact ⟨u,⟨hu,w,hw,eq,by rw [f]; exact g⟩,f.trans e⟩
  exact fun s hs => (L.minimal U closed full (fun _ h => h.1) _ hs).2

#print axioms transfer
end Marks.Lifted

namespace Marks
variable (W : Marks D n) (S : MapN V n → Prop) (v : Fin n → V)

def Moves (p : M × M) := ∀ s, S s →
  ∃ t, S t ∧ s v = t v ∧ W.label t = D.g.plus p (W.label s)

def Related (x y : M × M) := W.Moves S v (D.g.diff y x)
def Plane := ∀ s t, S s → S t → s v = t v → W.label s = W.label t
def Wide := ∀ x, ∃ y, W.Moves S v (x,y)
def Vertical := ∀ y, W.Moves S v (D.g.zero,y)

namespace Lifted
variable {W S v} (L : W.Lifted E S) (d : D.Divisor (Poly E))

theorem stay : W.Moves S v D.g.origin := by
  exact fun s hs => ⟨s,hs,rfl,by simp [Group.plus,Group.origin,D.g.left]⟩

theorem move {x y : M × M} (r : W.Related S v x y) {s} (hs : S s) (e : W.label s = x) :
    ∃ t, S t ∧ s v = t v ∧ W.label t = y := by
  obtain ⟨t,ht,same,f⟩ := r s hs
  exact ⟨t,ht,same,by rw [f,e,D.g.diff_add]⟩

include L d

theorem stable {o : Op V} (ho : Poly E o) (F : D.Action o)
    {p : Fin o.n → M × M} (hp : ∀ i, W.Moves S v (p i)) :
    W.Moves S v (F.f (fun i => (p i).1),F.f (fun i => (p i).2)) := by
  obtain ⟨s,hs,e⟩ := L.onto D.g.origin
  let t := fun i => Classical.choose (hp i s hs)
  have ht := fun i => Classical.choose_spec (hp i s hs)
  have eq (i) : W.label (t i) = p i := by
    rw [(ht i).2.2,e]
    simp [Group.plus,Group.origin,D.g.right]
  have same : s v = compose o t v := by
    unfold compose
    rw [show (fun i => t i v) = (fun _ => s v) from funext fun i => (ht i).2.1.symm,o.idem]
  have h := L.transfer d hs (L.closed _ ho t (fun i => (ht i).1)) same
  rw [L.act d F (a := t) (fun i => (ht i).1),e] at h
  have neg : D.g.neg D.g.zero = D.g.zero := (D.g.left _).symm.trans (D.g.inv _)
  simp only [eq,Group.diff,Group.origin,neg,D.g.right] at h
  exact h

theorem wide_of {x y} (m : W.Moves S v (x,y)) (nz : x ≠ D.g.zero) : W.Wide S v := by
  refine d.small (fun z => ∃ w, W.Moves S v (z,w)) ?_ ⟨_,stay⟩ ⟨x,⟨y,m⟩,nz⟩
  intro o ho a ha
  obtain ⟨F⟩ := d.linear o ho
  let b := fun i => Classical.choose (ha i).2
  rw [F.descends a (fun i => (ha i).1)]
  exact ⟨F.f b,L.stable d ho F (p := fun i => (D.q (a i),b i))
    (fun i => Classical.choose_spec (ha i).2)⟩

theorem vertical_of {y} (m : W.Moves S v (D.g.zero,y)) (nz : y ≠ D.g.zero) :
    W.Vertical S v := by
  refine d.small (fun z => W.Moves S v (D.g.zero,z)) ?_ stay ⟨y,m,nz⟩
  intro o ho a ha
  obtain ⟨F⟩ := d.linear o ho
  have h := L.stable d ho F (p := fun i => (D.g.zero,D.q (a i))) (fun i => (ha i).2)
  rw [F.descends a (fun i => (ha i).1)]
  simpa only [F.idem] using h

theorem casesAt (v : Fin n → V) : W.Plane S v ∨ W.Vertical S v ∨ W.Wide S v := by
  by_cases pl : W.Plane S v
  · exact .inl pl
  unfold Plane at pl
  simp only [Classical.not_forall] at pl
  obtain ⟨s,t,hs,ht,e,ne⟩ := pl
  have m : W.Moves S v (D.g.diff (W.label t) (W.label s)) := L.transfer d hs ht e
  generalize hd : D.g.diff (W.label t) (W.label s) = p at m
  obtain ⟨x,y⟩ := p
  by_cases a : x = D.g.zero
  · subst x
    refine .inr (.inl (L.vertical_of d m ?_))
    intro h
    have f := D.g.diff_add (W.label t) (W.label s)
    rw [hd,h] at f
    exact ne (by simpa [Group.plus,D.g.left] using f)
  · exact .inr (.inr (L.wide_of d m a))

#print axioms casesAt
end Lifted
end Marks
end Triad.Affine
