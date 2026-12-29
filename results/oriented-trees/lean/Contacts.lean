import Transition

/-! The lead's noTransition argument on the concrete minimal lift.
Only the two small bounds on contacts need to come from tree geometry. -/

namespace Triad.Affine
variable {V M : Type} {n : Nat} {E : V → V → Prop} {D : Domain V M}
  {W : Marks D n} {S : MapN V n → Prop} {x y u v : Fin n → V}

structure Contacts (S : MapN V n → Prop) (far near : Fin n → V) : Prop where
  leaves : ∀ a b c d, S a → S b → S c → S d →
    a far = b far ∨ a far = c far ∨ a far = d far ∨
    b far = c far ∨ b far = d far ∨ c far = d far
  branch : ∀ a b c d, S a → S b → S c → S d →
    a far = b far → a near ≠ b near → c far = d far → c near ≠ d near → a far = c far

namespace Marks

def Joint (W : Marks D n) (S : MapN V n → Prop) (x y : Fin n → V) :=
  ∀ s t, S s → S t → s x = t x → s y = t y → W.label s = W.label t

/-- Any two distinct indices in a segment have one of these forms.
The first is an interior index, the second is an interior index, or
they are the two ends, in either order. -/
def Pair (W : Marks D n) (S : MapN V n → Prop) (x y u v : Fin n → V) :=
  W.Plane S u ∨ ((u = x ∨ u = y) ∧ (W.Plane S v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)))

namespace Lifted
variable (L : W.Lifted E S) (d : D.Divisor (Poly E))
include L d

theorem joint (h : W.Ends S E x y) : W.Joint S x y := by
  intro s t hs ht l r
  have a : W.Moves S x (D.g.diff (W.label t) (W.label s)) := L.transfer d hs ht l
  have b : W.Moves S y (D.g.diff (W.label t) (W.label s)) := L.transfer d hs ht r
  have e := D.g.diff_add (W.label t) (W.label s)
  generalize D.g.diff (W.label t) (W.label s) = p at a b e
  obtain ⟨i,j⟩ := p
  by_cases z : i = D.g.zero
  · subst i
    by_cases w : j = D.g.zero
    · simpa [w,Group.plus,D.g.left] using e
    · exact (L.incompatible h.last (L.vertical_of d b w) h.wide).elim
  · exact (L.incompatible h.first h.vertical (L.wide_of d a z)).elim

theorem planeImpossible (c : Contacts S u v) (p : W.Plane S u) : False := by
  obtain ⟨r,ne⟩ := d.nontrivial
  obtain ⟨a,ha,ea⟩ := L.onto (r,r)
  obtain ⟨b,hb,eb⟩ := L.onto (r,D.g.zero)
  obtain ⟨f,hf,ef⟩ := L.onto (D.g.zero,r)
  obtain ⟨g,hg,eg⟩ := L.onto (D.g.zero,D.g.zero)
  rcases c.leaves a b f g ha hb hf hg with h|h|h|h|h|h
  · exact ne (congrArg Prod.snd (ea.symm.trans ((p _ _ ha hb h).trans eb)))
  · exact ne (congrArg Prod.fst (ea.symm.trans ((p _ _ ha hf h).trans ef)))
  · exact ne (congrArg Prod.fst (ea.symm.trans ((p _ _ ha hg h).trans eg)))
  · exact ne (congrArg Prod.fst (eb.symm.trans ((p _ _ hb hf h).trans ef)))
  · exact ne (congrArg Prod.fst (eb.symm.trans ((p _ _ hb hg h).trans eg)))
  · exact ne (congrArg Prod.snd (ef.symm.trans ((p _ _ hf hg h).trans eg)))

omit L d in
theorem branchImpossible (c : Contacts S u v) (j : W.Joint S u v) (vary : Varies S u)
    {p} (m : W.Moves S u p) (nz : p ≠ D.g.origin) : False := by
  have other (a) (ha : S a) : ∃ b, S b ∧ a u = b u ∧ a v ≠ b v := by
    obtain ⟨b,hb,same,e⟩ := m _ ha
    refine ⟨b,hb,same,fun eq => nz ?_⟩
    rw [← j a b ha hb same eq] at e
    have f := D.g.cancel p.1 D.g.zero (W.label a).1
      ((congrArg Prod.fst e.symm).trans (D.g.left _).symm)
    have g := D.g.cancel p.2 D.g.zero (W.label a).2
      ((congrArg Prod.snd e.symm).trans (D.g.left _).symm)
    exact Prod.ext f g
  obtain ⟨a,f,ha,hf,ne⟩ := vary
  obtain ⟨b,hb,s,t⟩ := other a ha
  obtain ⟨g,hg,r,w⟩ := other f hf
  exact ne (c.branch a b f g ha hb hf hg s t r w)

theorem noContacts (h : W.Ends S E x y) (pair : W.Pair S x y u v) (c : Contacts S u v) :
    False := by
  rcases pair with p | ⟨endpt,rest⟩
  · exact L.planeImpossible d c p
  have joint' : W.Joint S u v := by
    rcases rest with p | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun a b ha hb _ => p a b ha hb
    · exact L.joint d h
    · exact fun a b ha hb e f => L.joint d h a b ha hb f e
  obtain ⟨r,ne⟩ := d.nontrivial
  rcases endpt with rfl|rfl
  · exact branchImpossible c joint' h.first (h.vertical r) (fun eq => ne (congrArg Prod.snd eq))
  · obtain ⟨z,m⟩ := h.wide r
    exact branchImpossible c joint' h.last m (fun eq => ne (congrArg Prod.fst eq))

#print axioms noContacts
end Lifted
end Marks

/-- Remaining geometric implication for a fixed digraph. -/
def ContactBound (E : V → V → Prop) := ∀ {M : Type} {D : Domain V M} {n : Nat}
    (W : Marks D n) (S : MapN V n → Prop) (x y : Fin n → V),
    D.Divisor (Poly E) → W.Lifted E S → W.Ends S E x y →
    ∃ u v, W.Pair S x y u v ∧ Contacts S u v

theorem meetSD_of_contacts (external : FiniteDivisorTheorem V) (finite : Listed V)
    (E : V → V → Prop) (tay : ∃ o, Poly E o ∧ Taylor o) (bound : ContactBound E) :
    MeetSD (Poly E) := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨_,_,_,W,S,x,y,d,_,L,h,_⟩ := liftTransition external finite E tay failure
  obtain ⟨_,_,pair,c⟩ := bound W S x y d L h
  exact L.noContacts d h pair c

#print axioms meetSD_of_contacts
end Triad.Affine
