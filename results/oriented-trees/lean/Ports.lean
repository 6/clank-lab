import Restriction
import Induced

/-! Collapse each interior component. A boundary vertex has one
port, and an interior component has one port per side it touches. -/
namespace Triad.Graph.Band
open Tree
variable {V : Type} {G : Graph V} {h : Int} (K : G.Band h)

def node : K.Point → K.Node := Sum.elim (fun x => ⟨x.val,x.property.1⟩)
  (fun y => ⟨y.val,y.property.1⟩)

theorem height (x : K.Point) : G.z (K.node x).val = if x.isRight then h else 0 := by
  rcases x with a|a
  · exact a.property.2
  · have e : h - G.z a.val = 0 := a.property.2
    exact show G.z a.val = h by omega

theorem node_inj (x y : K.Point) (eq : K.node x = K.node y) : x = y := by
  have e := K.height x
  rw [eq,K.height] at e
  have pos := K.pos
  cases x <;> cases y <;> simp only [Sum.isRight,ite_true,Bool.false_eq_true,ite_false] at e
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : K.Node => z.val) eq))
  · omega
  · omega
  · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : K.Node => z.val) eq))

def inner (a : K.Node) := 0 < G.z a.val ∧ G.z a.val < h

theorem rim (x : K.Point) : ¬ K.inner (K.node x) := by
  unfold inner
  rw [K.height]
  split <;> omega

theorem classify (a : K.Node) : K.inner a ∨ ∃ x, a = K.node x := by
  have b := K.range a
  by_cases e : G.z a.val = 0
  · exact .inr ⟨.inl ⟨_,a.property,e⟩,rfl⟩
  by_cases f : G.z a.val = h
  · exact .inr ⟨.inr ⟨_,a.property,show h - G.z a.val = 0 by omega⟩,rfl⟩
  exact .inl ⟨by omega,by omega⟩

theorem esymm {a b} (e : K.E a b) : K.E b a := Or.symm e

def clusters : Setoid K.Node where
  r a b := a = b ∨ Link K.E K.inner a b
  iseqv := ⟨fun _ => .inl rfl,fun e => e.imp Eq.symm (Link.symm K.esymm),by
    rintro a b c (rfl|l) (rfl|u)
    · exact .inl rfl
    · exact .inr u
    · exact .inr l
    · exact .inr (l.trans u)⟩

abbrev U := Quotient K.clusters
def p (a : K.Node) : K.U := Quotient.mk K.clusters a
def C (u v : K.U) := u ≠ v ∧ ∃ a b, K.E a b ∧ K.p a = u ∧ K.p b = v

theorem joint {a b} (i : K.inner a) (j : K.inner b) (e : K.E a b) :
    K.p a = K.p b := Quotient.sound (show a = b ∨ Link K.E K.inner a b from
      .inr (.step (.self i) e j))

theorem first : Contract K.E K.C K.p where
  onto := Quotient.exists_rep
  connected := by
    intro a b eq
    rcases (show a = b ∨ Link K.E K.inner a b from Quotient.exact eq) with rfl|l
    · exact .self
    clear eq
    induction l with
    | self => exact .self
    | step prev e hb ih => exact .step ih e (K.joint prev.right hb e)
  image := Iff.rfl

def loc (x : K.Point) := K.p (K.node x)

theorem singleton {a x} (e : K.p a = K.loc x) : a = K.node x :=
  (show a = K.node x ∨ Link K.E K.inner a (K.node x) from Quotient.exact e).resolve_right
    (fun g => K.rim x g.right)

theorem loc_inj {x y} (e : K.loc x = K.loc y) : x = y := K.node_inj x y (K.singleton e)

theorem csymm {u v} (e : K.C u v) : K.C v u := by
  obtain ⟨n,a,b,f,x,y⟩ := e
  exact ⟨Ne.symm n,b,a,K.esymm f,y,x⟩

theorem rimEdge {u v} (e : K.C u v) :
    (∃ x, u = K.loc x) ∨ ∃ y, v = K.loc y := by
  obtain ⟨ne,a,b,f,rfl,rfl⟩ := e
  rcases K.classify a with i|⟨x,rfl⟩
  · rcases K.classify b with j|⟨y,rfl⟩
    · exact (ne (K.joint i j f)).elim
    exact .inr ⟨_,rfl⟩
  exact .inl ⟨_,rfl⟩

theorem locEdge {x y} (e : K.C (K.loc x) (K.loc y)) :
    K.E (K.node x) (K.node y) ∧ h = 1 ∧ x.isRight ≠ y.isRight := by
  obtain ⟨_,a,b,f,l,r⟩ := e
  rw [K.singleton l,K.singleton r] at f
  have jump : UnitStep (G.z (K.node x).val) (G.z (K.node y).val) :=
    Or.imp (fun t => G.rise t) (fun t => G.rise t) f
  rw [K.height,K.height] at jump
  have pos := K.pos
  refine ⟨f,?_⟩
  unfold UnitStep at jump
  revert jump
  cases x.isRight <;> cases y.isRight <;> simp <;> omega

def Center (u : K.U) := ∀ x, u ≠ K.loc x

theorem innerCenter {a} (e : K.inner a) : K.Center (K.p a) := by
  intro x eq
  exact K.rim x (K.singleton eq ▸ e)

theorem centerInner {a} (e : K.Center (K.p a)) : K.inner a :=
  (K.classify a).resolve_right (by rintro ⟨x,rfl⟩; exact e x rfl)

def Near (u : K.U) (x : K.Point) := u = K.loc x ∨ K.Center u ∧ K.C u (K.loc x)
def J := {z : K.U × Bool // ∃ x, K.Near z.1 x ∧ z.2 = x.isRight}
def base (a : K.J) := a.val.1
def side (a : K.J) := a.val.2
def port (u : K.U) (x : K.Point) (n : K.Near u x) : K.J :=
  ⟨(u,x.isRight),x,n,rfl⟩
def place (x : K.Point) := K.port (K.loc x) x (.inl rfl)
def D (a b : K.J) := (K.base a = K.base b ∧ K.side a ≠ K.side b) ∨
    K.C (K.base a) (K.base b) ∧ (K.side a = K.side b ∨ h = 1)

theorem extJ {a b} (e : K.base a = K.base b) (f : K.side a = K.side b) :
    a = b := Subtype.ext (Prod.ext e f)

theorem placed {a x} (e : K.base a = K.loc x) : a = K.place x := by
  obtain ⟨y,n,f⟩ := a.property
  change K.Near (K.base a) y at n
  have t := K.loc_inj (e.symm.trans (n.resolve_right (fun k => k.1 x e)))
  subst y
  exact K.extJ e f

theorem place_inj (x y) (e : K.place x = K.place y) : x = y := K.loc_inj (congrArg K.base e)

theorem dsymm {a b} (e : K.D a b) : K.D b a :=
  e.imp (fun g => ⟨g.1.symm,Ne.symm g.2⟩) (fun g => ⟨K.csymm g.1,g.2.imp_left Eq.symm⟩)

theorem cp {u v} (c : K.Center u) (e : K.C u v) : (∃ y, v = K.loc y) ∧ h ≠ 1 := by
  refine ⟨(K.rimEdge e).resolve_left (by rintro ⟨x,k⟩; exact c x k),?_⟩
  obtain ⟨a,rfl⟩ := K.first.onto u
  have ⟨_,_⟩ := K.centerInner c
  omega

theorem around {u x} (c : K.Center u) (e : K.C u (K.loc x)) :
    K.D (K.port u x (.inr ⟨c,e⟩)) (K.place x) := .inr ⟨e,.inl rfl⟩


theorem liftC {u v} (e : K.C u v) :
    ∃ a b, K.D a b ∧ K.base a = u ∧ K.base b = v := by
  by_cases c : K.Center u
  · obtain ⟨⟨y,rfl⟩,_⟩ := K.cp c e
    exact ⟨_,_,K.around c e,rfl,rfl⟩
  obtain ⟨x,ex⟩ := Classical.not_forall.mp c
  obtain rfl := Classical.byContradiction (fun ne => ex ne) (p := u = K.loc x)
  by_cases d : K.Center v
  · exact ⟨_,_,K.dsymm (K.around d (K.csymm e)),rfl,rfl⟩
  obtain ⟨y,ey⟩ := Classical.not_forall.mp d
  obtain rfl := Classical.byContradiction (fun ne => ey ne) (p := v = K.loc y)
  exact ⟨K.place x,K.place y,.inr ⟨e,.inr (K.locEdge e).2.1⟩,rfl,rfl⟩

theorem uniqueSide {a b x y} (e : K.D a b) (f : K.D x y)
    (ne : K.base a ≠ K.base b) (l : K.base a = K.base x) (r : K.base b = K.base y) :
    a = x := by
  by_cases c : K.Center (K.base a)
  · obtain ⟨g,s⟩ := e.resolve_left (fun k => ne k.1)
    obtain ⟨⟨z,t⟩,long⟩ := K.cp c g
    have bEq := (K.placed t).trans (K.placed (r.symm.trans t)).symm
    have u := f.resolve_left (fun k => ne (l.trans (k.1.trans r.symm)))
    exact K.extJ l ((s.resolve_right long).trans
      ((congrArg K.side bEq).trans (u.2.resolve_right long).symm))
  obtain ⟨z,k⟩ := Classical.not_forall.mp c
  have t : K.base a = K.loc z := Classical.byContradiction k
  exact (K.placed t).trans (K.placed (l.symm.trans t)).symm

theorem expansion (tree : Rooted K.E) : Expansion K.D K.C K.base := by
  have neighbor (u) : ∃ v, K.C u v := by
    obtain ⟨T⟩ := K.first.rooted tree u
    obtain ⟨x,hx⟩ := K.low
    obtain ⟨y,hy⟩ := K.flip.low
    have ex : ∃ v, v ≠ u := by
      by_cases e : K.loc (.inl ⟨x,hx⟩) = u
      · exact ⟨K.loc (.inr ⟨y,hy⟩),fun f => by cases K.loc_inj (e.trans f.symm)⟩
      exact ⟨_,e⟩
    obtain ⟨v,n⟩ := ex
    obtain ⟨a,g,_⟩ := (T.all v).first (Ne.symm n)
    exact ⟨a,g.1⟩
  have pair {a b} (e : K.base a = K.base b) (n : a ≠ b) : K.D a b :=
    .inl ⟨e,fun t => n (K.extJ e t)⟩
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,K.dsymm,?_,pair,?_,?_⟩
  · intro u
    obtain ⟨v,e⟩ := neighbor u
    obtain ⟨a,_,_,k,_⟩ := K.liftC e
    exact ⟨a,k⟩
  · intro a b e
    by_cases f : a = b
    · subst b; exact .self
    exact .step .self (pair e f) e
  · intro u v
    constructor
    · exact fun e => ⟨e.1,K.liftC e⟩
    rintro ⟨n,a,b,g,rfl,rfl⟩
    exact (g.resolve_left (fun k => n k.1)).1
  · exact fun e => e.imp And.left And.left
  · intro a b x y e f ne l r
    exact ⟨K.uniqueSide e f ne l r,K.uniqueSide (K.dsymm e) (K.dsymm f) (Ne.symm ne) r l⟩
  · rintro a (e|e)
    · exact e.2 rfl
    exact e.1.1 rfl
  · intro a b c l r n m
    have x : K.side a ≠ K.side b := fun t => n (K.extJ l t)
    have y : K.side a ≠ K.side c := fun t => m (K.extJ r t)
    apply K.extJ (l.symm.trans r)
    revert x y
    cases K.side a <;> cases K.side b <;> cases K.side c <;> decide
  · intro a
    obtain ⟨x,n,f⟩ := a.property
    change K.Near (K.base a) x at n
    rcases n with e|⟨c,e⟩
    · obtain ⟨v,g⟩ := neighbor (K.base a)
      obtain ⟨b,d,k,l,r⟩ := K.liftC g
      have eq := (K.placed e).trans (K.placed (l.trans e)).symm
      exact ⟨d,eq.symm ▸ k,fun t => g.1 (t.trans r)⟩
    · exact ⟨K.place x,.inr ⟨e,.inl f⟩,e.1⟩

#print axioms expansion
end Triad.Graph.Band
