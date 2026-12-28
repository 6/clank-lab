-- Color lists on a 4-cycle and its outer neighbors.
import SubcubicPacking.Exterior

namespace Square.Graph
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type} {G : Graph V} {x z y w : V} {c : V → B}

-- Opposite positions are grouped together, in order 0,2,1,3.
noncomputable def L (G : Graph V) (c : V → B) (x y w : V) := avail (c x) (c y) (c w) (G.N c x)
def Fits (G : Graph V) (c : V → B) (x y w : V) (p : B) :=
  (p = 0 ∧ c x ≠ 0) ∨ (Pick p ∧ Sub p (G.L c x y w))
def Win (G : Graph V) (x z y w : V) :=
  ∃ (c : V → B) (p q r s : B), G.Good c ∧
    G.Fits c x y w p ∧ G.Fits c z y w q ∧ G.Fits c y x z r ∧ G.Fits c w x z s ∧
    Apart p q ∧ Apart r s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s

theorem rotate (h : G.Win x z y w) : G.Win y w x z := by
  obtain ⟨c,p,q,r,s,g,a,b,d,e,i,j,k,l,m,n⟩ := h
  exact ⟨c,r,s,p,q,g,d,e,a,b,j,i,k.symm,m.symm,l.symm,n.symm⟩
theorem fitsFlip {p : B} (h : G.Fits c x y w p) : G.Fits c x w y p := by
  have eq : G.L c x y w = G.L c x w y := by unfold L; bits
  unfold Fits at *; rwa [← eq]
theorem swap (h : G.Win x z y w) : G.Win z x y w := by
  obtain ⟨c,p,q,r,s,g,a,b,d,e,i,j,k,l,m,n⟩ := h
  exact ⟨c,q,p,r,s,g,b,a,fitsFlip d,fitsFlip e,by bits,j,m,n,k,l⟩

theorem pair (g : G.Good c) (a : c y ≠ 0) (b : c w ≠ 0)
    (h : Use (G.L c x y w) (G.L c z y w)) : G.Win x z y w := by
  obtain ⟨p,q,i,j,k,l,m⟩ := picks h
  exact ⟨c,p,q,0,0,g,.inr ⟨i,k⟩,.inr ⟨j,l⟩,.inl ⟨rfl,a⟩,.inl ⟨rfl,b⟩,
    by bits,by bits,i.2,i.2,j.2,j.2⟩

theorem triple (g : G.Good c) (a : c w ≠ 0)
    (h : Trio (G.L c x y w) (G.L c z y w) (G.L c y x z)) : G.Win x z y w := by
  obtain ⟨p,q,r,i,j,k,l,m,n,e,f,d⟩ := picks3 h
  exact ⟨c,p,q,r,0,g,.inr ⟨i,l⟩,.inr ⟨j,m⟩,.inr ⟨k,n⟩,.inl ⟨rfl,a⟩,
    by bits,by bits,d.symm,i.2,f,j.2⟩

theorem quad (g : G.Good c) (h : ∀ a, a = G.L c x y w ∨ a = G.L c z y w ∨
    a = G.L c y x z ∨ a = G.L c w x z → At1 (~~~a)) : G.Win x z y w := by
  obtain ⟨p,i,j⟩ := choose (x := G.L c x y w) (by have := h _ (.inl rfl); clear h; bits)
  have a := h _ (.inr (.inl rfl))
  have b := h _ (.inr (.inr (.inl rfl)))
  have d := h _ (.inr (.inr (.inr rfl)))
  clear h
  obtain ⟨q,r,s,k,l,m,n,o,t,u,v,f⟩ := picks3
    (x := G.L c z y w &&& (~~~p)) (y := G.L c y x z &&& (~~~p))
    (z := G.L c w x z &&& (~~~p)) (by bits)
  exact ⟨c,p,q,r,s,g,.inr ⟨i,j⟩,.inr ⟨k,by bits⟩,.inr ⟨l,by bits⟩,.inr ⟨m,by bits⟩,
    by bits,by bits,by bits,by bits,u,f.symm⟩

structure Pair (G : Graph V) (c : V → B) (x z : V) : Prop where
  nz : c x ≠ 0 ∨ c z ≠ 0
  few : c x ≠ 0 → c z ≠ 0 → At1 (G.N c x) ∧ At1 (G.N c z)
  added : ¬ G.E x z → Apart (c x) (G.N c z) ∧ Apart (c z) (G.N c x) ∧
    (c x ≠ c z ∨ (G.N c x = 0 ∧ G.N c z = 0))
theorem Pair.flip (h : G.Pair c x z) : G.Pair c z x := by
  refine ⟨h.nz.symm,fun i j => (h.few j i).symm,?_⟩
  intro e
  obtain ⟨a,b,d⟩ := h.added fun i => e (G.sym i)
  exact ⟨b,a,d.imp Ne.symm And.symm⟩

structure Frame (G : Graph V) (x z y w : V) : Prop where
  sx : G.Spot x
  sz : G.Spot z
  sy : G.Spot y
  sw : G.Spot w
  xz : x ≠ z
  yw : y ≠ w
  xy : x ≠ y
  xw : x ≠ w
  zy : z ≠ y
  zw : z ≠ w
theorem Frame.rotate (s : G.Frame x z y w) : G.Frame y w x z :=
  ⟨s.sy,s.sw,s.sx,s.sz,s.yw,s.xz,s.xy.symm,s.zy.symm,s.xw.symm,s.zw.symm⟩
theorem Frame.swap (s : G.Frame x z y w) : G.Frame z x y w :=
  ⟨s.sz,s.sx,s.sy,s.sw,s.xz.symm,s.yw,s.zy,s.zw,s.xy,s.xw⟩

theorem full (g : G.Good c) (s : G.Spot x) (h : ¬At1 (G.N c x)) :
    G.CanZero c x := fun _ e q => h (oneOfZero s g e q)

theorem avoids {u : V} (p : c u ≠ 0) (q : Apart (c u) (G.N c x)) : ¬G.E x u := by
  intro e
  have := mem (c := c) e
  bits

-- Failed positive pair after possibly erasing some exterior colors.
theorem locked (g : G.Good c) (h : G.Pair c x z) (a : c x ≠ 0) (b : c z ≠ 0)
    {i j k l : B} (u : Pick i) (v : Pick j) (m : Sub k (G.N c x)) (n : Sub l (G.N c z))
    (f : ¬Use (avail (c x) i j k) (avail (c z) i j l)) :
    G.Link c x z ∧ i ≠ j ∧ c x ≠ i ∧ c x ≠ j ∧ c z ≠ i ∧ c z ≠ j := by
  obtain ⟨d,e⟩ := h.few a b
  have r := g.atom x
  have t := g.atom z
  have edge : G.E x z := by
    apply Classical.byContradiction
    intro q
    obtain ⟨o,p,s⟩ := h.added q
    bits
  exact ⟨linkOf g edge a b d e,by bits⟩
