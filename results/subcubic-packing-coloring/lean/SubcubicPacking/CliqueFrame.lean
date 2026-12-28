-- Six vertices pairwise at distance at most two satisfy the shape hypotheses.
import Mathlib
import SubcubicPacking.Deficits
import SubcubicPacking.Inactive
import SubcubicPacking.Shape

namespace SubcubicPacking
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type} {G : Exchange.Graph V} {i : V → Int}

theorem nbrs3 (geo : G.Geometry) {x a b c : V} (xa : G.A x a = 1) (xb : G.A x b = 1) (xc : G.A x c = 1)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : G.Triple x a b c := by
  obtain ⟨d,t⟩ := two geo xa xb ab
  rcases t.casesOf xc with e|e|e
  · exact (ac e.symm).elim
  · exact (bc e.symm).elim
  · subst c; exact t

theorem noFourth (geo : G.Geometry) {x a b c d : V} (xa : G.A x a = 1) (xb : G.A x b = 1) (xc : G.A x c = 1)
    (xd : G.A x d = 1) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : False := by
  rcases (nbrs3 geo xa xb xc ab ac bc).casesOf xd with e|e|e
  · exact ad e.symm
  · exact bd e.symm
  · exact cd e.symm

/-- `K` is a set of exactly six vertices pairwise at distance at most two. -/
structure Six (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) : Prop where
  core : Core G i K
  lower : ∀ a b c d e : V, ∃ x, K x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e
  upper : ∀ {a b c d e f}, K a → K b → K c → K d → K e → K f → Shape.six a b c d e f →
    ∀ {x}, K x → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f
  clique : ∀ x y, K x → K y → x ≠ y → near G x y

namespace Six
variable {K : V → Prop} (h : Six G i K)
include h

theorem noJ {x : V} (j : J G K x) : False := by
  have geo := h.core.geo
  have val := h.core.val
  obtain ⟨w,y,iw,wx,wy,xy⟩ := oriented h.core j
  obtain ⟨v,tw⟩ := two geo wx wy (adjNe xy)
  obtain ⟨jx,jy,kv,ev,z,tx,kz,pz⟩ := triOwner h.core j.1 iw tw xy
  obtain ⟨_,_,_,_,z',ty,kz',pz'⟩ := triOwner h.core jy.1 iw (Deficits.flip (rotate tw)) (rev xy)
  have ix := h.core.sub x jx.1
  have iy := h.core.sub y jy.1
  have iv := h.core.sub v kv
  have iz := h.core.sub z kz
  have iz' := h.core.sub z' kz'
  have zz : z ≠ z' := by
    rintro rfl
    exact noTriF h.core jx.1 xy tx.xc ty.xc iy iz
  have zv : z ≠ v := by rintro rfl; omega
  have zv' : z' ≠ v := by rintro rfl; omega
  obtain ⟨t,kt,t1,t2,t3,t4,t5⟩ := h.lower x y v z z'
  have it := h.core.sub t kt
  have hit : ∀ {p q p' : V}, K p → i p = 0 → G.Triple p w q p' → t ≠ p → t ≠ q → t ≠ p' →
      (G.A q t = 1 → False) → (G.A w t = 1 → False) → G.A p' t = 1 := by
    intro p q p' kp _ tp n1 n2 n3 nq nw
    rcases (h.clique p t kp kt n1.symm).2 with e|⟨s,e,e'⟩
    · rcases tp.casesOf e with e|e|e
      · subst t; omega
      · exact (n2 e).elim
      · exact (n3 e).elim
    · rcases tp.casesOf e with e|e|e <;> subst s
      · exact (nw (rev e')).elim
      · exact (nq (rev e')).elim
      · exact rev e'
  have wt : G.A w t = 1 → False := fun e => by rcases tw.casesOf e with e|e|e <;> contradiction
  have yt : G.A y t = 1 → False := fun e => by
    rcases ty.casesOf e with e|e|e
    · subst t; omega
    · contradiction
    · contradiction
  have xt : G.A x t = 1 → False := fun e => by
    rcases tx.casesOf e with e|e|e
    · subst t; omega
    · contradiction
    · contradiction
  have zt := hit jx.1 ix tx t1 t2 t4 yt wt
  have zt' := hit jy.1 iy ty t2 t1 t5 xt wt
  -- the white neighbors of z, z', t
  have white : ∀ {p a b : V}, i p = 0 → G.A p a = 1 → G.A p b = 1 → a ≠ b → i a = 0 → i b = 0 →
      ∃ u, G.Triple p a b u ∧ i u = 1 := by
    intro p a b ip pa pb ab ia ib
    obtain ⟨u,tu⟩ := two geo pa pb ab
    refine ⟨u,tu,?_⟩
    have := val p
    rw [tu.eval] at this
    have := flags val u
    omega
  obtain ⟨u,tz,iu⟩ := white iz (rev tx.xc) zt t1.symm ix it
  obtain ⟨u',tz',iu'⟩ := white iz' (rev ty.xc) zt' t2.symm iy it
  obtain ⟨p,tt,ip⟩ := white it (rev zt) (rev zt') zz iz iz'
  have xv : G.A x v = 1 → False := fun e => by
    rcases tx.casesOf e with e|e|e
    · subst v; omega
    · exact tw.bc e.symm
    · exact zv e.symm
  have yv : G.A y v = 1 → False := fun e => by
    rcases ty.casesOf e with e|e|e
    · subst v; omega
    · exact tw.ac e.symm
    · exact zv' e.symm
  have tv : G.A t v = 1 → False := fun e => by
    rcases tt.casesOf e with e|e|e
    · exact zv e.symm
    · exact zv' e.symm
    · subst v; omega
  have reach : ∀ {q a b u : V}, K q → q ≠ v → G.Triple q a b u → i u = 1 → (G.A a v = 1 → False) →
      (G.A b v = 1 → False) → v ≠ a → v ≠ b → G.A u v = 1 := by
    intro q a b u kq qv tq iu na nb va vb
    rcases (h.clique q v kq kv qv).2 with e|⟨s,e,e'⟩
    · rcases tq.casesOf e with e|e|e
      · exact (va e).elim
      · exact (vb e).elim
      · subst v; omega
    · rcases tq.casesOf e with e|e|e <;> subst s
      · exact (na (rev e')).elim
      · exact (nb (rev e')).elim
      · exact rev e'
  have zvn : G.A z v = 1 → False := fun e => by
    rcases tz.casesOf e with e|e|e
    · exact tw.ac e.symm
    · exact t3 e.symm
    · subst v; omega
  have zvn' : G.A z' v = 1 → False := fun e => by
    rcases tz'.casesOf e with e|e|e
    · exact tw.bc e.symm
    · exact t3 e.symm
    · subst v; omega
  have uv := reach kz zv tz iu xv tv tw.ac.symm t3.symm
  have uv' := reach kz' zv' tz' iu' yv tv tw.bc.symm t3.symm
  have pv := reach kt t3 tt ip zvn zvn' zv.symm zv'.symm
  have uw : u ≠ w := by
    rintro rfl
    rcases tw.casesOf (rev tz.xc) with e|e|e
    · subst z; exact adjNe tx.xc rfl
    · exact tx.bc e.symm
    · exact zv e
  have uw' : u' ≠ w := by
    rintro rfl
    rcases tw.casesOf (rev tz'.xc) with e|e|e
    · exact ty.bc e.symm
    · subst z'; exact adjNe ty.xc rfl
    · exact zv' e
  have pw : p ≠ w := by
    rintro rfl
    exact wt (rev tt.xc)
  have same : ∀ {a b : V}, G.A a v = 1 → G.A b v = 1 → i a = 1 → i b = 1 → a ≠ w → b ≠ w → a = b := by
    intro a b av bv ia ib aw bw
    by_contra n
    have tq := nbrs3 geo (rev tw.xc) (rev av) (rev bv) aw.symm bw.symm n
    have := palette val v
    have e := fdeg G i v
    rw [tq.eval i] at e
    omega
  have e1 := same uv uv' iu iu' uw uw'
  have e2 := same uv pv iu ip uw pw
  subst u' p
  exact noFourth geo uv (rev tz.xc) (rev tz'.xc) (rev tt.xc) zv.symm zv'.symm zz t3.symm t4.symm t5.symm

theorem clear {x : V} (k : K x) : G.Clear x := by
  by_contra n; exact h.noJ ⟨k,n⟩

theorem clearWhite {w x : V} (iw : i w = 1) (wx : G.A w x = 1) (k : K x) : G.Clear w := by
  by_contra n
  obtain ⟨_,_,_,_,_,j,_⟩ := exceptional h.core ⟨iw,n,x,wx,k⟩
  exact h.noJ j

noncomputable def kindOf (G : Exchange.Graph V) (i : V → Int) (x : V) : Shape.Kind :=
  if G.paint i x = 2 then .P else if G.paint i x = 1 then .E else .Z

omit h in
theorem kP {x : V} : kindOf G i x = .P ↔ G.paint i x = 2 := by
  unfold kindOf; split_ifs <;> simp <;> omega
omit h in
theorem kE {x : V} : kindOf G i x = .E ↔ G.paint i x = 1 := by
  unfold kindOf; split_ifs <;> simp <;> omega
omit h in
theorem kZ {x : V} (val : G.Valid i) (ix : i x = 0) : kindOf G i x = .Z ↔ G.paint i x = 0 := by
  have := palette val x
  unfold kindOf; split_ifs <;> simp <;> omega

def Fr (G : Exchange.Graph V) (i : V → Int) (a b : V) : Prop := G.A a b = 1 ∧ i a = 0 ∧ i b = 0
def Wh (G : Exchange.Graph V) (i : V → Int) (a b c : V) : Prop := ∃ w, i w = 1 ∧ G.Triple w a b c

/-- The number of nonwhite neighbors, for a nonwhite vertex. -/
theorem count {x : V} (ix : i x = 0) : G.N (F i) x = G.paint i x := by
  have := palette h.core.val x
  omega

theorem wh_inj {x a b c d : V} {w : V} (iw : i w = 1) (t : G.Triple w x a b) (u : G.Triple w x c d) :
    Shape.Same c d a b := by
  have h1 := t.casesOf u.xb
  have h2 := t.casesOf u.xc
  have := u.ab; have := u.ac; have := u.bc
  unfold Shape.Same
  grind

theorem frameP {x : V} (k : K x) (px : G.paint i x = 2) :
    ∃ a b w, G.Triple x a b w ∧ i a = 0 ∧ i b = 0 ∧ i w = 1 ∧ G.paint i b = 2 := by
  have pc := pCore h.core k px
  obtain ⟨a,b,c,t⟩ := h.core.geo.three x
  have ix := h.core.sub x k
  have v := h.core.val x
  rw [t.eval] at v
  have e := fdeg G i x
  have cnt := h.count ix
  rw [t.eval i] at e
  have fa := flags h.core.val a; have fb := flags h.core.val b; have fc := flags h.core.val c
  have np := pc.2.1
  unfold nP at np
  rw [t.eval] at np
  have nw : ∀ y, i y = 1 → G.paint i y ≠ 2 := fun y iy => by have := palette h.core.val y; omega
  have na := nw a; have nb := nw b; have nc := nw c
  have some' : G.paint i a = 2 ∨ G.paint i b = 2 ∨ G.paint i c = 2 := by
    by_contra q
    push Not at q
    simp [P,bit,q] at np
  have t' := rotate t; have t'' := rotate t'
  have f := Deficits.flip t; have f' := Deficits.flip t'; have f'' := Deficits.flip t''
  rcases fa with ia|ia <;> rcases fb with ib|ib <;> rcases fc with ic|ic <;> try omega
  · rcases some' with q|q|q
    · exact ⟨b,a,c,f',by assumption,by assumption,by assumption,q⟩
    · exact ⟨a,b,c,t,by assumption,by assumption,by assumption,q⟩
    · exact (nc ic q).elim
  · rcases some' with q|q|q
    · exact ⟨c,a,b,t'',by assumption,by assumption,by assumption,q⟩
    · exact (nb ib q).elim
    · exact ⟨a,c,b,f,by assumption,by assumption,by assumption,q⟩
  · rcases some' with q|q|q
    · exact (na ia q).elim
    · exact ⟨c,b,a,f'',by assumption,by assumption,by assumption,q⟩
    · exact ⟨b,c,a,t',by assumption,by assumption,by assumption,q⟩

theorem frameE {x : V} (k : K x) (px : G.paint i x = 1) :
    ∃ a w u, G.Triple x a w u ∧ i a = 0 ∧ i w = 1 ∧ i u = 1 := by
  obtain ⟨a,b,c,t⟩ := h.core.geo.three x
  have ix := h.core.sub x k
  have e := fdeg G i x
  have cnt := h.count ix
  rw [t.eval i] at e
  have fa := flags h.core.val a; have fb := flags h.core.val b; have fc := flags h.core.val c
  rcases fa with ia|ia <;> rcases fb with ib|ib <;> rcases fc with ic|ic <;> try omega
  · exact ⟨a,b,c,t,ia,ib,ic⟩
  · exact ⟨b,c,a,rotate t,ib,ic,ia⟩
  · exact ⟨c,a,b,rotate (rotate t),ic,ia,ib⟩

theorem frameZ {x : V} (k : K x) (px : G.paint i x = 0) :
    ∃ a w u, G.Triple x a w u ∧ i a = 1 ∧ i w = 1 ∧ i u = 1 := by
  obtain ⟨a,b,c,t⟩ := h.core.geo.three x
  have ix := h.core.sub x k
  have e := fdeg G i x
  have cnt := h.count ix
  rw [t.eval i] at e
  have fa := flags h.core.val a; have fb := flags h.core.val b; have fc := flags h.core.val c
  exact ⟨a,b,c,t,by omega,by omega,by omega⟩

theorem ownerP {x w a b : V} (k : K x) (px : G.paint i x = 2) (iw : i w = 1) (t : G.Triple w x a b) :
    G.paint i a ≠ 2 ∧ G.paint i b ≠ 2 ∧ (G.paint i a = 1 ∨ G.paint i b = 1) ∧
      (G.nP i x = 2 → G.paint i a = 1 ∧ G.paint i b = 1) := by
  obtain ⟨_,rw1,_,lo,hi,_⟩ := normal h.core k px (h.clear k) iw t.xa
  have pc := (pCore h.core k px).2.1
  unfold Exchange.Graph.r at rw1
  unfold Exchange.Graph.b at lo hi
  rw [t.eval] at rw1 lo hi
  simp only [P,E,bit,px] at rw1 lo hi
  refine ⟨?_,?_,?_,?_⟩
  · intro q; simp [q] at rw1; split_ifs at rw1 <;> omega
  · intro q; simp [q] at rw1; split_ifs at rw1 <;> omega
  · by_contra q
    push Not at q
    simp [q] at lo; omega
  · intro n
    constructor <;> by_contra q <;> simp [q] at lo <;> split_ifs at lo <;> omega

theorem zeros {x w a b : V} (k : K x) (iw : i w = 1) (t : G.Triple w x a b) (za : G.paint i a = 0)
    (zb : G.paint i b = 0) : Inactive.Zeros G i x w :=
  ⟨iw,h.clearWhite iw t.xa k,a,b,t,za,zb⟩

theorem zE {x a b c d : V} (k : K x) (ex : G.paint i x = 1) {w u : V} (iw : i w = 1) (iu : i u = 1)
    (t : G.Triple w x a b) (t' : G.Triple u x c d) (n : a ≠ c) (n' : a ≠ d) (za : G.paint i a = 0)
    (zb : G.paint i b = 0) (zc : G.paint i c = 0) (zd : G.paint i d = 0) : False := by
  have wu : w ≠ u := by
    rintro rfl
    have := wh_inj h iw t' t
    unfold Shape.Same at this; grind
  exact (Inactive.B_exclusions h.core.geo h.core.val h.core.opt ex (h.zeros k iw t za zb) iu wu
    (h.clearWhite iu t'.xa k) t').1 ⟨zc,zd⟩

theorem zZ {x a b c d : V} (k : K x) (ex : G.paint i x = 0) {w u : V} (iw : i w = 1) (iu : i u = 1)
    (t : G.Triple w x a b) (t' : G.Triple u x c d) (n : a ≠ c) (n' : a ≠ d) (za : G.paint i a = 0)
    (zb : G.paint i b = 0) (zc : G.paint i c = 0) (zd : G.paint i d = 0) : False := by
  have wu : w ≠ u := by
    rintro rfl
    have := wh_inj h iw t' t
    unfold Shape.Same at this; grind
  have own : ∀ q, G.A x q = 1 → i q = 1 := by
    intro q e
    obtain ⟨a,b,c,t,ia,ib,ic⟩ := h.frameZ k ex
    rcases t.casesOf e with rfl|rfl|rfl <;> assumption
  refine wu (Inactive.C_unique K h.core.geo h.core.val h.core.opt ex (h.zeros k iw t za zb)
    (h.zeros k iu t' zc zd) (fun q e => h.clearWhite (own q e) (rev e) k) ?_ ?_)
  · intro q a b e t
    by_contra m
    push Not at m
    have iq := own q e
    have u := viaWhite h.core k iq (rev e)
    rw [t.eval] at u
    have ia := (whiteLeaf h.core.geo h.core.val iq t.xb).1
    have ib := (whiteLeaf h.core.geo h.core.val iq t.xc).1
    have := ob i K x
    simp [outside,bit,ia,ib,m.1,m.2,k] at u
  · intro q a e e' ka pa
    exact (normal h.core ka pa (h.clear ka) (own q e) e').2.1

/-- The six vertices satisfy every hypothesis of the shape classification. -/
noncomputable def frame : Shape.Frame V where
  K := K
  kind := kindOf G i
  F := Fr G i
  W := Wh G i
  lower := h.lower
  upper := h.upper
  clique {x y} kx ky n := by
    have ix := h.core.sub x kx
    have iy := h.core.sub y ky
    rcases (h.clique x y kx ky n).2 with e|⟨a,e,e'⟩
    · exact .inl ⟨e,ix,iy⟩
    · rcases flags h.core.val a with ia|ia
      · exact .inr (.inl ⟨a,⟨e,ix,ia⟩,rev e',ia,iy⟩)
      · obtain ⟨b,t⟩ := two h.core.geo (rev e) (rev e') n
        exact .inr (.inr ⟨b,a,ia,t⟩)
  sym q := ⟨rev q.1,q.2.2,q.2.1⟩
  irr q := adjNe q.1 rfl
  flip := fun ⟨w,iw,t⟩ => ⟨w,iw,Deficits.flip (rotate t)⟩
  rev := fun ⟨w,iw,t⟩ => ⟨w,iw,Deficits.flip t⟩
  sep := fun ⟨_,_,t⟩ => t.ab
  z0 {x y} kx q := by
    have p := (kZ h.core.val q.2.1).mp kx
    have c := h.count q.2.1
    have l := nLower h.core.geo (f := F i) (fnn h.core.val) q.1
    simp only [F,q.2.2] at l
    have : G.N (F i) x = G.N (fun x => 1 - i x) x := rfl
    omega
  e1 {x y z} kx q q' := by
    by_contra n
    obtain ⟨w,t⟩ := two h.core.geo q.1 q'.1 n
    have p := kE.mp kx
    have c := h.count q.2.1
    rw [t.eval] at c
    have := flags h.core.val w
    simp only [F,q.2.2,q'.2.2] at c
    omega
  pOther {x y} kx q := by
    obtain ⟨b,c,t⟩ := first h.core.geo q.1
    have p := kP.mp kx
    have e := h.count q.2.1
    rw [t.eval] at e
    have := flags h.core.val b
    have := flags h.core.val c
    simp only [F,q.2.2] at e
    by_cases ib : i b = 0
    · exact ⟨b,⟨t.xb,q.2.1,ib⟩,t.ab.symm⟩
    · exact ⟨c,⟨t.xc,q.2.1,by omega⟩,t.ac.symm⟩
  p2 {x y z} kx q q' n l ql := by
    obtain ⟨w,t⟩ := two h.core.geo q.1 q'.1 n
    have p := kP.mp kx
    have e := h.count q.2.1
    rw [t.eval] at e
    simp only [F,q.2.2,q'.2.2] at e
    rcases t.casesOf ql.1 with a|a|a
    · exact .inl a
    · exact .inr a
    · subst l; have := ql.2.2; omega
  pN {x} k kx := by
    obtain ⟨a,b,w,t,ia,ib,_,pb⟩ := h.frameP k (kP.mp kx)
    have ix := h.core.sub x k
    exact ⟨a,b,⟨t.xa,ix,ia⟩,⟨t.xb,ix,ib⟩,t.ab,kP.mpr pb⟩
  owner {x} k kx := by
    have px := kP.mp kx
    obtain ⟨a,b,w,t,ia,ib,iw,pb⟩ := h.frameP k px
    have ix := h.core.sub x k
    obtain ⟨r,s,u⟩ := first h.core.geo (rev t.xc)
    have o := h.ownerP k px iw u
    refine ⟨r,s,⟨w,iw,u⟩,fun q => o.1 (kP.mp q),fun q => o.2.1 (kP.mp q),?_,?_⟩
    · rintro y z ⟨w',iw',u'⟩
      obtain rfl := ownUnique h.core.geo h.core.val px iw iw' u.xa u'.xa
      rcases u.casesOf u'.xb with e|e|e
      · exact (u'.ab e.symm).elim
      · exact .inl e
      · exact .inr e
    · intro all
      have pa := kP.mp (all ⟨t.xa,ix,ia⟩)
      have n : G.nP i x = 2 := by
        unfold nP
        rw [t.eval]
        have := palette h.core.val w
        have : G.paint i w ≠ 2 := by omega
        simp [P,bit,pa,pb,this]
      have := o.2.2.2 n
      exact ⟨kE.mpr this.1,kE.mpr this.2⟩
  tBound {x a b} k kx q := by
    obtain ⟨w,iw,t⟩ := q
    exact (h.ownerP k (kP.mp kx) iw t).2.2.1.imp kE.mpr kE.mpr
  ePairs {x} k kx := by
    obtain ⟨y,w,u,t,iy,iw,iu⟩ := h.frameE k (kE.mp kx)
    obtain ⟨a,b,p⟩ := first h.core.geo (rev t.xb)
    obtain ⟨c,d,q⟩ := first h.core.geo (rev t.xc)
    refine ⟨a,b,c,d,⟨w,iw,p⟩,⟨u,iu,q⟩,?_⟩
    rintro j l ⟨v,iv,r⟩
    rcases t.casesOf (rev r.xa) with e|e|e
    · subst v; omega
    · subst v; have := h.wh_inj iv p r; unfold Shape.Same at this; tauto
    · subst v; have := h.wh_inj iv q r; unfold Shape.Same at this; tauto
  zW {x} k kx := by
    have ix := h.core.sub x k
    obtain ⟨y,w,u,t,iy,iw,iu⟩ := h.frameZ k ((kZ h.core.val ix).mp kx)
    obtain ⟨a,b,p⟩ := first h.core.geo (rev t.xa)
    obtain ⟨c,d,q⟩ := first h.core.geo (rev t.xb)
    obtain ⟨e,f,s⟩ := first h.core.geo (rev t.xc)
    refine ⟨a,b,c,d,e,f,⟨y,iy,p⟩,⟨w,iw,q⟩,⟨u,iu,s⟩,?_⟩
    rintro j l ⟨v,iv,r⟩
    rcases t.casesOf (rev r.xa) with g|g|g <;> subst v
    · exact .inl (h.wh_inj iv p r)
    · exact .inr (.inl (h.wh_inj iv q r))
    · exact .inr (.inr (h.wh_inj iv s r))
  zzz {x a b c d} k kx ka kb kc kd := by
    rintro ⟨w,iw,t⟩ ⟨u,iu,t'⟩ n n' za zb zc zd
    have z := fun y (ky : K y) => (kZ (G := G) h.core.val (h.core.sub y ky)).mp
    exact h.zZ k (z x k kx) iw iu t t' n n' (z a ka za) (z b kb zb) (z c kc zc) (z d kd zd)
  ezz {x a b c d} k kx ka kb kc kd := by
    rintro ⟨w,iw,t⟩ ⟨u,iu,t'⟩ n n' za zb zc zd
    have z := fun y (ky : K y) => (kZ (G := G) h.core.val (h.core.sub y ky)).mp
    exact h.zE k (kE.mp kx) iw iu t t' n n' (z a ka za) (z b kb zb) (z c kc zc) (z d kd zd)

end Six
end SubcubicPacking
