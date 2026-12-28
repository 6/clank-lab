-- Two adjacent vertices of type `P` whose owners share a target.
import SubcubicPacking.Exchange

namespace Exchange.Graph
open Classical
set_option autoImplicit false
noncomputable section

variable {V : Type} {G : Graph V} {i : V → Int}
variable {w v u B x z d k g y : V}

private theorem adjacentDrop (e : G.Single i w v) (vb : G.A v B = 1)
    (pb : G.paint i B = 2) : G.paint (G.move i w) B = 1 := by
  rw [updated e (Ne.symm (adjNe vb)) (by omega), pb, vb,
    e.clearV w B (rev e.touch) vb]
  decide

private theorem distinctOwners (cw : G.Clear w) (wv : G.A w v = 1)
    (ub : G.A u B = 1) (vb : G.A v B = 1) : w ≠ u := by
  intro e
  subst u
  have := cw v B wv ub
  omega

/-- Exchange B at U. The tight vertex v drops to E and the shared x
becomes the only P at w. -/
theorem adjacentTightExchange (e : G.Ex i u B) (iw : i w = 1)
    (cw : G.Clear w) (t : G.Triple w x v z) (ux : G.A u x = 1)
    (vb : G.A v B = 1) (pv : G.paint i v = 2)
    (ex : G.paint i x = 1) (zz : G.paint i z = 0) :
    G.nP i x = 0 := by
  have uw := distinctOwners e.clearW e.touch t.xb (rev vb)
  obtain ⟨px,delta⟩ := afterTarget e.toSingle ux ex
  have ev := adjacentDrop e.toSingle (rev vb) pv
  have small := side e uw ux t.xa t.xc t.ac (.inl zz)
  have nz : G.paint (G.move i u) z ≠ 2 := by omega
  have ne : G.paint (G.move i u) z ≠ 1 := by omega
  have r1 : G.r (G.move i u) w = 1 := by simp [r, t.eval, P, bit, px, ev, nz]
  have bd := postBound e uw iw cw (by omega) (by omega)
  rw [dTriple t] at bd
  simp [Graph.b, t.eval, P, E, bit, px, ev, nz, ne] at bd
  have := nonneg e.geo i x
  omega

/-- For two adjacent T, the unique P neighbor B of v contributes
nothing on the right of the P–P comparison at the tight owner. -/
theorem adjacentTightTwoT (e : G.Ex i w v) (t : G.Triple w x v z)
    (vb : G.A v B = 1) (pb : G.paint i B = 2)
    (tv : G.nP i v = 1) (tb : G.nP i B = 1)
    (ex : G.paint i x = 1) (zz : G.paint i z = 0) :
    G.nP i x = 0 := by
  have pv := (singleAt e.toSingle).1
  have xn : G.xNeighbors i w = 0 := by
    have eq : (fun y => G.former i w y * (G.N (P (G.paint i)) y - 1)) =
        fun _ => 0 := by
      funext y
      by_cases ny : G.former i w y = 0
      · simp [ny]
      have ay := (formerNZ e.toSingle ny).1
      have py : P (G.paint i) y = 1 := by
        rw [formerEq e.toSingle, ay, Int.one_mul] at ny
        have := pFlag (G.paint i) y
        omega
      have yb := uniqueOne e.geo (pFlag (G.paint i)) tv ay vb py
        (by simp [P, bit, pb])
      subst y
      change G.former i w B * (G.nP i B - 1) = 0
      simp [tb]
    unfold xNeighbors
    rw [eq]
    simpa using times G.vs (fun _ => (0:Int)) 0
  have pm : G.pMates i w = G.nP i x := by
    have h : G.pMates i w =
        G.N (fun y => E (G.paint i) y * G.nP i y) w := by
      simp only [pMates, dot, target, N, nP, Int.mul_assoc]
    rw [h,t.eval]
    simp [E,bit,ex,pv,zz]
  have := ppBound e.toSingle e.opt e.tight
  have := nonneg e.geo i x
  omega

/-- The other normal vertex is T or exchangeable (in particular a
normal X, using fromNormal). Every nonwhite mate is E, hence good. -/
theorem adjacentTightGood (e : G.Ex i w v) (t : G.Triple w x v z)
    (vb : G.A v B = 1) (pb : G.paint i B = 2) (tv : G.nP i v = 1)
    (ex : G.paint i x = 1) (zz : G.paint i z = 0)
    (other : G.nP i B = 1 ∨ ∃ u, G.Ex i u B ∧ G.A u x = 1) :
    G.nP i x = 0 ∧ ∀ m, G.A x m = 1 → 0 ≤ G.paint i m → G.paint i m = 1 := by
  have np : G.nP i x = 0 := by
    rcases other with tb | ⟨u,f,ux⟩
    · exact adjacentTightTwoT e t vb pb tv tb ex zz
    · exact adjacentTightExchange f e.white e.clearW t ux vb
        (singleAt e.toSingle).1 ex zz
  exact ⟨np,fun _ a b => mateE e.geo e.valid ex np a b⟩

/-- A tied singleton move preserves the first two objectives even
when the third objective need no longer be maximal. -/
theorem keepLeading (s : G.Single i w v) (lead : G.Leading i)
    (tie : G.D i w = G.b i w) :
    G.Valid (G.move i w) ∧ G.Leading (G.move i w) ∧
    endpoints G (G.paint (G.move i w)) = endpoints G (G.paint i) ∧
    S G.vs (G.move i w) = S G.vs i := by
  have gain := endpointGain s.toStar
  have size := sizeMove s.toStar
  have := s.one
  have := s.total
  unfold bit at gain
  refine ⟨validMove s.toStar, ?_, by omega⟩
  intro j val
  have := lead j val
  omega

private theorem staysWhite (s : G.Single i w v) (wu : w ≠ u) (iu : i u = 1) :
    G.move i w u = 1 := by
  have uv : u ≠ v := by
    intro eq
    subst u
    have := (s.leaf v s.touch).1
    omega
  simp [move, s.singleton, δ, bit, Ne.symm wu, uv, iu]

private theorem noSecond (geo : G.Geometry) (wu : w ≠ u) (wx : G.A w x = 1)
    (ux : G.A u x = 1) (uz : G.A u z = 1) (xz : x ≠ z) : G.A w z = 0 := by
  rcases G.binary w z with a|a
  · exact a
  exact False.elim (xz (geo.square w u x z wu wx a ux uz))

/-- Here x denotes the shared target h. In the intermediate state it is
the unique P at u and has two P neighbors. The second move takes x. -/
theorem adjacentSecond (e : G.Ex i w v) (iu : i u = 1)
    (cu : G.Clear u) (cx : G.Clear x) (t : G.Triple u x B g)
    (wx : G.A w x = 1) (vb : G.A v B = 1) (pb : G.paint i B = 2)
    (ex : G.paint i x = 1) (bad : G.nP i x = 1) (eg : G.paint i g = 1) :
    let j := G.move i w
    G.paint j x = 2 ∧ G.nP j x = 2 ∧ G.paint j B = 1 ∧ G.paint j g = 1 ∧
    G.Single j u x ∧ G.D j u = G.b j u := by
  have wu := distinctOwners e.clearW e.touch t.xb vb
  have uv : u ≠ v := by
    intro eq
    subst u
    have := (e.leaf v e.touch).1
    omega
  have wg := noSecond e.geo wu wx t.xa t.xc t.ac
  have vg := noSecond e.geo (Ne.symm uv) vb t.xb t.xc t.bc
  have gv : g ≠ v := by intro eq; subst g; have := (singleAt e.toSingle).1; omega
  obtain ⟨px,delta⟩ := afterTarget e.toSingle wx ex
  have xb : G.nP (G.move i w) x = 2 := by omega
  have eb := adjacentDrop e.toSingle vb pb
  have eg' : G.paint (G.move i w) g = 1 := by
    rw [updated e.toSingle gv (by omega),wg,vg,eg]
    decide
  have one : G.r (G.move i w) u = 1 := by simp [r,t.eval,P,bit,px,eb,eg']
  have star := makeStar e.geo (validMove e.toStar) (staysWhite e.toSingle wu iu)
    cu (by omega)
  refine ⟨px,xb,eb,eg',makeSingle e.geo star one t.xa px cu cx,?_⟩
  rw [dTriple t]
  simp [Graph.b,t.eval,P,E,bit,px,xb,eb,eg']

private theorem seesP (geo : G.Geometry) (xy : G.A x y = 1)
    (py : G.paint i y = 2) : 1 ≤ G.nP i x := by
  have h := (lower geo (pFlag (G.paint i)) xy).1
  simpa [nP, P, bit, py] using h

/-- Two of the P at k see a P each. Even allowing the third neighbor
to be P, optimality for the first two objectives forces it to be P. -/
private theorem forcedThird (geo : G.Geometry) (val : G.Valid i)
    (lead : G.Leading i) (ik : i k = 1) (ck : G.Clear k)
    (t : G.Triple k d g z) (pd : G.paint i d = 2) (pg : G.paint i g = 2)
    (nd : 1 ≤ G.nP i d) (ng : 1 ≤ G.nP i g) :
    G.paint i z = 2 ∧ G.nP i d = 1 ∧ G.nP i g = 1 ∧ G.nP i z = 0 := by
  have nz := nonneg geo i z
  by_cases pz : G.paint i z = 2
  · have r3 : G.r i k = 3 := by simp [r,t.eval,P,bit,pd,pg,pz]
    have bd := (ownerBound (makeStar geo val ik ck (by omega)) lead).2 r3
    rw [dTriple t] at bd
    simp [P,bit,pd,pg,pz] at bd
    omega
  · have r2 : G.r i k = 2 := by simp [r,t.eval,P,bit,pd,pg,pz]
    have bd := (ownerBound (makeStar geo val ik ck (by omega)) lead).1 (by omega)
    rw [dTriple t] at bd
    simp [Graph.b,t.eval,P,E,bit,pd,pg,pz] at bd
    omega

private theorem separateD (e : G.Ex i w v) (a : G.Triple k d g z)
    (vd : v ≠ d) (pd : G.paint i d = 2) : w ≠ k := by
  intro eq
  subst k
  exact vd (uniqueOne e.geo (pFlag (G.paint i)) e.one e.touch a.xa
    (by simp [P,bit,(singleAt e.toSingle).1]) (by simp [P,bit,pd]))

/-- The pointwise consequences of the two exchanges, retaining the
three-P case at k. The notation is w,v,u,B,x,g,d,k,z for W,V,U,B,h,g,D,
the owner of D, and its remaining neighbor. -/
theorem adjacentTwice (e : G.Ex i w v) (iu : i u = 1)
    (cu : G.Clear u) (cx : G.Clear x) (t : G.Triple u x B g)
    (wx : G.A w x = 1) (vb : G.A v B = 1) (pb : G.paint i B = 2)
    (ex : G.paint i x = 1) (bad : G.nP i x = 1) (eg : G.paint i g = 1)
    (ik : i k = 1) (ck : G.Clear k) (a : G.Triple k d g z)
    (bd : G.A B d = 1) (cb : G.Clear B) (pd : G.paint i d = 2) (vd : v ≠ d) :
    let f := G.move (G.move i w) u
    G.Valid f ∧ G.Leading f ∧
    endpoints G (G.paint f) = endpoints G (G.paint i) ∧ S G.vs f = S G.vs i ∧
    G.paint f B = 2 ∧ G.paint f g = 2 ∧ G.paint f u = 2 ∧ G.paint f d = 2 ∧
    G.paint f z = 2 ∧ G.nP f d = 1 ∧ G.nP f g = 1 ∧ G.nP f z = 0 := by
  obtain ⟨_,_,eb,eg',s,tie⟩ := adjacentSecond e iu cu cx t wx vb pb ex bad eg
  obtain ⟨_,lead1,en1,sz1⟩ := keepLeading e.toSingle (leading e.opt) e.tight
  obtain ⟨val,lead,en2,sz2⟩ := keepLeading s lead1 tie
  have pb' := (afterTarget s t.xb eb).1
  have pg' := (afterTarget s t.xc eg').1
  have pu := (singleAt s).2
  have du : d ≠ u := by intro eq; subst d; unfold paint at pd; simp [iu] at pd
  have dx : d ≠ x := by intro eq; subst d; omega
  have xd : G.A x d = 0 := by
    rw [G.sym]
    exact noSecond e.geo du (rev bd) t.xb t.xa t.ab.symm
  have pd1 := afterP e.toSingle (Ne.symm vd) pd (cb v d (rev vb) bd)
  have pd2 := afterP s dx pd1 xd
  have uk := distinctOwners cu t.xb a.xa bd
  have wk := separateD e a vd pd
  have ik2 := staysWhite s uk (staysWhite e.toSingle wk ik)
  exact ⟨val,lead,en2.trans en1,sz2.trans sz1,pb',pg',pu,pd2,
    forcedThird e.geo val lead ik2 ck a pd2 pg'
      (seesP e.geo (rev bd) pb') (seesP e.geo (rev t.xc) pu)⟩

/-- Any putative second share forces the third neighbor z to be the
other E target at w. This is a nonadjacent share between v and d. -/
theorem adjacentException (e : G.Ex i w v) (iu : i u = 1)
    (cu : G.Clear u) (cx : G.Clear x) (t : G.Triple u x B g)
    (wx : G.A w x = 1) (vb : G.A v B = 1) (pb : G.paint i B = 2)
    (ex : G.paint i x = 1) (bad : G.nP i x = 1) (eg : G.paint i g = 1)
    (ik : i k = 1) (ck : G.Clear k) (a : G.Triple k d g z)
    (bd : G.A B d = 1) (cb : G.Clear B) (pd : G.paint i d = 2) (vd : v ≠ d)
    (nz : G.paint i z ≠ 2) :
    G.A w z = 1 ∧ G.paint i z = 1 ∧ G.nP i d = 1 ∧ G.nP i z = 0 ∧
    (∀ m, G.A z m = 1 → 0 ≤ G.paint i m → G.paint i m = 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,pz,_⟩ :=
    adjacentTwice e iu cu cx t wx vb pb ex bad eg ik ck a bd cb pd vd
  obtain ⟨_,_,_,_,s,_⟩ := adjacentSecond e iu cu cx t wx vb pb ex bad eg
  have uk := distinctOwners cu t.xb a.xa bd
  have wk := separateD e a vd pd
  have uz := noSecond e.geo uk t.xc a.xb a.xc a.bc
  have zx : z ≠ x := by intro eq; subst z; have := t.xa; omega
  have zv : z ≠ v := by intro eq; subst z; exact nz (singleAt e.toSingle).1
  have z0 := (whiteLeaf e.geo e.valid ik a.xc).2
  have z1 := (whiteLeaf e.geo s.valid (staysWhite e.toSingle wk ik) a.xc).2
  have f1 := updated e.toSingle zv z0.1
  have f2 := updated s zx z1.1
  have := G.binary w z
  have := G.binary v z
  have := G.binary x z
  have wz : G.A w z = 1 := by omega
  have ez : G.paint i z = 1 := by omega
  have rot : G.Triple k z d g :=
    ⟨a.ac.symm,a.bc.symm,a.ab,a.xc,a.xa,a.xb,fun f => by rw [a.eval]; omega⟩
  obtain ⟨td,_,np,_⟩ := activeShare e wk ik ck rot wz ez pd
    (seesP e.geo (rev bd) pb) (.inr eg) (cb v d (rev vb) bd)
  exact ⟨wz,ez,td,np,fun _ h m => mateE e.geo e.valid ez np h m⟩

private theorem listedTriple (geo : G.Geometry) (wx : G.A w x = 1)
    (wv : G.A w v = 1) (wz : G.A w z = 1) (xv : x ≠ v)
    (xz : x ≠ z) (vz : v ≠ z) : G.Triple w x v z := by
  obtain ⟨a,b,c,t⟩ := geo.three w
  refine ⟨xv,xz,vz,wx,wv,wz,?_⟩
  intro f
  rw [t.eval]
  rcases t.casesOf wx with rfl|rfl|rfl <;>
    rcases t.casesOf wv with rfl|rfl|rfl <;>
    rcases t.casesOf wz with rfl|rfl|rfl <;> first | contradiction | omega

/-- Exchange in the opposite order, B for u followed by x for w.
At k there are now two P, g and z. The latter sees w, forcing g to
see no P. The first move had promoted g, so its original mate was E. -/
theorem reverseMate (e : G.Ex i u B) (iw : i w = 1)
    (cw : G.Clear w) (cx : G.Clear x) (r : G.Triple w x v z)
    (t : G.Triple u x B g) (vb : G.A v B = 1) (pv : G.paint i v = 2)
    (ex : G.paint i x = 1) (bad : G.nP i x = 1) (ez : G.paint i z = 1)
    (eg : G.paint i g = 1) (ik : i k = 1) (ck : G.Clear k) (a : G.Triple k d g z)
    (bd : G.A B d = 1) (pd : G.paint i d = 2) (wk : w ≠ k) :
    G.nP i g = 0 := by
  obtain ⟨_,_,_,ez',s,tie⟩ := adjacentSecond e iw cw cx r t.xa (rev vb) pv ex bad ez
  obtain ⟨_,lead1,_⟩ := keepLeading e.toSingle (leading e.opt) e.tight
  obtain ⟨val,lead,_⟩ := keepLeading s lead1 tie
  have uk := distinctOwners e.clearW t.xb a.xa bd
  have ik2 := staysWhite s wk (staysWhite e.toSingle uk ik)
  have du : d ≠ u := by intro eq; subst d; unfold paint at pd; simp [e.white] at pd
  have dx : d ≠ x := by intro eq; subst d; omega
  have xd : G.A x d = 0 := by
    rw [G.sym]
    exact noSecond e.geo du (rev bd) t.xb t.xa t.ab.symm
  have wd : G.A w d = 0 := noSecond e.geo wk r.xc a.xc a.xa a.ac.symm
  have ed := adjacentDrop e.toSingle bd pd
  have ed' : G.paint (G.move (G.move i u) w) d = 1 := by
    rw [updated s dx (by omega),wd,xd,ed]
    decide
  obtain ⟨pg,ng⟩ := afterTarget e.toSingle t.xc eg
  have xg := e.clearW x g t.xa t.xc
  have pg' := afterP s t.ac.symm pg xg
  have pz' := (afterTarget s r.xc ez').1
  have nz := seesP e.geo (rev r.xc) (singleAt s).2
  have r2 : G.r (G.move (G.move i u) w) k = 2 := by
    simp [Graph.r,a.eval,P,bit,ed',pg',pz']
  have bd2 := (ownerBound (makeStar e.geo val ik2 ck (by omega)) lead).1 (by omega)
  rw [dTriple a] at bd2
  simp [Graph.b,a.eval,P,E,bit,ed',pg',pz'] at bd2
  have nn := nonneg e.geo (G.move (G.move i u) w) g
  have zero : G.nP (G.move (G.move i u) w) g = 0 := by omega
  have one := oneLoss e.geo s xg t.ac
    (show G.Common (G.move i u) x g u from ⟨rev t.xa,rev t.xc,(singleAt e.toSingle).2⟩) zero
  omega

/-- A shared target of two distinct clear owners is itself clear. -/
private theorem clearShared (geo : G.Geometry) (cw : G.Clear w) (cu : G.Clear u)
    (wu : w ≠ u) (wx : G.A w x = 1) (ux : G.A u x = 1) : G.Clear x := by
  intro a b xa xb
  by_cases ab : a = b
  · subst b; exact G.diag a
  rcases G.binary a b with f|f
  · exact f
  exfalso
  have aw : a ≠ w := by intro eq; subst a; have := cw x b wx f; omega
  have au : a ≠ u := by intro eq; subst a; have := cu x b ux f; omega
  have l := listedTriple geo (rev wx) (rev ux) xa wu aw.symm au.symm
  rcases l.casesOf xb with bw|bu|ba
  · subst b; have := cw x a wx (rev f); omega
  · subst b; have := cu x a ux (rev f); omega
  · exact ab ba.symm

/-- Ordinary local hypotheses for a second adjacent share at B.
No assumption is made about the type of the mate of g or about
whether w meets z. A P mate of x suffices, irrespective of the core. -/
structure AdjacentJ (G : Graph V) (i : V → Int) (w v u B x g k d z : V) : Prop where
  first : G.Ex i w v
  secondOwner : i u = 1
  clearU : G.Clear u
  clearB : G.Clear B
  atU : G.Triple u x B g
  wx : G.A w x = 1
  vb : G.A v B = 1
  pb : G.paint i B = 2
  ex : G.paint i x = 1
  bad : G.nP i x = 1
  eg : G.paint i g = 1
  thirdOwner : i k = 1
  clearK : G.Clear k
  atK : G.Triple k d g z
  bd : G.A B d = 1
  pd : G.paint i d = 2
  other : G.paint i z ≠ 2

private theorem AdjacentJ.distinct (h : G.AdjacentJ i w v u B x g k d z) : v ≠ d := by
  have e := h.first
  have t := h.atU
  have a := h.atK
  have wu := distinctOwners e.clearW e.touch t.xb h.vb
  intro eq
  subst d
  have eq := ownUnique e.geo e.valid (singleAt e.toSingle).1 e.white h.thirdOwner
    e.touch a.xa
  subst k
  exact t.ac (e.geo.square w u x g wu h.wx a.xb t.xa t.xc)

/-- The two exchange orders force the remaining target to be shared
back at w. Both g and z have only E mates, and d is a loose T. -/
theorem adjacentJ (h : G.AdjacentJ i w v u B x g k d z) :
    G.A w z = 1 ∧ G.paint i z = 1 ∧ G.nP i d = 1 ∧ G.b i k = 2 ∧
    G.nP i z = 0 ∧ G.nP i g = 0 ∧
    (∀ m, G.A z m = 1 → 0 ≤ G.paint i m → G.paint i m = 1) ∧
    (∀ m, G.A g m = 1 → 0 ≤ G.paint i m → G.paint i m = 1) := by
  have e := h.first
  have t := h.atU
  have a := h.atK
  have wu := distinctOwners e.clearW e.touch t.xb h.vb
  have uk := distinctOwners h.clearU t.xb a.xa h.bd
  have cx := clearShared e.geo e.clearW h.clearU wu h.wx t.xa
  have vd := h.distinct
  have wk := separateD e a vd h.pd
  obtain ⟨wz,ez,td,nz,mz⟩ := adjacentException e h.secondOwner h.clearU cx t h.wx
    h.vb h.pb h.ex h.bad h.eg h.thirdOwner h.clearK a h.bd h.clearB h.pd vd h.other
  have xz : x ≠ z := by
    intro eq
    subst z
    exact t.ac (e.geo.square u k x g uk t.xa t.xc a.xc a.xb)
  have pv := (singleAt e.toSingle).1
  have xv : x ≠ v := by intro eq; rw [← eq] at pv; have := h.ex; omega
  have vz : v ≠ z := by intro eq; rw [eq] at pv; omega
  have r := listedTriple e.geo h.wx e.touch wz xv xz vz
  have xb := (commonX e.geo e.valid vd pv h.pd
    (show G.Common i v d B from ⟨h.vb,rev h.bd,h.pb⟩)).1
  have rot : G.Triple u B x g :=
    ⟨t.ab.symm,t.bc,t.ac,t.xb,t.xa,t.xc,fun f => by rw [t.eval]; omega⟩
  have miss : (G.IsM i x ∨ G.IsM i g → G.nP i B = 2) ∧
      ¬ (G.IsM i x ∧ G.IsM i g) := by
    exact ⟨fun _ => xb, fun m => by have := m.1.1; have := h.ex; omega⟩
  have e' := (fromNormal e.geo e.valid e.opt h.secondOwner rot h.pb
    (by omega) miss h.clearU h.clearB (.inl xb)).1
  have ng := reverseMate e' e.white e.clearW cx r t h.vb pv h.ex h.bad ez
    h.eg h.thirdOwner h.clearK a h.bd h.pd wk
  exact ⟨wz,ez,td,by simp [Graph.b,a.eval,E,bit,h.pd,h.eg,ez],nz,ng,mz,
    fun _ edge pos => mateE e.geo e.valid h.eg ng edge pos⟩

theorem noSecondShare (h : G.AdjacentJ i w v u B x g k d z)
    (apart : G.A w z = 0) : False := by
  have := (adjacentJ h).1
  omega

/-- Distance at most two between distinct vertices, in the original
graph. We use this only on the six specified nonwhite vertices. -/
def SquareEdge (G : Graph V) (a b : V) : Prop :=
  a ≠ b ∧ (G.A a b = 1 ∨ ∃ m, G.A a m = 1 ∧ G.A b m = 1)

private theorem saturated (geo : G.Geometry) (val : G.Valid i) (xy : G.A x y = 1)
    (sat : G.N i x + G.nP i x = 3) : i y = 1 ∨ G.paint i y = 2 := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  have le (q : V) : i q + P (G.paint i) q ≤ 1 := by
    have := val q
    unfold P bit paint
    omega
  have := le a
  have := le b
  have := le c
  unfold nP at sat
  rw [t.eval,t.eval] at sat
  rcases t.casesOf xy with rfl|rfl|rfl <;> unfold P bit at * <;> omega

private theorem farZero (geo : G.Geometry) (val : G.Valid i) (iw : i w = 1)
    (wv : G.A w v = 1) (wg : G.A w g = 0) (pv : G.paint i v = 2)
    (xv : G.nP i v = 2) (ng : G.nP i g = 0) : ¬ G.SquareEdge v g := by
  rintro ⟨_,vg|⟨m,vm,gm⟩⟩
  · have := seesP geo (rev vg) pv; omega
  have nv : G.N i v = 1 := by unfold paint at pv; omega
  rcases saturated geo val vm (by omega) with im|pm
  · have eq := ownUnique geo val pv iw im wv (rev vm)
    subst m
    have := rev gm
    omega
  · have := seesP geo gm pm; omega

private theorem farOne (geo : G.Geometry) (val : G.Valid i) (ik : i k = 1)
    (kd : G.A k d = 1) (kx : G.A k x = 0) (pd : G.paint i d = 2)
    (td : G.nP i d = 1) (bd : G.A B d = 1) (pb : G.paint i B = 2)
    (xb : G.A x B = 0) (xd : G.A x d = 0)
    (ex : G.paint i x = 1) (bad : G.nP i x = 1) : ¬ G.SquareEdge x d := by
  rintro ⟨_,dx|⟨m,xm,dm⟩⟩
  · omega
  have nx : G.N i x = 2 := by unfold paint at ex; omega
  rcases saturated geo val xm (by omega) with im|pm
  · have eq := ownUnique geo val pd ik im kd (rev dm)
    subst m
    have := rev xm
    omega
  · have eq := uniqueOne geo (pFlag (G.paint i)) td dm (rev bd)
      (by simp [P,bit,pm]) (by simp [P,bit,pb])
    subst m
    omega

/-- The residual configuration is an induced octahedron in the square.
Its opposite pairs are (v,g), (B,z), (x,d). No coloring input. -/
theorem adjacentOctahedron (h : G.AdjacentJ i w v u B x g k d z) :
    (v ≠ g ∧ B ≠ z ∧ x ≠ d) ∧
    (¬ G.SquareEdge v g ∧ ¬ G.SquareEdge B z ∧ ¬ G.SquareEdge x d) ∧
    (G.SquareEdge v B ∧ G.SquareEdge v z ∧ G.SquareEdge g B ∧ G.SquareEdge g z) ∧
    (G.SquareEdge v x ∧ G.SquareEdge v d ∧ G.SquareEdge g x ∧ G.SquareEdge g d) ∧
    (G.SquareEdge B x ∧ G.SquareEdge B d ∧ G.SquareEdge z x ∧ G.SquareEdge z d) := by
  obtain ⟨wz,ez,td,_,nz,ng,_⟩ := adjacentJ h
  have e := h.first
  have t := h.atU
  have a := h.atK
  have wu := distinctOwners e.clearW e.touch t.xb h.vb
  have uk := distinctOwners h.clearU t.xb a.xa h.bd
  have wg := noSecond e.geo wu h.wx t.xa t.xc t.ac
  have uz := noSecond e.geo uk t.xc a.xb a.xc a.bc
  have kx := noSecond e.geo uk.symm a.xb t.xc t.xa t.ac.symm
  have pv := (singleAt e.toSingle).1
  have ex := h.ex
  have pb := h.pb
  have eg := h.eg
  have pd := h.pd
  have vd := h.distinct
  have vg : v ≠ g := by intro eq; rw [eq] at pv; omega
  have bz : B ≠ z := by intro eq; rw [eq] at pb; omega
  have xd : x ≠ d := by intro eq; rw [eq] at ex; omega
  have xz : x ≠ z := by intro eq; rw [eq] at kx; have := a.xc; omega
  have vx : v ≠ x := by intro eq; rw [eq] at pv; omega
  have vz : v ≠ z := by intro eq; rw [eq] at pv; omega
  have r := listedTriple e.geo e.touch h.wx wz vx vz xz
  have xv : G.nP i v = 2 := by
    have tie := e.tight
    rw [dTriple r] at tie
    simpa [Graph.b,r.eval,P,E,bit,pv,ex,ez] using tie
  have xb := (commonX e.geo e.valid vd pv pd
    (show G.Common i v d B from ⟨h.vb,rev h.bd,pb⟩)).1
  have du : d ≠ u := by intro eq; subst d; unfold paint at pd; simp [h.secondOwner] at pd
  have noxd : G.A x d = 0 := by
    rw [G.sym]
    exact noSecond e.geo du (rev h.bd) t.xb t.xa t.ab.symm
  have two {p q m : V} (ne : p ≠ q) (mp : G.A m p = 1) (mq : G.A m q = 1) :
      G.SquareEdge p q := ⟨ne,.inr ⟨m,rev mp,rev mq⟩⟩
  exact ⟨⟨vg,bz,xd⟩,
    ⟨farZero e.geo e.valid e.white e.touch wg pv xv ng,
     farZero e.geo e.valid h.secondOwner t.xb uz pb xb nz,
     farOne e.geo e.valid h.thirdOwner a.xa kx pd td h.bd pb
       (h.clearU x B t.xa t.xb) noxd ex h.bad⟩,
    ⟨⟨adjNe h.vb,.inl h.vb⟩, two vz e.touch wz,
      two t.bc.symm t.xc t.xb, two a.bc a.xb a.xc⟩,
    ⟨two vx e.touch h.wx, two vd (rev h.vb) h.bd,
      two t.ac.symm t.xc t.xa, two a.ab.symm a.xb a.xa⟩,
    ⟨two t.ab.symm t.xb t.xa, ⟨adjNe h.bd,.inl h.bd⟩,
      two xz.symm wz h.wx, two a.ac.symm a.xc a.xa⟩⟩

end
end Exchange.Graph
