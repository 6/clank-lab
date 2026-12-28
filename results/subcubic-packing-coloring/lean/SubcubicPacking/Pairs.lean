-- The neighbors of the E-vertices in an exactly counted critical set.
import SubcubicPacking.Model

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
open Search (Ty Ob)
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (H : Exact G i K)
include H

/-- The `P`-vertex of `u` is next to the `E`-vertex between `s` and `t`. -/
def MP (u s t : Own H) : Prop := (ty H u).isP = true ∧ s ≠ t ∧
  ∃ x, EC G i K x ∧ G.A (pv H u) x = 1 ∧ G.A s.1 x = 1 ∧ G.A t.1 x = 1

/-- Two `E`-vertices are adjacent or have a common nonwhite neighbor. -/
def Lk (x y : V) : Prop := G.A x y = 1 ∨ ∃ f, i f = 0 ∧ G.A x f = 1 ∧ G.A y f = 1

def ME (s t a b : Own H) : Prop := s ≠ t ∧ a ≠ b ∧ ∃ x y, EC G i K x ∧ EC G i K y ∧ x ≠ y ∧ Lk (G := G) (i := i) x y ∧
  G.A s.1 x = 1 ∧ G.A t.1 x = 1 ∧ G.A a.1 y = 1 ∧ G.A b.1 y = 1

theorem ei {x : V} (e : EC G i K x) : i x = 0 := H.core.sub x e.1
theorem pvi {s : Own H} (p : (ty H s).isP = true) : i (pv H s) = 0 := H.core.sub _ (isP_nor H p).k

theorem mateE {u : Own H} (p : (ty H u).isP = true) {x y : V} (ex : EC G i K x) (ey : EC G i K y)
    (ux : G.A (pv H u) x = 1) (uy : G.A (pv H u) y = 1) : x = y := by
  have n := isP_nor H p
  have q := H.np n
  have l := nLower H.geo (f := E (G.paint i)) (fun _ => bnn _) ux
  change _ ≤ G.b i (pv H u) at l
  simp only [E,bit,ex.2,if_true] at l
  exact uniqueOne H.geo (f := E (G.paint i)) (fun u => by unfold E bit; split <;> omega) (show G.b i (pv H u) = 1 by omega) ux uy (by simp [E,bit,ex.2]) (by simp [E,bit,ey.2])

theorem mateB {u : Own H} (p : (ty H u).isP = true) {x : V} (ex : EC G i K x) (ux : G.A (pv H u) x = 1) :
    G.nP i (pv H u) = 1 ∧ G.nP i x = 1 := by
  have n := isP_nor H p
  have q := H.np n
  have l := nLower H.geo (f := E (G.paint i)) (fun _ => bnn _) ux
  change _ ≤ G.b i (pv H u) at l
  simp only [E,bit,ex.2,if_true] at l
  have l := nLower H.geo (f := P (G.paint i)) (fun _ => bnn _) (rev ux)
  change _ ≤ G.nP i x at l
  simp only [P,bit,n.p,if_true] at l
  have := H.npE ex.2
  omega

theorem mateTL {u : Own H} (p : (ty H u).isP = true) (one : G.nP i (pv H u) = 1) : ty H u = .T ∨ ty H u = .L := by
  have := nPval H p
  rw [one] at this
  revert p this
  generalize ty H u = y
  cases y <;> simp [Ty.isP,Ty.p]

/-- At a mated target, an exchangeable owner meets only an `X`, or an owner with no `P`-vertex. -/
theorem sharedX {s t : Own H} (st : s ≠ t) {x : V} (e : EC G i K x) (sx : G.A s.1 x = 1) (tx : G.A t.1 x = 1)
    (ps : (ty H s).isP = true) (pt : (ty H t).isP = true) (es : ty H s = .T ∨ ty H s = .X) (np : G.nP i x = 1) :
    Rel H false s t ∧ ty H s = .X := by
  rcases shared H st e sx tx ps pt es with ⟨a,b⟩|⟨_,_,q,_⟩
  · exact ⟨(relF H).mpr ⟨ps,pt,a⟩,b.resolve_right fun q => by omega⟩
  · omega

theorem mateSide {u s t : Own H} (m : MP H u s t) : s ≠ u ∧ ¬ Rel H false u s ∧ (ty H s = .B → ty H t = .F) ∧
    (ty H s = .T ∨ ty H s = .X → (ty H t).isP = false → ty H t = .F) ∧
    (ty H u = .T → ty H s = .X → ∃ v, ty H v = .X ∧ Rel H false s v ∧ Rel H false u v) := by
  obtain ⟨p,st,x,e,ux,sx,tx⟩ := m
  have nu := isP_nor H p
  have nn := mateB H p e ux
  have su : s ≠ u := by
    rintro rfl
    have := H.clearS s _ _ nu.own sx
    omega
  have nr : ¬ Rel H false u s := by
    intro r
    rw [relF] at r
    have ns := isP_nor H r.2.1
    have := H.geo.square (pv H u) s.1 x (pv H s) (by rintro q; have := pvi H p; have := s.2.1; rw [q] at *; omega) ux r.2.2 sx ns.own
    have := e.2; have := ns.p; simp_all
  refine ⟨su,nr,fun sB => (noB H st.symm e tx sx sB).2.2.2 nn.2,?_,?_⟩
  · intro es pt
    have ps : (ty H s).isP = true := by rcases es with q|q <;> rw [q] <;> rfl
    have ns := isP_nor H ps
    have cs := class_ H s
    have ev : Exch G i K (pv H s) := es.elim (fun q => .inr (cs.1.mp q).2) (fun q => .inl (cs.2.2.mp q).2)
    by_cases tB : ty H t = .B
    · have := noB H st e sx tx tB
      exact (es.elim this.1 this.2.1).elim
    · obtain ⟨c,d,q,kt,_⟩ := atE H e tx
      revert tB pt kt
      generalize ty H t = y
      intro pt tB kt
      cases kt with
      | A zc ed =>
        have := H.besideA ev ns e.2 e.1 sx t.2.1 (fun q => st (Subtype.ext q)) q zc.2 ed.2
        omega
      | F => rfl
      | B => exact absurd rfl tB
      | T => cases pt
      | L => cases pt
      | X => cases pt
  · intro uT sX
    have ps : (ty H s).isP = true := by rw [sX]; rfl
    have ns := isP_nor H ps
    have cs := (class_ H s).2.2.mp sX
    have cu := (class_ H u).1.mp uT
    obtain ⟨c,d,q,ks,hc⟩ := atE H e sx
    have hc := hc ps
    rw [sX] at ks
    cases ks with
    | X n xc ed =>
      subst hc
      obtain ⟨_,_,_,y,cy⟩ := mateRule (H.ex (.inr cu.2) nu) (fun q => su (Subtype.ext q.symm)) s.2.1 (H.clearS s) q ux e.2
        nn.1 n.p xc.2.1 ed.2
      have ne : pv H u ≠ pv H s := fun q => su (pv_inj H p ps q).symm
      have xy := commonCore H.core ⟨nu.k,nu.p⟩ ⟨ns.k,ns.p⟩ ne nu.clear ns.clear (.inl nn.1) cy
      obtain ⟨v,nv,pv',ev⟩ := owner H xy.1
      exact ⟨v,(class_ H v).2.2.mpr ⟨pv',by rw [ev]; exact xy⟩,(relF H).mpr ⟨ps,pv',by rw [ev]; exact cy.2.1⟩,
        (relF H).mpr ⟨p,pv',by rw [ev]; exact cy.1⟩⟩

theorem mateBoth {u s t : Own H} (m : MP H u s t) (ps : (ty H s).isP = true) (pt : (ty H t).isP = true)
    (nl : ¬ (ty H s = .L ∧ ty H t = .L)) : Rel H false s t ∧ ty H s ≠ .T ∧ ty H t ≠ .T := by
  obtain ⟨p,st,x,e,ux,sx,tx⟩ := m
  have nn := (mateB H p e ux).2
  have a := fun q => sharedX H st e sx tx ps pt q nn
  have b := fun q => sharedX H st.symm e tx sx pt ps q nn
  have sT : ty H s ≠ .T := fun q => by have := (a (.inl q)).2; rw [q] at this; cases this
  have tT : ty H t ≠ .T := fun q => by have := (b (.inl q)).2; rw [q] at this; cases this
  refine ⟨?_,sT,tT⟩
  by_cases sl : ty H s = .L
  · have := (b (exchType H pt fun q => nl ⟨sl,q⟩)).1
    exact (world H).sym false _ _ this
  · exact (a (exchType H ps sl)).1

theorem mateCap {s : Own H} (es : ty H s = .T ∨ ty H s = .X) (l : List (Own H)) (ln : l.Nodup)
    (hl : ∀ t ∈ l, ∃ u, MP H u s t) :
    ∃ l' : List (Own H), l'.Nodup ∧ l.length ≤ l'.length ∧ ∀ v ∈ l', ty H v = .X ∧ Rel H false s v := by
  have ps : (ty H s).isP = true := by rcases es with q|q <;> rw [q] <;> rfl
  have ns := isP_nor H ps
  have cs := class_ H s
  have ev : Exch G i K (pv H s) := es.elim (fun q => .inr (cs.1.mp q).2) (fun q => .inl (cs.2.2.mp q).2)
  obtain ⟨e₁,e₂,t⟩ := first H.geo ns.own
  obtain ⟨p₁,p₂,tv⟩ := first H.geo (rev ns.own)
  have c := H.badCount ev ns t tv
  let Q : V → Prop := fun x => G.paint i x = 1 ∧ G.nP i x = 1
  let R : V → Prop := fun x => G.paint i x = 2 ∧ G.nP i x = 2
  have len : ∀ (S : V → Prop) (a b : V), ((([a,b].filter fun x => decide (S x)).length : ℕ) : Int) = bit (S a) + bit (S b) := by
    intro S a b
    by_cases qa : S a <;> by_cases qb : S b <;> simp [List.filter_cons,qa,qb,bit]
  have tgt : ∀ t : Own H, ∃ x, t ∈ l → x ∈ [e₁,e₂].filter (fun x => decide (Q x)) ∧ G.A s.1 x = 1 ∧ G.A t.1 x = 1 ∧ EC G i K x ∧ s ≠ t := by
    intro t'
    by_cases m : t' ∈ l
    · obtain ⟨u,p,st,x,e,ux,sx,tx⟩ := hl t' m
      refine ⟨x,fun _ => ⟨List.mem_filter.mpr ⟨?_,decide_eq_true ⟨e.2,(mateB H p e ux).2⟩⟩,sx,tx,e,st⟩⟩
      rcases t.casesOf sx with q|q|q
      · have := ns.p; have := e.2; rw [q] at this; omega
      · simp [q]
      · simp [q]
    · exact ⟨s.1,fun h => absurd h m⟩
  choose x hx using tgt
  have ll : l.length ≤ ([e₁,e₂].filter fun x => decide (Q x)).length := by
    rw [← List.length_map x]
    refine (List.subperm_of_subset (List.Nodup.map_on (fun a ha b hb e => ?_) ln) fun y m => ?_).length_le
    · have q := hx a ha; have q' := hx b hb
      rw [← e] at q'
      have o := oth_spec H q.2.2.2.1 q.2.1
      exact ((o.2.2 a q.2.2.1).resolve_left (Ne.symm q.2.2.2.2)).trans ((o.2.2 b q'.2.2.1).resolve_left (Ne.symm q'.2.2.2.2)).symm
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      exact (hx a ha).1
  have pk : ∀ y ∈ [p₁,p₂].filter (fun x => decide (R x)), PC G i K y ∧ G.nP i y = 2 ∧ G.A (pv H s) y = 1 := by
    intro y m
    obtain ⟨m1,m2⟩ := List.mem_filter.mp m
    have m2 := of_decide_eq_true m2
    have a : G.A (pv H s) y = 1 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at m1
      rcases m1 with rfl|rfl
      · exact tv.xb
      · exact tv.xc
    exact ⟨⟨H.pKeep ⟨ns.k,ns.p⟩ a (H.toCrit.zero (by have := m2.1; omega)),m2.1⟩,m2.2,a⟩
  refine ⟨([p₁,p₂].filter fun x => decide (R x)).map fun y => owns H y s,List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.filter _ (by simp [tv.bc])),?_,?_⟩
  · rw [← (owns_spec H (s0 := s) (pk a ha).1).2.2,← (owns_spec H (s0 := s) (pk b hb).1).2.2]
    exact congrArg _ e
  · rw [List.length_map]
    refine ll.trans ?_
    have : (([e₁,e₂].filter fun x => decide (Q x)).length : Int) ≤ ([p₁,p₂].filter fun x => decide (R x)).length := by
      refine le_trans (le_of_eq ?_) (c.trans (le_of_eq ?_))
      · convert len Q e₁ e₂
      · convert (len R p₁ p₂).symm
    exact_mod_cast this
  · intro v m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    have q := owns_spec H (s0 := s) (pk y hy).1
    exact ⟨(class_ H _).2.2.mpr ⟨q.2.1,by rw [q.2.2]; exact ⟨(pk y hy).1,(pk y hy).2.1,H.clear (pk y hy).1.1⟩⟩,
      (relF H).mpr ⟨ps,q.2.1,by rw [q.2.2]; exact (pk y hy).2.2⟩⟩

theorem lkS {x y : V} (l : Lk (G := G) (i := i) x y) : Lk (G := G) (i := i) y x := by
  rcases l with l|⟨f,a,b,c⟩
  · exact .inl (rev l)
  · exact .inr ⟨f,a,c,b⟩

/-- The nonwhite neighbor of an `E`-vertex is unique. -/
theorem nonw {x p q : V} (e : EC G i K x) (xp : G.A x p = 1) (xq : G.A x q = 1) (ip : i p = 0) (iq : i q = 0) : p = q :=
  eUnique H.core e.2 (rev xp) (rev xq) ip iq

theorem mE_symm {s t a b : Own H} (m : ME H s t a b) : ME H a b s t ∧ ME H t s a b ∧ ME H s t b a := by
  obtain ⟨n1,n2,x,y,ex,ey,ne,l,sx,tx,ay,by'⟩ := m
  exact ⟨⟨n2,n1,y,x,ey,ex,ne.symm,lkS H l,ay,by',sx,tx⟩,⟨n1.symm,n2,x,y,ex,ey,ne,l,tx,sx,ay,by'⟩,
    ⟨n1,n2.symm,x,y,ex,ey,ne,l,sx,tx,by',ay⟩⟩

theorem mE_not {s t a b : Own H} (m : ME H s t a b) (u : Own H) : ¬ MP H u s t := by
  rintro ⟨p,st,z,ez,uz,sz,tz⟩
  obtain ⟨_,n2,x,y,ex,ey,ne,l,sx,tx,ay,by'⟩ := m
  obtain rfl := meet H st sx tx sz tz
  have n := isP_nor H p
  rcases l with l|⟨f,jf,xf,yf⟩
  · have := nonw H ex l (rev uz) (ei H ey) (pvi H p)
    have := ey.2; have := n.p; simp_all
  · obtain rfl := nonw H ex xf (rev uz) jf (pvi H p)
    exact ne (mateE H p ex ey (rev xf) (rev yf))

theorem mE_ex {s t : Own H} (r : Rel H true s t) (nm : ∀ u, ¬ MP H u s t) :
    ∃ a b, ME H s t a b ∧ Rel H true a b ∧ (∀ u, ¬ MP H u a b) ∧ s ≠ a ∧ s ≠ b ∧ t ≠ a ∧ t ≠ b := by
  rw [relT] at r
  obtain ⟨st,x,e,sx,tx⟩ := r
  obtain ⟨f,w,u,tr,jf,iw,iu⟩ := H.frameE e
  have key : ∃ y, EC G i K y ∧ x ≠ y ∧ Lk (G := G) (i := i) x y := by
    have pf := palette H.val f
    have cnt : 1 ≤ G.N (F i) f := by
      have := nLower H.geo (f := F i) (fnn H.val) (rev tr.xa)
      have := ei H e
      unfold F at *; omega
    by_cases f1 : G.paint i f = 1
    · exact ⟨f,⟨eKeep H.core e tr.xa f1,f1⟩,adjNe tr.xa,.inl tr.xa⟩
    · have f2 : G.paint i f = 2 := by omega
      have nk : ¬ K f := by
        intro kf
        obtain ⟨u,_,pu,eu⟩ := owner H (v := f) ⟨kf,f2⟩
        exact nm u ⟨pu,st,x,e,by rw [eu]; exact rev tr.xa,sx,tx⟩
      -- the other nonwhite neighbor of `f` is in the critical set
      have z0 := atZero (G := G) (K := K) (f := via G i K (F i)) (vnn H.core (fnn H.val)) (Exact.zero H).2 e.1
      have z1 := nLower H.geo (f := fun a => F i a * G.N (outside i K) a) (fun a => Int.mul_nonneg (fnn H.val a) (nNN H.geo (ob i K) a)) tr.xa
      change _ ≤ via G i K (F i) x at z1
      have o0 := nNN H.geo (ob i K) f
      have z2 : G.N (outside i K) f = 0 := by
        have : F i f = 1 := by simp [F,jf]
        rw [this,z0] at z1; omega
      obtain ⟨g,h,tf⟩ := first H.geo (rev tr.xa)
      have hy : ∃ y, x ≠ y ∧ G.A f y = 1 ∧ i y = 0 := by
        have c2 : G.N (F i) f = 2 := by omega
        rw [tf.eval] at c2
        have := flags H.val g; have := flags H.val h; have := ei H e
        unfold F at c2
        by_cases ig : i g = 0
        · exact ⟨g,tf.ab,tf.xb,ig⟩
        · exact ⟨h,tf.ac,tf.xc,by omega⟩
      obtain ⟨y,xy,fy,iy⟩ := hy
      have ky : K y := by
        by_contra ky
        have := nLower H.geo (ob i K) fy
        rw [z2] at this
        simp [outside,bit,ky,iy] at this
      refine ⟨y,⟨ky,?_⟩,xy,.inr ⟨f,jf,tr.xa,rev fy⟩⟩
      have py := palette H.val y
      have cy : 1 ≤ G.N (F i) y := by
        have := nLower H.geo (f := F i) (fnn H.val) (rev fy)
        unfold F at *; omega
      by_contra y1
      exact nk (H.pKeep ⟨ky,by omega⟩ (rev fy) jf)
  obtain ⟨y,ey,xy,l⟩ := key
  obtain ⟨f',a,b,ty',jf',ab⟩ := ends H ey
  have m : ME H s t a b := ⟨st,ab,x,y,e,ey,xy,l,sx,tx,rev ty'.xb,rev ty'.xc⟩
  have apart : ∀ {p q : Own H}, G.A p.1 x = 1 → G.A q.1 y = 1 → p ≠ q := by
    rintro p _ px qy rfl
    rcases l with l|⟨f,jf,xf,yf⟩
    · have := H.clearS p _ _ px qy; omega
    · exact xy (H.geo.square p.1 f x y (by rintro q; have := p.2.1; rw [q] at this; omega) px qy (rev xf) (rev yf))
  exact ⟨a,b,m,(relT H).mpr ⟨ab,y,ey,rev ty'.xb,rev ty'.xc⟩,fun u => mE_not H (mE_symm H m).1 u,
    apart sx (rev ty'.xb),apart sx (rev ty'.xc),apart tx (rev ty'.xb),apart tx (rev ty'.xc)⟩

theorem mE_uniq {s t a b c d : Own H} (m : ME H s t a b) (m' : ME H s t c d) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  obtain ⟨st,ab,x,y,ex,ey,xy,l,sx,tx,ay,by'⟩ := m
  obtain ⟨_,cd,x',y',_,ey',xy',l',sx',tx',cy,dy⟩ := m'
  obtain rfl := meet H st sx tx sx' tx'
  have : y = y' := by
    rcases l with l|⟨f,jf,xf,yf⟩ <;> rcases l' with l'|⟨f',jf',xf',yf'⟩
    · exact nonw H ex l l' (ei H ey) (ei H ey')
    · obtain rfl := nonw H ex l xf' (ei H ey) jf'
      exact absurd (nonw H ey (rev l) (rev yf') (ei H ex) (ei H ey')) xy'
    · obtain rfl := nonw H ex xf l' jf (ei H ey')
      exact absurd (nonw H ey' (rev l') (rev yf) (ei H ex) (ei H ey)) xy
    · obtain rfl := nonw H ex xf xf' jf jf'
      obtain ⟨g,t⟩ := two H.geo (rev xf) (rev yf) xy
      rcases t.casesOf (rev yf') with q|q|q
      · exact absurd q.symm xy'
      · exact q.symm
      · have := H.val f
        rw [t.eval,← q] at this
        have := ei H ex; have := ei H ey; have := ei H ey'
        omega
  subst this
  have o := oth_spec H ey ay
  have bo := (o.2.2 b by').resolve_left (Ne.symm ab)
  rcases o.2.2 c cy with q|q
  · subst q; exact .inl ⟨rfl,((o.2.2 d dy).resolve_left (Ne.symm cd)).trans bo.symm⟩
  · refine .inr ⟨q.trans bo.symm,(o.2.2 d dy).resolve_right fun q' => cd (q.trans q'.symm)⟩

/-- The two owners at each `E`-vertex. -/
theorem pairs_ : ∃ l : List (Sym2 (Own H)), l.length = (G.vs.filter fun x => decide (EC G i K x)).length ∧
    ∀ s t : Own H, Rel H true s t → s(s,t) ∈ l := by
  have ch : ∀ x, EC G i K x → ∃ p : Sym2 (Own H), ∀ s t : Own H, s ≠ t → G.A s.1 x = 1 → G.A t.1 x = 1 → s(s,t) = p := by
    intro x e
    obtain ⟨f,a,b,tr,jf,ab⟩ := ends H e
    have all : ∀ u : Own H, G.A u.1 x = 1 → u = a ∨ u = b := by
      intro u ux
      rcases tr.casesOf (rev ux) with q|q|q
      · have := u.2.1; rw [q] at this; omega
      · exact .inl (Subtype.ext q)
      · exact .inr (Subtype.ext q)
    refine ⟨s(a,b),fun s t st sx tx => ?_⟩
    rcases all s sx with rfl|rfl <;> rcases all t tx with rfl|rfl
    · exact absurd rfl st
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl st
  have me : ∀ x ∈ G.vs.filter fun x => decide (EC G i K x), EC G i K x := fun x m => of_decide_eq_true (List.mem_filter.mp m).2
  refine ⟨(G.vs.filter fun x => decide (EC G i K x)).attach.map fun x => (ch x.1 (me x.1 x.2)).choose,by simp,fun s t r => ?_⟩
  obtain ⟨n,x,e,sx,tx⟩ := (relT H).mp r
  have mx : x ∈ G.vs.filter fun x => decide (EC G i K x) := List.mem_filter.mpr ⟨inVs G x,decide_eq_true e⟩
  exact List.mem_map.mpr ⟨⟨x,mx⟩,List.mem_attach _ _,((ch x (me x mx)).choose_spec s t n sx tx).symm⟩

noncomputable def mates : Search.Mates (world H) where
  m := (G.vs.filter fun x => decide (EC G i K x)).length
  all := pairs_ H
  mP := MP H
  symP := by rintro u s t ⟨p,n,x,e,a,b,c⟩; exact ⟨p,n.symm,x,e,a,c,b⟩
  edge := by rintro u s t ⟨p,n,x,e,a,b,c⟩; exact (relT H).mpr ⟨n,x,e,b,c⟩
  ex := by
    intro u h
    have p : (ty H u).isP = true := by rcases h with q|q <;> (have q : ty H u = _ := q; rw [q]; rfl)
    have tc : TC G i K (pv H u) := h.elim (fun q => ((class_ H u).1.mp q).2.1) (fun q => ((class_ H u).2.1.mp q).2.1)
    obtain ⟨x,ux,e,_⟩ := tMate H.core tc
    obtain ⟨f,s,t,tr,_,st⟩ := ends H e
    exact ⟨s,t,p,st,x,e,ux,rev tr.xb,rev tr.xc⟩
  src := by rintro u s t ⟨p,n,x,e,a,_⟩; exact mateTL H p (mateB H p e a).1
  one := by
    rintro u v s t ⟨p,n,x,e,a,b,c⟩ ⟨p',_,x',e',a',b',c'⟩
    obtain rfl := meet H n b c b' c'
    exact pv_inj H p p' (eUnique H.core e.2 a a' (pvi H p) (pvi H p'))
  uniq := by
    rintro u s t a b ⟨p,n,x,e,ux,sx,tx⟩ ⟨_,n',x',e',ux',ax,bx⟩
    obtain rfl := mateE H p e e' ux ux'
    have o := oth_spec H e sx
    have ho := (o.2.2 t tx).resolve_left (Ne.symm n)
    rcases o.2.2 a ax with q|q
    · subst q; exact .inl ⟨rfl,((o.2.2 b bx).resolve_left (Ne.symm n')).trans ho.symm⟩
    · exact .inr ⟨q.trans ho.symm,(o.2.2 b bx).resolve_right fun q' => n' (q.trans q'.symm)⟩
  side _ _ _ m := mateSide H m
  both _ _ _ m := mateBoth H m
  cap _ es l ln hl := mateCap H es l ln hl
  mE := ME H
  symE _ _ _ _ m := mE_symm H m
  exE _ _ r nm := mE_ex H r nm
  uniqE _ _ _ _ _ _ m m' := mE_uniq H m m'
  notE _ _ _ _ m := mE_not H m

end SubcubicPacking.Crit
