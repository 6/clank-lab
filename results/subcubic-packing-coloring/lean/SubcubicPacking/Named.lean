-- The vertices of an exactly counted critical set, named by their owners.
import SubcubicPacking.Pairs

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
open Search (Ty Ob Form Link)
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (H : Exact G i K)
include H

def Zv (_ : Exact G i K) : Type := {z : V // ZC G i K z}
def IZ (z : Zv H) (s : Own H) : Prop := G.A s.1 z.1 = 1

noncomputable def mid (s t : Own H) : V :=
  haveI : Nonempty V := ⟨s.1⟩; Classical.epsilon fun x => EC G i K x ∧ G.A s.1 x = 1 ∧ G.A t.1 x = 1
noncomputable def cen (a b c : Own H) : V :=
  haveI : Nonempty V := ⟨a.1⟩; Classical.epsilon fun x => ZC G i K x ∧ G.A a.1 x = 1 ∧ G.A b.1 x = 1 ∧ G.A c.1 x = 1

noncomputable def nm : Ob (Own H) → V
  | .P s => pv H s | .E s t => mid H s t | .Z a b c => cen H a b c

theorem mid_eq {s t : Own H} {x : V} (st : s ≠ t) (e : EC G i K x) (sx : G.A s.1 x = 1) (tx : G.A t.1 x = 1) : mid H s t = x := by
  haveI : Nonempty V := ⟨s.1⟩
  have q := Classical.epsilon_spec (p := fun x => EC G i K x ∧ G.A s.1 x = 1 ∧ G.A t.1 x = 1) ⟨x,e,sx,tx⟩
  exact meet H st q.2.1 q.2.2 sx tx

theorem cen_eq {a b c : Own H} {x : V} (ab : a ≠ b) (e : ZC G i K x) (ax : G.A a.1 x = 1) (bx : G.A b.1 x = 1) (cx : G.A c.1 x = 1) :
    cen H a b c = x := by
  haveI : Nonempty V := ⟨a.1⟩
  have q := Classical.epsilon_spec (p := fun x => ZC G i K x ∧ G.A a.1 x = 1 ∧ G.A b.1 x = 1 ∧ G.A c.1 x = 1) ⟨x,e,ax,bx,cx⟩
  exact meet H ab q.2.1 q.2.2.1 ax bx

theorem mid_swap (s t : Own H) : mid H s t = mid H t s := by
  unfold mid
  congr 1
  funext x
  exact propext ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

theorem frame3 {x : V} (z : ZC G i K x) : ∃ a b c : Own H, G.Triple x a.1 b.1 c.1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨p,_,_,t⟩ := H.geo.three x
  obtain ⟨u,m,t,iw,iu,im⟩ := H.frameZ z t.xa
  exact ⟨⟨p,site iw (rev t.xa) z.1⟩,⟨u,site iu (rev t.xb) z.1⟩,⟨m,site im (rev t.xc) z.1⟩,t,
    fun q => t.ab (congrArg Subtype.val q),fun q => t.ac (congrArg Subtype.val q),fun q => t.bc (congrArg Subtype.val q)⟩

/-- What a name says about its vertex. -/
inductive Say : Ob (Own H) → V → Prop
  | P {s : Own H} : (ty H s).isP = true → Say (.P s) (pv H s)
  | E {s t : Own H} {x : V} : s ≠ t → EC G i K x → G.A s.1 x = 1 → G.A t.1 x = 1 → Say (.E s t) x
  | Z {a b c : Own H} {x : V} : a ≠ b → a ≠ c → b ≠ c → ZC G i K x → G.A a.1 x = 1 → G.A b.1 x = 1 → G.A c.1 x = 1 → Say (.Z a b c) x

theorem say {o : Ob (Own H)} (f : Form (W := world H) (IZ H) o) : Say H o (nm H o) := by
  cases o with
  | P s => exact .P f
  | E s t =>
    obtain ⟨n,x,e,sx,tx⟩ := (relT H).mp f
    rw [show nm H (.E s t) = x from mid_eq H n e sx tx]
    exact .E n e sx tx
  | Z a b c =>
    obtain ⟨n,m,l,z,az,bz,cz⟩ := f
    rw [show nm H (.Z a b c) = z.1 from cen_eq H n z.2 az bz cz]
    exact .Z n m l z.2 az bz cz

theorem say_K {o : Ob (Own H)} {x : V} (f : Say H o x) : K x := by
  cases f with
  | P p => exact (isP_nor H p).k
  | E _ e _ _ => exact e.1
  | Z _ _ _ e _ _ _ => exact e.1

theorem say_site {o : Ob (Own H)} {x : V} (f : Say H o x) (s : Own H) (sx : G.A s.1 x = 1) : s ∈ o.sites := by
  cases f with
  | P p => exact List.mem_singleton.mpr (Subtype.ext (H.same (isP_nor H p) s.2.1 sx))
  | E n e a b =>
    have o := oth_spec H e a
    rcases o.2.2 s sx with q|q
    · simp [Ob.sites,q]
    · simp [Ob.sites,q,(o.2.2 _ b).resolve_left (Ne.symm n)]
  | Z n m l e a b c =>
    obtain ⟨p,q,r,t,_,_,_⟩ := frame3 H e
    have cs : ∀ u : Own H, G.A u.1 x = 1 → u = p ∨ u = q ∨ u = r := fun u ux =>
      (t.casesOf (rev ux)).imp Subtype.ext fun h => h.imp Subtype.ext Subtype.ext
    simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false]
    rcases cs _ a with rfl|rfl|rfl <;> rcases cs _ b with rfl|rfl|rfl <;> rcases cs _ c with rfl|rfl|rfl <;>
      first | exact absurd rfl n | exact absurd rfl m | exact absurd rfl l | (rcases cs s sx with rfl|rfl|rfl <;> simp)

theorem name {x : V} (k : K x) : ∃ o, Form (W := world H) (IZ H) o ∧ nm H o = x := by
  have p := palette H.val x
  have := H.core.sub x k
  have c : G.paint i x = 0 ∨ G.paint i x = 1 ∨ G.paint i x = 2 := by omega
  rcases c with c|c|c
  · obtain ⟨a,b,c',t,n,m,l⟩ := frame3 H (x := x) ⟨k,c⟩
    exact ⟨.Z a b c',⟨n,m,l,⟨x,k,c⟩,rev t.xa,rev t.xb,rev t.xc⟩,cen_eq H n ⟨k,c⟩ (rev t.xa) (rev t.xb) (rev t.xc)⟩
  · obtain ⟨f,s,t,tr,_,n⟩ := ends H (x := x) ⟨k,c⟩
    exact ⟨.E s t,(relT H).mpr ⟨n,x,⟨k,c⟩,rev tr.xb,rev tr.xc⟩,mid_eq H n ⟨k,c⟩ (rev tr.xb) (rev tr.xc)⟩
  · obtain ⟨s,_,ps,e⟩ := owner H (v := x) ⟨k,c⟩
    exact ⟨.P s,ps,e⟩

theorem noNon {x a : V} (z : ZC G i K x) (xa : G.A x a = 1) : i a = 1 := by
  obtain ⟨_,_,_,b,_,_⟩ := H.frameZ z xa
  exact b

/-- A nonwhite vertex between a `P`-vertex and another nonwhite vertex is a `P`-vertex of the set. -/
theorem between {s : Own H} (p : (ty H s).isP = true) {a y : V} (ia : i a = 0) (xa : G.A (pv H s) a = 1) (ya : G.A y a = 1)
    (iy : i y = 0) (ne : pv H s ≠ y) : ∃ u : Own H, (ty H u).isP = true ∧ pv H u = a := by
  have n := isP_nor H p
  have k := H.pKeep ⟨n.k,n.p⟩ xa ia
  obtain ⟨g,t⟩ := two H.geo (rev xa) (rev ya) ne
  have := palette H.val a
  have := t.eval (F i)
  have := fnn H.val g
  have := pvi H p
  obtain ⟨u,_,pu,e⟩ := owner H (v := a) ⟨k,by unfold F at *; omega⟩
  exact ⟨u,pu,e⟩

theorem linkP {s : Own H} {o : Ob (Own H)} {y : V} (p : (ty H s).isP = true) (f : Say H o y) (ne : pv H s ≠ y) (l : Lk (G := G) (i := i) (pv H s) y) :
    Link (mates H) (.P s) o := by
  cases f with
  | P p' =>
    rcases l with l|⟨a,ia,xa,ya⟩
    · exact .inl ((relF H).mpr ⟨p,p',l⟩)
    · obtain ⟨u,pu,rfl⟩ := between H p ia xa ya (pvi H p') ne
      exact .inr ⟨u,(relF H).mpr ⟨p,pu,xa⟩,(relF H).mpr ⟨pu,p',rev ya⟩⟩
  | E n e sx tx =>
    rcases l with l|⟨a,ia,xa,ya⟩
    · exact .inl ⟨p,n,_,e,l,sx,tx⟩
    · obtain ⟨u,pu,rfl⟩ := between H p ia xa ya (ei H e) ne
      exact .inr ⟨u,(relF H).mpr ⟨p,pu,xa⟩,pu,n,_,e,rev ya,sx,tx⟩
  | Z _ _ _ e _ _ _ =>
    rcases l with l|⟨a,ia,xa,ya⟩
    · have := noNon H e (rev l); have := pvi H p; omega
    · have := noNon H e ya; omega

theorem link {o o' : Ob (Own H)} {x y : V} (f : Say H o x) (f' : Say H o' y) (ne : x ≠ y) (l : Lk (G := G) (i := i) x y) :
    Link (mates H) o o' ∨ Link (mates H) o' o := by
  cases f with
  | P p => exact .inl (linkP H p f' ne l)
  | E n e sx tx =>
    cases f' with
    | P p => exact .inr (linkP H p (.E n e sx tx) ne.symm (lkS H l))
    | E n' e' sx' tx' => exact .inl ⟨n,n',_,_,e,e',ne,l,sx,tx,sx',tx'⟩
    | Z _ _ _ e' _ _ _ =>
      rcases l with l|⟨a,ia,xa,ya⟩
      · have := noNon H e' (rev l); have := ei H e; omega
      · have := noNon H e' ya; omega
  | Z _ _ _ e _ _ _ =>
    rcases l with l|⟨a,ia,xa,ya⟩
    · have := noNon H e l; have := H.core.sub y (say_K H f'); omega
    · have := noNon H e xa; omega

theorem kills (R : List (Ob (Own H))) (ne : R ≠ []) (fm : ∀ o ∈ R, Form (W := world H) (IZ H) o)
    (col : ∀ L : Ob (Own H) → Finset (Fin 5),
      (∀ o ∈ R, ∀ N : List V, (∀ x, Lists.Edge G K (nm H o) x → x ∈ R.map (nm H) ∨ x ∈ N) → 5 ≤ (L o).card + N.length) →
      ∃ f : Ob (Own H) → Fin 5, ∀ o ∈ R, f o ∈ L o ∧ ∀ o' ∈ R, Lists.Edge G K (nm H o) (nm H o') → f o ≠ f o') : False := by
  obtain ⟨o0,R',rfl⟩ := List.exists_cons_of_ne_nil ne
  generalize hR : o0 :: R' = R at *
  have m0 : o0 ∈ R := by rw [← hR]; exact List.mem_cons_self
  obtain ⟨f,hf⟩ := H.crit.rest (t := R.map (nm H)) (say_K H (say H (fm o0 m0))) (List.mem_map_of_mem m0)
  let L : Ob (Own H) → Finset (Fin 5) := fun o => Finset.univ.filter fun a => Lists.Free G K (R.map (nm H)) f (nm H o) a
  obtain ⟨F,hF⟩ := col L (by
    intro o mo N hN
    have cov : (Finset.univ : Finset (Fin 5)) ⊆ L o ∪ (N.map f).toFinset := by
      intro a _
      rw [Finset.mem_union]
      by_cases q : Lists.Free G K (R.map (nm H)) f (nm H o) a
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)
      · right
        unfold Lists.Free at q
        push Not at q
        obtain ⟨y,⟨e,ny⟩,rfl⟩ := q
        rw [List.mem_toFinset]
        exact List.mem_map_of_mem ((hN y e).resolve_left ny)
    have c1 := Finset.card_le_card cov
    have c2 := Finset.card_union_le (L o) (N.map f).toFinset
    have c3 := List.toFinset_card_le (N.map f)
    rw [List.length_map] at c3
    rw [Finset.card_univ,Fintype.card_fin] at c1
    omega)
  have ch : ∀ x : V, ∃ o, x ∈ R.map (nm H) → o ∈ R ∧ nm H o = x := by
    intro x
    by_cases m : x ∈ R.map (nm H)
    · obtain ⟨o,mo,e⟩ := List.mem_map.mp m; exact ⟨o,fun _ => ⟨mo,e⟩⟩
    · exact ⟨o0,fun h => absurd h m⟩
  choose c hc using ch
  refine Lists.extend H.crit hf (fun x => F (c x)) (fun u mu => ?_) (fun u mu v mv e => ?_)
  · have q := hc u mu
    have := (Finset.mem_filter.mp (hF _ q.1).1).2
    rwa [q.2] at this
  · have q := hc u mu; have q' := hc v mv
    exact (hF _ q.1).2 _ q'.1 (by rw [q.2,q'.2]; exact e)

/-- The other two vertices at a `C`-owner. -/
theorem atC {s : Own H} (c : ty H s = .C) {z : V} (zz : ZC G i K z) (sz : G.A s.1 z = 1) :
    ∃ a b, G.Triple s.1 z a b ∧ G.paint i a = 0 ∧ G.paint i b = 0 := by
  obtain ⟨p,q,t,k⟩ := spec H s
  rw [c] at k
  cases k with
  | C za zb zc =>
    obtain ⟨a,b,t'⟩ := first H.geo sz
    have f : ∀ y, G.A s.1 y = 1 → G.paint i y = 0 := by
      intro y sy
      rcases t.casesOf sy with q|q|q <;> rw [q]
      exacts [za.2,zb.2,zc.2]
    exact ⟨a,b,t',f a t'.xb,f b t'.xc⟩

/-- An owner of a `Z` and two `E`s has type `A`. -/
theorem isA {s : Own H} {z a b : V} (zz : ZC G i K z) (t : G.Triple s.1 z a b) (ea : G.paint i a = 1) (eb : G.paint i b = 1) : ty H s = .A := by
  have q := sums H s
  have ea : EC G i K a := ⟨H.all s.2 t.xb,ea⟩
  have eb : EC G i K b := ⟨H.all s.2 t.xc,eb⟩
  rw [t.eval,t.eval] at q
  have h1 : ind (EC G i K) z = 0 := ind_false fun e => by have := e.2; have := zz.2; omega
  rw [h1,ind_true ea,ind_true eb,ind_true zz] at q
  have q1 := q.1; have q2 := q.2.1
  revert q1 q2
  generalize ty H s = y
  have nn := ib (ZC G i K) a; have nn' := ib (ZC G i K) b
  intro q1 q2
  cases y <;> simp only [Ty.e,Ty.z] at q1 q2 <;> first | rfl | (exfalso; omega)

theorem zlist (s : Own H) : ∃ l : List (Zv H), l.Nodup ∧ l.length = (ty H s).z ∧ ∀ z, z ∈ l ↔ IZ H z s := by
  obtain ⟨l,ln,ll,lm⟩ := listOf H (ZC G i K) s.1
  refine ⟨l.attach.map (β := Zv H) fun x => (⟨x.1,((lm _).mp x.2).1⟩ : Zv H),
    List.Nodup.map_on (fun x _ y _ e => Subtype.ext (by exact Subtype.mk.inj e)) (List.nodup_attach.mpr ln),?_,fun z => ?_⟩
  · have := (sums H s).2.1
    rw [← ll] at this
    exact (List.length_map ..).trans (List.length_attach.trans (by exact_mod_cast this))
  · refine List.mem_map.trans ?_
    constructor
    · rintro ⟨x,_,rfl⟩; exact ((lm _).mp x.2).2
    · intro h; exact ⟨⟨z.1,(lm _).mpr ⟨z.2,h⟩⟩,List.mem_attach _ _,rfl⟩

/-- The owners in a name are adjacent to its vertex. -/
theorem site_say {o : Ob (Own H)} {x : V} (f : Say H o x) (s : Own H) (m : s ∈ o.sites) : G.A s.1 x = 1 := by
  cases f with
  | P p => obtain rfl := List.mem_singleton.mp m; exact (isP_nor H p).own
  | E n e a b =>
    simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl <;> assumption
  | Z _ _ _ _ a b c =>
    simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl|rfl <;> assumption

/-- Linked names stand for vertices at distance at most two. -/
theorem link_near {o o' : Ob (Own H)} {x y : V} (f : Say H o x) (f' : Say H o' y) (l : Link (mates H) o o') :
    G.A x y = 1 ∨ ∃ a, G.A x a = 1 ∧ G.A y a = 1 := by
  cases f with
  | P p =>
    cases f' with
    | P p' =>
      rcases l with l|⟨u,l1,l2⟩
      · exact .inl ((relF H).mp l).2.2
      · exact .inr ⟨pv H u,((relF H).mp l1).2.2,rev ((relF H).mp l2).2.2⟩
    | E n e sx tx =>
      rcases l with ⟨_,_,z,ez,uz,sz,tz⟩|⟨u,l1,_,_,z,ez,uz,sz,tz⟩
      · obtain rfl := meet H n sx tx sz tz
        exact .inl uz
      · obtain rfl := meet H n sx tx sz tz
        exact .inr ⟨pv H u,((relF H).mp l1).2.2,rev uz⟩
    | Z _ _ _ _ _ _ _ => exact l.elim
  | E n e sx tx =>
    cases f' with
    | P _ => exact l.elim
    | Z _ _ _ _ _ _ _ => exact l.elim
    | E n' e' sx' tx' =>
      obtain ⟨_,_,x',y',_,_,_,lk,a,b,c,d⟩ := l
      obtain rfl := meet H n sx tx a b
      obtain rfl := meet H n' sx' tx' c d
      exact lk.imp id fun ⟨f,_,q⟩ => ⟨f,q⟩
  | Z _ _ _ _ _ _ _ => cases o' <;> exact l.elim

theorem degree {x : V} (k : K x) : ∃ N : List V, (∀ y, Lists.Edge G K x y → y ∈ N) ∧ (N.length : Int) = deg G K x := by
  refine ⟨G.vs.filter fun y => decide (K y ∧ near G x y),fun y e => List.mem_filter.mpr ⟨inVs G y,decide_eq_true ⟨e.2.1,e.2.2⟩⟩,?_⟩
  rw [length_filter]
  unfold deg
  congr 1
  funext y
  by_cases a : K y <;> by_cases b : near G x y <;> simp [bit,ind,a,b]

theorem deg_low {o : Ob (Own H)} {x : V} (f : Say H o x) (l : Search.Low (mates H) o) : deg G K x ≤ 5 := by
  have kx := say_K H f
  have B := balance H.core kx
  have h1 := nNN H.geo (ob i K) x
  have h2 := vnn (K := K) H.core (fun y => inn H.val y) x
  have h3 := vnn (K := K) H.core (fnn H.val) x
  have h4 := ovnn G (ib K) x
  have h5 := bn H.geo i x
  suffices 1 ≤ G.b i x ∨ 1 ≤ G.N (outside i K) x by omega
  have eb : ∀ {y}, G.A x y = 1 → G.paint i y = 1 → 1 ≤ G.b i x := by
    intro y a e
    have q := nLower H.geo (f := E (G.paint i)) (fun _ => bnn _) a
    change _ ≤ G.b i x at q
    simpa [E,bit,e] using q
  cases f with
  | @P s p =>
    left
    have tl : ty H s = .T ∨ ty H s = .L := by
      have l : ty H s ≠ .X := l
      revert p l
      generalize ty H s = y
      cases y <;> simp [Ty.isP]
    obtain ⟨a,b,_,_,z,ez,uz,_⟩ := (mates H).ex s tl
    exact eb uz ez.2
  | @E s t _ st e sx tx =>
    have l : ∀ u, ¬ MP H u s t := l
    obtain ⟨g,w,u,tr,jg,_,_⟩ := H.frameE e
    have pg := palette H.val g
    have cnt : 1 ≤ G.N (F i) g := by
      have := nLower H.geo (f := F i) (fnn H.val) (rev tr.xa)
      have := ei H e
      unfold F at *; omega
    by_cases kg : K g
    · left
      by_cases f1 : G.paint i g = 1
      · exact eb tr.xa f1
      · obtain ⟨u,_,pu,eu⟩ := owner H (v := g) ⟨kg,by omega⟩
        exact absurd ⟨pu,st,x,e,by rw [eu]; exact rev tr.xa,sx,tx⟩ (l u)
    · right
      have := nLower H.geo (ob i K) tr.xa
      simpa [outside,bit,kg,jg] using this
  | Z _ _ _ _ _ _ _ => exact l.elim

noncomputable def named : Search.Colors (mates H) where
  Z := Zv H
  I := IZ H
  cnt := zlist H
  tri z := by
    obtain ⟨a,b,c,t,n,m,l⟩ := frame3 H z.2
    refine ⟨a,b,c,n,m,l,fun s => ⟨fun h => (t.casesOf (rev h)).imp Subtype.ext fun h => h.imp Subtype.ext Subtype.ext,?_⟩⟩
    rintro (rfl|rfl|rfl)
    exacts [rev t.xa,rev t.xb,rev t.xc]
  two z z' s t a b c d n := Subtype.ext (meet H n a b c d)
  noE z s t a b h := by
    obtain ⟨n,x,e,sx,tx⟩ := (relT H).mp h
    have := meet H n a b sx tx
    have := e.2; have := z.2.2; simp_all
  oneC z s t a b c d := by
    obtain ⟨p,q,t1,h1,h2⟩ := atC H c z.2 a
    obtain ⟨p',q',t2,h3,h4⟩ := atC H d z.2 b
    exact Subtype.ext (H.oneC z.2 s.2.1 t.2.1 t1 t2 h1 h2 h3 h4)
  withC z s a c := by
    obtain ⟨p,q,t1,h1,h2⟩ := atC H c z.2 a
    obtain ⟨u,m,t,iw,iu,im⟩ := H.frameZ z.2 (rev a)
    let u' : Own H := ⟨u,site iu (rev t.xb) z.2.1⟩
    let m' : Own H := ⟨m,site im (rev t.xc) z.2.1⟩
    by_cases ua : ty H u' = .A
    · exact ⟨u',rev t.xb,.inl ua⟩
    by_cases ma : ty H m' = .A
    · exact ⟨m',rev t.xc,.inl ma⟩
    obtain ⟨x1,x2,tu⟩ := first H.geo (rev t.xb)
    obtain ⟨y1,y2,tm⟩ := first H.geo (rev t.xc)
    obtain ⟨v,_,_,n,tv,_⟩ := H.withC z.2 t iw iu im t1 h1 h2 tu tm (H.all u'.2 tu.xb) (H.all u'.2 tu.xc) (H.all m'.2 tm.xb) (H.all m'.2 tm.xc)
      (fun q => ua (isA H (s := u') z.2 tu q.1 q.2)) (fun q => ma (isA H (s := m') z.2 tm q.1 q.2))
    have np := nor_isP H (s := u') n
    exact ⟨u',rev t.xb,.inr ((class_ H u').1.mpr ⟨np.1,by rw [np.2]; exact tv⟩)⟩
  V := V
  v := nm H
  adj := Lists.Edge G K
  irr _ e := e.2.2.1 rfl
  inj o o' f f' e s m := say_site H (say H f') s (by rw [← e]; exact site_say H (say H f) s m)
  adjOf o o' f f' ne h := by
    have a := say H f; have b := say H f'
    refine ⟨say_K H a,say_K H b,ne,?_⟩
    rcases h with ⟨s,h1,h2⟩|h|h
    · exact .inr ⟨s.1,rev (site_say H a s h1),rev (site_say H b s h2)⟩
    · exact link_near H a b h
    · rcases link_near H b a h with q|⟨w,q1,q2⟩
      · exact .inl (rev q)
      · exact .inr ⟨w,q2,q1⟩
  deg o f := by
    have a := say H f
    obtain ⟨N,n1,n2⟩ := degree H (say_K H a)
    have B := balance H.core (say_K H a)
    have h1 := nNN H.geo (ob i K) (nm H o)
    have h2 := vnn (K := K) H.core (fun y => inn H.val y) (nm H o)
    have h3 := vnn (K := K) H.core (fnn H.val) (nm H o)
    have h4 := ovnn G (ib K) (nm H o)
    have h5 := bn H.geo i (nm H o)
    exact ⟨N,n1,by omega,fun l => by have := deg_low H a l; omega⟩
  near o o' f f' e := by
    have s := say H f; have s' := say H f'
    obtain ⟨k,k',ne,l⟩ := e
    by_cases w : ∃ w, i w = 1 ∧ G.A (nm H o) w = 1 ∧ G.A (nm H o') w = 1
    · obtain ⟨w,iw,a,b⟩ := w
      let t : Own H := ⟨w,site iw (rev a) k⟩
      exact .inl ⟨t,say_site H s t (rev a),say_site H s' t (rev b)⟩
    · right
      refine link H s s' ne ?_
      rcases l with l|⟨a,xa,ya⟩
      · exact .inl l
      · exact .inr ⟨a,by have := flags H.val a; by_contra q; exact w ⟨a,by omega,xa,ya⟩,xa,ya⟩
  kill := kills H

/-- A checked search refutes every exactly counted critical set whose types it reads. -/
theorem refute (ne : Nonempty (Own H)) {D : List Search.St} (h : Search.starts (num H) D = true)
    (hD : ∀ d ∈ D, ∀ φ, Search.Ready (named H) d φ → False) : False :=
  Search.refuted (named H) ne h hD

end SubcubicPacking.Crit
