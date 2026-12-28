-- The lemmas of the paper in the paper's own terms, from the theorems of the other files.
import SubcubicPacking.Main

/-!
Vertices are white (`i x = 1`) or not (`i x = 0`), and the white vertices form the set `I`.
`G.paint i x` is `0`, `1` or `2` at a vertex of type `Z`, `E` or `P`: its degree in `F = G - I`.
`G.nP i x` is the number of neighbors of type `P`, `G.b i x` the number of type `E`, `G.r i x = G.nP i x`.
`near G x y` says that `x` and `y` are adjacent in the square, `deg G K x` is the degree in `H[K]`,
and `G.Clear x` says that `x` is on no triangle.
-/

namespace SubcubicPacking.Paper
open Classical
set_option linter.all false
set_option autoImplicit false

section Cores
open Exchange Exchange.Graph Deficits
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop}
variable {v w u x y z a b c h : V}

/-! ### The setting of Section 3 -/

/-- `G` is cubic without 4-cycles, `i` marks a maximal independent set, chosen by (i), (ii) and (iii). -/
structure Setting (G : Exchange.Graph V) (i : V → Int) : Prop where
  geo : G.Geometry
  val : G.Valid i
  opt : G.Optimal i

/-- A minimal counterexample has such a set. -/
theorem setting_exists [Fintype V] {Γ : SimpleGraph V} (l : Least Γ) : ∃ i, Setting l.X i := by
  obtain ⟨i,a,b⟩ := existsOptimal l.geo
  exact ⟨i,l.geo,a,b⟩

/-- A core: nonwhite vertices with at least five neighbors in `H[K]` each. -/
structure IsCore (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) : Prop extends Setting G i where
  sub : ∀ x, K x → i x = 0
  five : ∀ x, K x → 5 ≤ deg G K x

theorem IsCore.core (C : IsCore G i K) : Core G i K := ⟨C.geo,C.val,leading C.opt,C.sub,C.five⟩

/-- Lemma 3(a). -/
theorem basic_a (S : Setting G i) (ix : i x = 0) :
    deg G (fun y => i y = 0) x ≤ 6 - G.b i x ∧
    (G.Clear x → deg G (fun y => i y = 0) x = 6 - G.b i x) ∧
    (¬ G.Clear x → deg G (fun y => i y = 0) x ≤ 5 - G.b i x) := by
  obtain ⟨e,c⟩ := degreeF S.geo S.val ix
  have n := ovnn G (fnn S.val) x
  refine ⟨by omega,c,fun nc => ?_⟩
  obtain ⟨y,z,xy,xz,yz⟩ := triWitness nc
  have o : 1 ≤ ov G (F i) x := by
    rcases flags S.val y with iy|iy
    · rcases flags S.val z with iz|iz
      · have := triangleF S.geo S.val xy xz yz iy iz; omega
      · exact whiteLoss S.geo S.val iz (rev xz) (rev yz) xy
    · exact whiteLoss S.geo S.val iy (rev xy) yz xz
  omega

/-- Lemma 3(b), for every maximal independent set `j` that agrees with `i` in (i) and (ii). -/
theorem basic_b (C : Setting G i) {j : V → Int} (val : G.Valid j)
    (one : endpoints G (G.paint j) = endpoints G (G.paint i)) (two : S G.vs j = S G.vs i)
    (jw : j w = 1) (cw : G.Clear w) :
    ((G.r j w = 1 ∨ G.r j w = 2) → G.D j w ≤ G.b j w) ∧ (G.r j w = 3 → G.D j w ≤ 2) := by
  have lead : G.Leading j := fun k vk => by
    have := leading C.opt k vk
    rw [one,two]; exact this
  exact ⟨fun p => (ownerBound (makeStar C.geo val jw cw (by omega)) lead).1 (by omega),
    fun p => (ownerBound (makeStar C.geo val jw cw (by omega)) lead).2 p⟩

/-- `D` is the sum over the `P`-neighbors of their numbers of `P`-neighbors. -/
theorem D_eq (t : G.Triple w a b c) : G.D i w = (if G.paint i a = 2 then G.nP i a else 0) +
    (if G.paint i b = 2 then G.nP i b else 0) + (if G.paint i c = 2 then G.nP i c else 0) := by
  rw [dTriple t]
  simp only [P,bit]
  split_ifs <;> simp

namespace IsCore
variable (C : IsCore G i K)
include C

/-- Lemma 4(a). -/
theorem core_a : (∀ x, K x → G.paint i x = 2 → G.nP i x ≠ 0) ∧
    ∀ x, K x → G.paint i x = 2 → G.nP i x = 1 → G.Clear x ∧ ∀ y, i y = 0 → near G x y → K y := by
  refine ⟨fun x k p => by have := (pCore C.core k p).2.1; omega,fun x k p t => ⟨?_,tKeep C.core k p t⟩⟩
  by_contra n
  have := (jType C.core ⟨k,n⟩).2.1
  omega

theorem pClear (k : K x) (p : G.paint i x = 2) (iw : i w = 1) (wx : G.A w x = 1) (cw : G.Clear w) : G.Clear x := by
  by_contra nc
  obtain ⟨u,y,iu,ux,uy,xy⟩ := oriented C.core ⟨k,nc⟩
  have := ownUnique C.geo C.val p iw iu wx ux
  subst u
  have := cw x y wx uy
  omega

/-- The other two vertices at the owner of a normal vertex. -/
theorem slots (k : K x) (p : G.paint i x = 2) (cx : G.Clear x) (iw : i w = 1) (t : G.Triple w x a b) :
    (G.paint i a = 0 ∨ G.paint i a = 1) ∧ (G.paint i b = 0 ∨ G.paint i b = 1) ∧
    G.b i w = G.paint i a + G.paint i b ∧ G.nP i x ≤ G.b i w := by
  have f := normal C.core k p cx iw t.xa
  have c := whiteLeaf C.geo C.val iw t.xb
  have d := whiteLeaf C.geo C.val iw t.xc
  have r1 := f.2.1
  have le := f.2.2.2.1
  unfold Exchange.Graph.r at r1
  unfold Exchange.Graph.b at le ⊢
  rw [t.eval] at r1 le ⊢
  simp only [P,E,bit,p] at r1 le ⊢
  split_ifs at r1 <;> split_ifs at le ⊢ <;> omega

/-- Lemma 4(b): `x` is a `P` in `K` with owner `w`, whose other neighbors are `a` and `b`. -/
theorem core_b (k : K x) (p : G.paint i x = 2) (iw : i w = 1) (cw : G.Clear w) (t : G.Triple w x a b) :
    (G.paint i a ≠ 2 ∧ G.paint i b ≠ 2) ∧ (G.nP i x = 2 → G.paint i a = 1 ∧ G.paint i b = 1) ∧
    (G.nP i x = 1 → G.paint i a = 1 ∨ G.paint i b = 1) := by
  have s := C.slots k p (C.pClear k p iw t.xa cw) iw t
  omega

/-- Lemma 4(c). -/
theorem core_c (iw : i w = 1) (nc : ¬ G.Clear w) (wx : G.A w x = 1) (k : K x) :
    ∃ a b v, G.Triple w a b v ∧ (K a ∧ K b ∧ K v) ∧ G.A a b = 1 ∧ (G.paint i a = 2 ∧ G.nP i a = 2) ∧
      (G.paint i b = 2 ∧ G.nP i b = 2) ∧ G.paint i v = 1 ∧
      (∀ y, i y = 0 → G.A a y = 1 → y ≠ b → K y ∧ G.paint i y = 2) ∧
      (∀ y, i y = 0 → G.A b y = 1 → y ≠ a → K y ∧ G.paint i y = 2) := by
  obtain ⟨a,b,v,t,ab,ja,jb,kv,ev⟩ := exceptional C.core ⟨iw,nc,x,wx,k⟩
  have side : ∀ {a b}, K a → G.Triple w a b v → G.A a b = 1 → ∀ y, i y = 0 → G.A a y = 1 → y ≠ b → K y ∧ G.paint i y = 2 := by
    intro a b ka t ab y iy ay ne
    obtain ⟨_,_,_,_,z,q,kz,pz⟩ := triOwner C.core ka iw t ab
    rcases q.casesOf ay with e|e|e
    · subst e; omega
    · exact absurd e ne
    · exact e ▸ ⟨kz,pz⟩
  have pa := jType C.core ja; have pb := jType C.core jb
  exact ⟨a,b,v,t,⟨ja.1,jb.1,kv⟩,ab,⟨pa.1,pa.2.1⟩,⟨pb.1,pb.2.1⟩,ev,side ja.1 t ab,
    side jb.1 (Deficits.rotate (Deficits.rotate (Deficits.flip t))) (rev ab)⟩

end IsCore

end Cores

section Exchanges
open Exchange Exchange.Graph Deficits
open Crit (Nor Exch)
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop}
variable {v w u x y z a b c h : V}

/-! ### Section 4

`Nor G i K v w` says that `v` is normal with owner `w`: a `P` in `K` on no triangle and its white neighbor.
`tight G i K v`, `loose G i K v` and `XC G i K v` say that `v` is a tight `T`, a loose `T` and a normal `X` in `K`,
and `Exch G i K v` that it is exchangeable. `J G K x` says that `x` is in `K` and on a triangle, so that a `P` with
`J G K x` is exceptional. `mixed G i K w` says that the white vertex `w` has neighbors both in `K` and outside `K`. -/

/-- A white vertex whose three neighbors are in `K` and have the types with these degrees in `F`. -/
def Owner (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) (p q r : Int) : Prop :=
  i w = 1 ∧ ∃ a b c, G.Triple w a b c ∧ K a ∧ K b ∧ K c ∧ G.paint i a = p ∧ G.paint i b = q ∧ G.paint i c = r

/-- The owners of types `EEE`, `EEZ`, `EZZ` and `ZZZ`. -/
abbrev EEE (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Prop := Owner G i K w 1 1 1
abbrev EEZ (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Prop := Owner G i K w 1 1 0
abbrev EZZ (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Prop := Owner G i K w 1 0 0
abbrev ZZZ (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (w : V) : Prop := Owner G i K w 0 0 0

/-- The mate of the `E` `x` is a `P`. -/
def MateP (G : Exchange.Graph V) (i : V → Int) (x : V) : Prop := ∃ m, G.A x m = 1 ∧ G.paint i m = 2

theorem mateP_iff (S : Setting G i) (e : G.paint i x = 1) : MateP G i x ↔ G.nP i x = 1 := by
  have c := pCapacity S.geo S.val x (by omega)
  have nn := nonneg S.geo i x
  constructor
  · rintro ⟨m,xm,pm⟩
    have := nLower S.geo (f := P (G.paint i)) (fun _ => bnn _) xm
    change _ ≤ G.nP i x at this
    simp [P,bit,pm] at this
    omega
  · intro n
    by_contra q
    unfold MateP at q
    push Not at q
    obtain ⟨a,b,c,t⟩ := S.geo.three x
    unfold nP at n
    rw [t.eval] at n
    simp [P,bit,q a t.xa,q b t.xb,q c t.xc] at n

/-- An `E` is bad if its mate is a `T` in `K`. -/
abbrev Bad (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (x : V) : Prop := Lists.Bad G i K x
/-- An `E` is good if it is not bad. -/
def Good (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (x : V) : Prop := G.paint i x = 1 ∧ ¬ Bad G i K x

theorem Owner.at_ {p q r : Int} (o : Owner G i K w p q r) (wx : G.A w x = 1) :
    ∃ a b, G.Triple w x a b ∧ K x ∧ K a ∧ K b ∧
      ((G.paint i x = p ∧ G.paint i a = q ∧ G.paint i b = r) ∨ (G.paint i x = q ∧ G.paint i a = r ∧ G.paint i b = p) ∨
       (G.paint i x = r ∧ G.paint i a = p ∧ G.paint i b = q)) := by
  obtain ⟨_,a,b,c,t,ka,kb,kc,pa,pb,pc⟩ := o
  rcases t.casesOf wx with e|e|e <;> subst e
  · exact ⟨b,c,t,ka,kb,kc,.inl ⟨pa,pb,pc⟩⟩
  · exact ⟨c,a,rotate t,kb,kc,ka,.inr (.inl ⟨pb,pc,pa⟩)⟩
  · exact ⟨a,b,rotate (rotate t),kc,ka,kb,.inr (.inr ⟨pc,pa,pb⟩)⟩

namespace IsCore
variable (C : IsCore G i K)
include C

/-- No owner of a `Z` is on a triangle, if it has a neighbor in `K`. -/
theorem zClear (iw : i w = 1) (wx : G.A w x = 1) (k : K x) (wy : G.A w y = 1) (zy : G.paint i y = 0) : G.Clear w := by
  by_contra nc
  obtain ⟨a,b,v,t,_,_,pa,pb,pv,_⟩ := C.core_c iw nc wx k
  rcases t.casesOf wy with e|e|e <;> subst y <;> omega

theorem facts (n : Nor G i K v w) : G.Clear w ∧ G.r i w = 1 ∧ G.D i w = G.nP i v ∧
    G.nP i v ≤ G.b i w ∧ G.b i w ≤ 2 ∧ G.c i w = 2 - G.b i w :=
  normal C.core n.k n.p n.clear n.white n.own

theorem same (n : Nor G i K v w) (iu : i u = 1) (uv : G.A u v = 1) : u = w :=
  ownUnique C.geo C.val n.p iu n.white uv n.own
theorem tight_b (t : tight G i K v) (n : Nor G i K v w) : G.b i w = 1 := by
  obtain ⟨_,u,iu,uv,b⟩ := t
  rwa [C.same n iu uv] at b
theorem loose_b (t : loose G i K v) (n : Nor G i K v w) : G.b i w = 2 := by
  obtain ⟨_,u,iu,uv,b⟩ := t
  rwa [C.same n iu uv] at b

theorem ex (e : Exch G i K v) (n : Nor G i K v w) : G.Ex i w v := by
  obtain ⟨a,b,t⟩ := first C.geo n.own
  refine (fromNormal C.geo C.val C.opt n.white t n.p (pCore C.core n.k n.p).2.1
    (missM C.core n.k n.p n.white t) (C.facts n).1 n.clear ?_).1
  rcases e with x | t
  · exact .inl x.2.1
  · exact .inr (C.tight_b t n)

/-- A normal vertex is a normal `X`, a tight `T` or a loose `T`, by the number of its targets. -/
theorem split (n : Nor G i K v w) :
    (XC G i K v ∧ G.nP i v = 2 ∧ G.b i w = 2) ∨ (tight G i K v ∧ G.nP i v = 1 ∧ G.b i w = 1) ∨
    (loose G i K v ∧ G.nP i v = 1 ∧ G.b i w = 2) := by
  have q := pCore C.core n.k n.p
  have f := C.facts n
  by_cases two : G.nP i v = 2
  · exact .inl ⟨⟨⟨n.k,n.p⟩,two,n.clear⟩,two,by omega⟩
  · have t : TC G i K v := ⟨⟨n.k,n.p⟩,by omega⟩
    by_cases o : G.b i w = 1
    · exact .inr (.inl ⟨⟨t,w,n.white,n.own,o⟩,t.2,o⟩)
    · exact .inr (.inr ⟨⟨t,w,n.white,n.own,by omega⟩,t.2,by omega⟩)

theorem zeros (o : G.Triple w x a b) (iw : i w = 1) (k : K x) (za : G.paint i a = 0) (zb : G.paint i b = 0) :
    Inactive.Zeros G i x w := ⟨iw,C.zClear iw o.xa k o.xb za,a,b,o,za,zb⟩

/-- Lemma 5(a): `h` is the `E` at `w`, and `u` is its other owner. -/
theorem inactive_a (o : EZZ G i K w) (wh : G.A w h = 1) (eh : G.paint i h = 1) (iu : i u = 1) (uh : G.A u h = 1) (wu : w ≠ u) :
    (¬ EZZ G i K u ∧ ¬ ∃ v, Nor G i K v u ∧ Exch G i K v) ∧
    (MateP G i h → ¬ EEZ G i K u ∧ ¬ ∃ v, Nor G i K v u ∧ loose G i K v) := by
  obtain ⟨a,b,t,kh,ka,kb,q⟩ := o.at_ wh
  have za : G.paint i a = 0 ∧ G.paint i b = 0 := by omega
  have zs := C.zeros t o.1 kh za.1 za.2
  have B := fun {c d} (t' : G.Triple u h c d) (cu : G.Clear u) => Inactive.B_exclusions C.geo C.val (leading C.opt) eh zs iu wu cu t'
  have own : ∀ {v}, Nor G i K v u → ∃ s, G.Triple u h v s := by
    intro v n
    have hv : h ≠ v := by rintro rfl; have := n.p; omega
    exact two C.geo uh n.own hv
  refine ⟨⟨fun o' => ?_,?_⟩,fun m => ⟨fun o' => ?_,?_⟩⟩
  · obtain ⟨c,d,t',_,kc,kd,q'⟩ := o'.at_ uh
    exact (B t' (C.zClear iu uh kh t'.xb (by omega))).1 ⟨by omega,by omega⟩
  · rintro ⟨v,n,e⟩
    obtain ⟨s,t'⟩ := own n
    have B := B t' (C.facts n).1
    have sl := C.slots n.k n.p n.clear n.white (rotate t')
    rcases e with e|e
    · have := e.2.1; exact B.2.2.1 ⟨n.p,e.2.1,by omega⟩
    · have := C.tight_b e n; exact B.2.1 ⟨n.p,e.1.2,by omega⟩
  · obtain ⟨c,d,t',_,kc,kd,q'⟩ := o'.at_ uh
    have np := (mateP_iff C.toSetting eh).mp m
    have q2 : (G.paint i c = 0 ∧ G.paint i d = 1) ∨ (G.paint i d = 0 ∧ G.paint i c = 1) := by omega
    rcases q2 with q2|q2
    · exact ((B t' (C.zClear iu uh kh t'.xb q2.1)).2.2.2 np).1 q2
    · exact ((B (Deficits.flip t') (C.zClear iu uh kh t'.xc q2.1)).2.2.2 np).1 q2
  · rintro ⟨v,n,l⟩
    obtain ⟨s,t'⟩ := own n
    have np := (mateP_iff C.toSetting eh).mp m
    have sl := C.slots n.k n.p n.clear n.white (rotate t')
    have := C.loose_b l n
    exact ((B t' (C.facts n).1).2.2.2 np).2 ⟨n.p,l.1.2,by omega⟩

/-- Lemma 5(b). -/
theorem inactive_b (k : K x) (zx : G.paint i x = 0) (ow : ZZZ G i K w) (ou : ZZZ G i K u) (wx : G.A w x = 1) (ux : G.A u x = 1) :
    w = u := by
  obtain ⟨a,b,t,_,_,_,q⟩ := ow.at_ wx
  obtain ⟨c,d,t',_,_,_,q'⟩ := ou.at_ ux
  have own : ∀ q, G.A x q = 1 → i q = 1 := fun q e => Inactive.ownerZ C.geo C.val zx e
  have clr : ∀ q, G.A x q = 1 → G.Clear q := fun q e => C.zClear (own q e) (rev e) k (rev e) zx
  refine Inactive.C_unique K C.geo C.val (leading C.opt) zx (C.zeros t ow.1 k (by omega) (by omega))
    (C.zeros t' ou.1 k (by omega) (by omega)) clr ?_ ?_
  · intro q a b e t
    by_contra m
    push Not at m
    have iq := own q e
    have u := viaWhite C.core k iq (rev e)
    rw [t.eval] at u
    have ia := (whiteLeaf C.geo C.val iq t.xb).1
    have ib := (whiteLeaf C.geo C.val iq t.xc).1
    have := ob i K x
    simp [outside,bit,ia,ib,m.1,m.2,k] at u
  · intro q a e e' ka pa
    exact (C.facts (⟨ka,pa,C.pClear ka pa (own q e) e' (clr q e),own q e,e'⟩ : Nor G i K a q)).2.1

/-- Lemma 6: `v` is exchangeable with owner `w`. The left side counts the targets whose mates are `P`'s, by `mateP_iff`,
and the right side the `X`-neighbors of `v`, in `K` or not. -/
theorem pp (e : Exch G i K v) (n : Nor G i K v w) :
    G.N (fun x => bit (G.paint i x = 1 ∧ MateP G i x)) w ≤ G.N (fun x => bit (G.paint i x = 2 ∧ G.nP i x = 2)) v := by
  have c := compareCounts (C.ex e n)
  have l : S G.vs (fun x => G.target i w x * bit (G.nP i x = 1)) = G.N (fun x => bit (G.paint i x = 1 ∧ MateP G i x)) w := by
    unfold N target; congr 1; funext x
    rw [Int.mul_assoc]; congr 1
    by_cases a : G.paint i x = 1
    · have := mateP_iff C.toSetting a
      simp [E,bit,a,this]
    · simp [E,bit,a]
  have r : S G.vs (fun x => G.former i w x * bit (G.nP i x = 2)) = G.N (fun x => bit (G.paint i x = 2 ∧ G.nP i x = 2)) v := by
    unfold N; congr 1; funext x
    rw [formerEq (C.ex e n).toSingle,Int.mul_assoc]; congr 1
    by_cases a : G.paint i x = 2 <;> by_cases b : G.nP i x = 2 <;> simp [P,bit,a,b]
  rwa [l,r] at c

/-- Lemma 7(a): `v` is exchangeable, and shares `h` with the normal vertex `b`, which is not adjacent to it. -/
theorem share_a (e : Exch G i K v) (n : Nor G i K v w) (m : Nor G i K b u) (vb : v ≠ b) (na : G.A v b = 0)
    (wh : G.A w h = 1) (uh : G.A u h = 1) (eh : G.paint i h = 1) :
    loose G i K b ∧ (∃ y, G.A v y = 1 ∧ G.A b y = 1 ∧ XC G i K y) ∧ ∃ m, G.A h m = 1 ∧ G.paint i m = 1 := by
  have wu : w ≠ u := by
    rintro rfl
    have r1 := (C.facts n).2.1
    exact vb (uniqueOne C.geo (pFlag (G.paint i)) r1 n.own m.own (by simp [P,bit,n.p]) (by simp [P,bit,m.p]))
  have hb : h ≠ b := by rintro rfl; have := m.p; omega
  obtain ⟨z,t⟩ := two C.geo uh m.own hb
  have sm := (C.slots m.k m.p m.clear m.white (rotate t)).1
  obtain ⟨p,q,r,g,y,c,_⟩ := activeShareCore (padded i K) (J G K) (C.ex e n) wu m.white (C.facts m).1 t wh eh
    m.p (pCore C.core m.k m.p).2.1 sm na (fun j => j.2 n.clear) (fun j => j.2 m.clear) (fun e => retain C.core ⟨m.k,m.p⟩ e) (partner C.core)
  refine ⟨⟨⟨⟨m.k,m.p⟩,p⟩,u,m.white,m.own,q⟩,
    ⟨y,c.1,c.2.1,commonCore C.core ⟨n.k,n.p⟩ ⟨m.k,m.p⟩ vb n.clear m.clear (.inr p) c⟩,?_⟩
  -- the mate
  obtain ⟨j,tj⟩ := two C.geo (rev wh) (rev uh) wu
  have ij : i j = 0 := by
    have q := eh
    unfold paint at q
    split at q
    · omega
    · rw [tj.eval i] at q
      have := n.white; have := m.white; have := flags C.val j
      omega
  exact ⟨j,tj.xc,g j tj.xc (by have := palette C.val j; omega)⟩

theorem bad_K (b : Bad G i K h) : K h := by
  obtain ⟨e,p,kp,hp,pp,np⟩ := b
  exact tKeep C.core kp pp np h (by have := palette C.val h; omega) (close (rev hp))
theorem bad_n (b : Bad G i K h) : G.nP i h = 1 := by
  obtain ⟨e,p,_,hp,pp,_⟩ := b
  exact (mateP_iff C.toSetting e).mp ⟨p,hp,pp⟩

/-- Lemma 7(b): `h` is a bad target of the exchangeable vertex `v`, and its other owner `u` is neither active nor mixed. -/
theorem share_b (e : Exch G i K v) (n : Nor G i K v w) (wh : G.A w h = 1) (bad : Bad G i K h)
    (iu : i u = 1) (uh : G.A u h = 1) (wu : w ≠ u) (na : ¬ ∃ b, Nor G i K b u) (nm : ¬ mixed G i K u) :
    EEE G i K u ∨ ∃ a b, G.A u a = 1 ∧ G.A u b = 1 ∧ G.A a b = 1 ∧ (G.paint i a = 2 ∧ J G K a) ∧ (G.paint i b = 2 ∧ J G K b) := by
  have kh := C.bad_K bad
  have all : ∀ y, G.A u y = 1 → K y := fun y uy => by
    by_contra ky; exact nm ⟨iu,⟨h,uh,kh⟩,y,uy,ky⟩
  by_cases cu : G.Clear u
  · left
    obtain ⟨y,z,t⟩ := first C.geo uh
    have np : ∀ y, G.A u y = 1 → G.paint i y ≠ 2 := fun y uy p => na ⟨y,all y uy,p,C.pClear (all y uy) p iu uy cu,iu,uy⟩
    have py := whiteLeaf C.geo C.val iu t.xb; have pz := whiteLeaf C.geo C.val iu t.xc
    have ny := np y t.xb; have nz := np z t.xc
    obtain ⟨a,b⟩ := inactiveShare (C.ex e n) wu iu cu t wh bad.1 (C.bad_n bad) (by omega) (by omega)
    exact ⟨iu,h,y,z,t,kh,all y t.xb,all z t.xc,bad.1,a,b⟩
  · right
    obtain ⟨a,b,_,t,k,ab,pa,pb,_⟩ := C.core_c iu cu uh kh
    exact ⟨a,b,t.xa,t.xb,ab,⟨pa.1,k.1,onTri (rev t.xa) ab t.xb⟩,pb.1,k.2.1,onTri (rev t.xb) (rev ab) t.xa⟩

theorem share_c' (tv : tight G i K v) (va : G.A v a = 1) (ea : G.paint i a = 1) (xb : XC G i K b) (m : Nor G i K b u)
    (ua : G.A u a = 1) : ∃ y, G.Common i v b y := by
  obtain ⟨w,iw,wv,_⟩ := tv.2
  have cv := (C.core_a.2 v tv.1.1.1 tv.1.1.2 tv.1.2).1
  have n : Nor G i K v w := ⟨tv.1.1.1,tv.1.1.2,cv,iw,wv⟩
  have wu : w ≠ u := by
    rintro rfl
    have := cv w a (rev wv) va
    omega
  have ab : a ≠ b := by rintro rfl; have := m.p; omega
  obtain ⟨z,t⟩ := two C.geo ua m.own ab
  have s := C.slots m.k m.p m.clear m.white (rotate t)
  have := xb.2.1
  exact (mateRule (C.ex (.inr tv) n) wu m.white (C.facts m).1 t va ea tv.1.2 m.p xb.2.1 (by omega)).2.2.2

/-- The first part of Lemma 7(c): `a` is the mate of the tight `T` `v` and a target of the normal `X` `b`. -/
theorem share_c_first (tv : tight G i K v) (va : G.A v a = 1) (ea : G.paint i a = 1) (xb : XC G i K b) (m : Nor G i K b u)
    (ua : G.A u a = 1) : ∃ y, G.A v y = 1 ∧ G.A b y = 1 := by
  obtain ⟨y,c⟩ := C.share_c' tv va ea xb m ua
  exact ⟨y,c.1,c.2.1⟩

/-- The second part of Lemma 7(c). -/
theorem share_c_second (tv : tight G i K v) (va : G.A v a = 1) (ea : G.paint i a = 1) (xb : XC G i K b) (m : Nor G i K b u)
    (xc : XC G i K c) (m' : Nor G i K c w) (bc : G.A b c = 1) : ¬ (G.A u a = 1 ∧ G.A w a = 1) := by
  rintro ⟨ua,wa⟩
  obtain ⟨y,c1⟩ := C.share_c' tv va ea xb m ua
  obtain ⟨y',c2⟩ := C.share_c' tv va ea xc m' wa
  have e := uniqueOne C.geo (pFlag (G.paint i)) tv.1.2 c1.1 c2.1 (by simp [P,bit,c1.2.2]) (by simp [P,bit,c2.2.2])
  subst e
  have := m.clear c y bc c1.2.1
  have := c2.2.1
  omega

/-- Lemma 7(c): `a` is the mate of the tight `T` `v`. If it is a target of the normal `X` `b`, with owner `u`, then `v` and `b` have a common
neighbor. It is not a target of two adjacent normal `X`s `b` and `c`. -/
theorem share_c (tv : tight G i K v) (va : G.A v a = 1) (ea : G.paint i a = 1) :
    (∀ b u, XC G i K b → Nor G i K b u → G.A u a = 1 → ∃ y, G.A v y = 1 ∧ G.A b y = 1) ∧
    ∀ b u c w, XC G i K b → Nor G i K b u → XC G i K c → Nor G i K c w → G.A b c = 1 → ¬ (G.A u a = 1 ∧ G.A w a = 1) :=
  ⟨fun _ _ xb m ua => C.share_c_first tv va ea xb m ua,fun _ _ _ _ xb m xc m' bc => C.share_c_second tv va ea xb m xc m' bc⟩

end IsCore

end Exchanges

section Minimal
open Exchange Exchange.Graph Deficits
open Crit (Nor Exch)
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop}
variable {v w u x y z a b c d h s : V}

/-! ### A minimal set that is not 5-colorable -/

/-- `K` is a set of nonwhite vertices with `H[K]` not 5-colorable, and `H[K - x]` is 5-colorable for each `x` in `K`. -/
structure IsMin (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) : Prop extends Setting G i where
  sub : ∀ x, K x → i x = 0
  crit : Lists.Critical G K

/-- Such a set is a core. -/
theorem IsMin.isCore (M : IsMin G i K) : IsCore G i K := by
  refine ⟨M.toSetting,M.sub,fun x k => ?_⟩
  by_contra lt
  have am : Lists.AtMost G K x 4 := atMost (by push_cast; omega)
  obtain ⟨f,ok⟩ := M.crit.rest k (t := [x]) (by simp)
  obtain ⟨a,ha⟩ := (am.many (f := f) (n := 1) (t := [x]) [] .nil (by simp) (by simp) (by simp)).one
  refine Lists.extend M.crit ok (fun _ => a) (fun u m => ?_) fun u hu v hv e => ?_
  · obtain rfl := List.mem_singleton.mp m; exact ha
  · obtain rfl := List.mem_singleton.mp hu; obtain rfl := List.mem_singleton.mp hv; exact absurd rfl e.2.2.1

theorem IsMin.toCrit (M : IsMin G i K) : Crit G i K := ⟨M.isCore.core,M.opt,M.crit⟩

namespace IsMin
variable (M : IsMin G i K)
include M

/-- Lemma 8(a): `v` and `b` are adjacent normal vertices with owners `w` and `u` that share `h`. -/
theorem adjacent_a (n : Nor G i K v w) (m : Nor G i K b u) (vb : G.A v b = 1) (wh : G.A w h = 1) (uh : G.A u h = 1)
    (eh : G.paint i h = 1) (t : tight G i K v ∨ tight G i K b) : Good G i K h := by
  have C := M.isCore
  have key : ∀ {v w b u}, Nor G i K v w → Nor G i K b u → G.A v b = 1 → G.A w h = 1 → G.A u h = 1 → tight G i K v → Good G i K h := by
    intro v w b u n m vb wh uh tv
    have hv : h ≠ v := by rintro rfl; have := n.p; omega
    obtain ⟨z,t⟩ := two C.geo wh n.own hv
    have s := C.slots n.k n.p n.clear n.white (rotate t)
    have := C.tight_b tv n
    have g := adjacentTightGood (C.ex (.inr tv) n) t vb m.p tv.1.2 eh (by omega) (by
      rcases C.split m with q|q|q
      · exact .inr ⟨u,C.ex (.inl q.1) m,uh⟩
      · exact .inl q.2.1
      · exact .inl q.2.1)
    exact ⟨eh,fun bad => by have := C.bad_n bad; omega⟩
  exact t.elim (key n m vb wh uh) (key m n (rev vb) uh wh)

/-- The good mate of a target: an `E`, or a `P` outside `K` with another neighbor in `F`. -/
theorem goodMate (g : Good G i K h) (kh : K h) (iw : i w = 1) (iu : i u = 1) (wu : w ≠ u) (wh : G.A w h = 1) (uh : G.A u h = 1) :
    ∃ j, (G.paint i j = 1 ∨ ∃ p, ¬ K p ∧ G.paint i p = 2 ∧ G.A p j = 1) ∧
      ∀ y, K y → h ≠ y → G.A h y = 1 ∨ (∃ q, i q = 0 ∧ G.A h q = 1 ∧ G.A y q = 1) → y = j := by
  have C := M.isCore
  have ih := C.sub h kh
  obtain ⟨m,t⟩ := two C.geo (rev wh) (rev uh) wu
  have im : i m = 0 := by
    have q := g.1
    unfold paint at q
    rw [if_neg (by omega),t.eval i] at q
    have := flags C.val m
    omega
  have only : ∀ q, i q = 0 → G.A h q = 1 → q = m := by
    intro q iq hq
    rcases t.casesOf hq with e|e|e
    · subst e; omega
    · subst e; omega
    · exact e
  have pm := palette C.val m
  have cnt : 1 ≤ G.N (F i) m := by
    have := nLower C.geo (f := F i) (fnn C.val) (rev t.xc)
    unfold F at *; omega
  by_cases m1 : G.paint i m = 1
  · refine ⟨m,.inl m1,fun y ky ne e => ?_⟩
    rcases e with e|⟨q,iq,hq,yq⟩
    · exact only y (C.sub y ky) e
    · obtain rfl := only q iq hq
      exact absurd (eUnique C.core m1 hq yq ih (C.sub y ky)) ne
  · have m2 : G.paint i m = 2 := by omega
    have nk : ¬ K m := by
      intro km
      refine g.2 ⟨g.1,m,km,t.xc,m2,?_⟩
      have c := pCore C.core km m2
      have l := nLower C.geo (f := E (G.paint i)) (fun _ => bnn _) (rev t.xc)
      change _ ≤ G.b i m at l
      simp [E,bit,g.1] at l
      omega
    obtain ⟨p,q,tm⟩ := first C.geo (rev t.xc)
    have cn : F i p + F i q = 1 := by
      have : G.N (F i) m = 2 := by omega
      rw [tm.eval] at this
      have : F i h = 1 := by simp [F,ih]
      omega
    have fin : ∀ {p q}, G.Triple m h p q → i p = 0 → i q = 1 → ∀ y, K y → h ≠ y →
        G.A h y = 1 ∨ (∃ q, i q = 0 ∧ G.A h q = 1 ∧ G.A y q = 1) → y = p := by
      intro p q tm ip iq y ky ne e
      rcases e with e|⟨r,ir,hr,yr⟩
      · exact absurd (only y (C.sub y ky) e ▸ ky) nk
      · obtain rfl := only r ir hr
        rcases tm.casesOf (rev yr) with e|e|e
        · exact absurd e.symm ne
        · exact e
        · subst e; have := C.sub y ky; omega
    have fp := flags C.val p; have fq := flags C.val q
    by_cases ip : i p = 0
    · exact ⟨p,.inr ⟨m,nk,m2,tm.xb⟩,fin tm ip (by unfold F at cn; omega)⟩
    · exact ⟨q,.inr ⟨m,nk,m2,tm.xc⟩,fin (Deficits.flip tm) (by unfold F at cn; omega) (by omega)⟩

/-- The common part of Lemma 8(b), for a `T` `v`. -/
theorem adjacentGood (n : Nor G i K v w) (m : Nor G i K b u) (vb : G.A v b = 1) (wx : G.A w x = 1) (ux : G.A u x = 1)
    (g : Good G i K x) (one : G.nP i v = 1) :
    G.nP i b = 2 ∧ (∀ d, i d = 0 → G.A b d = 1 → d ≠ v → K d ∧ G.paint i d = 2 ∧ G.nP i d = 2) ∧
      ∀ s, G.A u s = 1 → s ≠ b → s ≠ x → Bad G i K s := by
  have C := M.isCore
  have H := M.toCrit
  have geo := C.geo
  have val := C.val
  have ex := g.1
  have hw := n.white
  have hu := m.white
  have wu : w ≠ u := by
    rintro rfl
    have := m.clear v w (rev vb) (rev m.own)
    have := n.own
    have := G.sym v w
    omega
  have xv : x ≠ v := by rintro rfl; have := n.p; omega
  have xb' : x ≠ b := by rintro rfl; have := m.p; omega
  have ix : i x = 0 := (whiteLeaf geo val hw wx).1
  have kx : K x := (C.core_a.2 v n.k n.p one).2 x ix ⟨xv.symm,.inr ⟨w,rev n.own,rev wx⟩⟩
  obtain ⟨r,tw⟩ := two geo wx n.own xv
  obtain ⟨s,t⟩ := two geo m.own ux xb'.symm
  have ib := C.sub b m.k
  have iv := C.sub v n.k
  obtain ⟨e,te,ie⟩ := H.third n vb ib
  obtain ⟨d,td,id'⟩ := H.third m (rev vb) iv
  have ee : G.paint i e = 1 := by
    have q' := (H.np n).1
    unfold Exchange.Graph.b at q'
    rw [te.eval] at q'
    have w1 := H.white_paint n.white
    have p1 := m.p
    simp only [E,bit,w1,p1] at q'
    by_contra k
    simp [k] at q'
    omega
  obtain ⟨j,jk,jo⟩ := M.goodMate g kx hw hu wu wx ux
  have onlyE : ∀ {p q q' : V}, G.paint i p = 1 → G.A p q = 1 → i q = 0 → G.A p q' = 1 → i q' = 0 → q = q' :=
    fun ep pq iq pq' iq' => eUnique C.core ep (rev pq) (rev pq') iq iq'
  have bxs : b ≠ x := t.ab
  have is := (whiteLeaf geo val m.white t.xc).1
  have xadj : ∀ q, i q = 1 → G.A x q = 1 → q = w ∨ q = u := by
    intro q iq xq
    obtain ⟨p,tp⟩ := two geo (rev wx) (rev ux) wu
    rcases tp.casesOf xq with e|e|e
    · exact .inl e
    · exact .inr e
    · subst e
      have q := ex
      unfold paint at q
      rw [if_neg (by omega),tp.eval i] at q
      omega
  have sh : Lists.Share G K v x b e d r s j := by
    refine ⟨⟨n.k,kx,xv.symm,.inr ⟨w,rev n.own,rev wx⟩⟩,⟨n.k,m.k,adjNe vb,.inl vb⟩,
      ⟨kx,m.k,t.ab.symm,.inr ⟨u,rev t.xb,rev m.own⟩⟩,?_,?_,?_⟩
    · rintro y ⟨⟨_,ky,vy,e'⟩,out⟩
      have iy := C.sub y ky
      simp only [Lists.tri,List.mem_cons,List.not_mem_nil,or_false,not_or] at out ⊢
      rcases e' with e'|⟨q,q1,q2⟩
      · rcases te.casesOf e' with g|g|g
        · subst g; omega
        · exact (out.2.2 g).elim
        · exact .inl g
      · rcases te.casesOf q1 with g|g|g
        · subst g
          rcases tw.casesOf (rev q2) with g|g|g
          · exact (out.2.1 g).elim
          · exact (out.1 g).elim
          · exact .inr (.inr g)
        · subst g
          rcases td.casesOf (rev q2) with g|g|g
          · subst g; omega
          · exact (out.1 g).elim
          · exact .inr (.inl g)
        · subst g
          exact (out.1 (onlyE ee (rev q2) iy (rev te.xc) iv)).elim
    · rintro y ⟨⟨_,ky,xy,e'⟩,out⟩
      have iy := C.sub y ky
      simp only [Lists.tri,List.mem_cons,List.not_mem_nil,or_false,not_or] at out ⊢
      rcases e' with e'|⟨q,q1,q2⟩
      · exact .inr (.inr (jo y ky xy (.inl e')))
      · rcases flags val q with iq|iq
        · exact .inr (.inr (jo y ky xy (.inr ⟨q,iq,q1,q2⟩)))
        · rcases xadj q iq q1 with g|g
          · subst g
            rcases tw.casesOf (rev q2) with g|g|g
            · exact (out.2.1 g).elim
            · exact (out.1 g).elim
            · exact .inl g
          · subst g
            rcases t.casesOf (rev q2) with g|g|g
            · exact (out.2.2 g).elim
            · exact (out.2.1 g).elim
            · exact .inr (.inl g)
    · have := bn geo i b
      exact H.low m.k (by push_cast; omega)
  have nodup : s ∉ [e,d,r] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact t.ac (geo.square v u b s (by rintro rfl; omega) vb te.xc t.xa t.xc)
    · rintro rfl
      have := m.clear u s (rev m.own) td.xc
      have := t.xc
      omega
    · rintro rfl
      exact t.bc (geo.square w u x s wu wx tw.xc t.xb t.xc)
  have loc : Lists.Local G i K v x b e d r s j := by
    refine ⟨sh,nodup,fun k => ⟨k,m.k,t.ac.symm,.inr ⟨u,rev t.xc,rev m.own⟩⟩,td.xc,
      vb,td.bc,n.p,m.p,id',?_,jk,?_,?_,?_⟩
    · rintro y ⟨⟨_,ky,vy,e'⟩,out⟩ no
      have iy := C.sub y ky
      simp only [Lists.tri,List.mem_cons,List.not_mem_nil,or_false,not_or] at out no
      rcases e' with e'|⟨q,q1,q2⟩
      · rcases td.casesOf e' with g|g|g
        · subst g; omega
        · exact (out.1 g).elim
        · exact (no.2.1 g).elim
      · rcases td.casesOf q1 with g|g|g
        · subst g
          rcases t.casesOf (rev q2) with g|g|g
          · exact (out.2.2 g).elim
          · exact (out.2.1 g).elim
          · exact (no.2.2 g).elim
        · subst g
          rcases te.casesOf (rev q2) with g|g|g
          · subst g; omega
          · exact (out.2.2 g).elim
          · exact (no.1 g).elim
        · subst g; exact ⟨rev q2,iy⟩
    · intro kd pd nd2
      have q := pCore C.core kd pd
      exact H.low kd (by push_cast; omega)
    · intro xb
      have := H.facts m
      have := H.slots m t
      have := xb.2
      omega
    · intro kd es nb
      rcases H.npE es with g|g
      · have cnt : G.N (F i) s = 1 := by have := palette val s; omega
        have bs : G.b i s = G.N (F i) s := by
          have := full geo val (C.sub s kd)
          have e0 : G.nP i s = 0 := g
          omega
        exact H.low kd (by push_cast; omega)
      · obtain ⟨p,sp,pp⟩ := (mateP_iff C.toSetting es).mpr g
        have ip := H.zero (by omega : 0 ≤ G.paint i p)
        have kp : ¬ K p := by
          intro kp
          refine nb ⟨es,p,kp,sp,pp,?_⟩
          have c := pCore C.core kp pp
          have l := nLower geo (f := E (G.paint i)) (fun _ => bnn _) (rev sp)
          change _ ≤ G.b i p at l
          simp [E,bit,es] at l
          omega
        exact H.lowOut kd (close sp) ip kp
  obtain ⟨xb,kd,xd,ks,bad,_⟩ := Lists.goodAdjacent geo val M.crit loc
  refine ⟨xb.2,fun d' id'' bd ne => ?_,fun s' us nb nx => ?_⟩
  · rcases td.casesOf bd with q|q|q
    · subst q; omega
    · exact absurd q ne
    · subst q; exact ⟨kd,xd.1,xd.2⟩
  · rcases t.casesOf us with q|q|q
    · exact absurd q nb
    · exact absurd q nx
    · subst q; exact bad

/-- Lemma 8(b): `v` and `b` are adjacent normal vertices with owners `w` and `u` that share the good vertex `h`. The roles of `v`
and `b` may be exchanged. -/
theorem adjacent_b (n : Nor G i K v w) (m : Nor G i K b u) (vb : G.A v b = 1) (wh : G.A w h = 1) (uh : G.A u h = 1)
    (g : Good G i K h) :
    ¬ (G.nP i v = 1 ∧ G.nP i b = 1) ∧
    (G.nP i v = 1 → G.nP i b = 2 → (∀ d, i d = 0 → G.A b d = 1 → d ≠ v → K d ∧ G.paint i d = 2 ∧ G.nP i d = 2) ∧
      ∀ s, G.A u s = 1 → G.paint i s = 1 → s ≠ h → Bad G i K s) := by
  refine ⟨fun q => ?_,fun one _ => ?_⟩
  · have := (M.adjacentGood n m vb wh uh g q.1).1; omega
  · have q := (M.adjacentGood n m vb wh uh g one).2
    exact ⟨q.1,fun s us es ne => q.2 s us (by rintro rfl; have := m.p; omega) ne⟩

end IsMin

/-! ### The minimal set of a minimal counterexample -/

section least
variable [Fintype V] {Γ : SimpleGraph V} (l : Least Γ)
include l

theorem listSet (K : V → Prop) : ∃ L : List V, L.Nodup ∧ ∀ x, x ∈ L ↔ K x :=
  ⟨l.X.vs.filter fun x => decide (K x),l.nodup.filter _,fun x => by simp [l.vs x]⟩

theorem colorIff {L : List V} (mL : ∀ x, x ∈ L ↔ K x) (t : List V) :
    Critical.Color l.H (L.filter fun x => decide (x ∉ t)) 5 ↔ ∃ f, Lists.Proper l.X K t f := by
  constructor
  · rintro ⟨f,lt,ne⟩
    refine ⟨fun y => ⟨f y % 5,Nat.mod_lt _ (by decide)⟩,fun u v e hu hv q => ?_⟩
    have mu : u ∈ L.filter fun x => decide (x ∉ t) := List.mem_filter.mpr ⟨(mL u).mpr e.1,decide_eq_true hu⟩
    have mv : v ∈ L.filter fun x => decide (x ∉ t) := List.mem_filter.mpr ⟨(mL v).mpr e.2.1,decide_eq_true hv⟩
    apply ne u mu v mv (l.H_iff.mpr ⟨e.2.2.1,e.2.2.2⟩)
    have q := congrArg Fin.val q
    dsimp only at q
    rwa [Nat.mod_eq_of_lt (lt u mu),Nat.mod_eq_of_lt (lt v mv)] at q
  · rintro ⟨f,p⟩
    refine ⟨fun x => (f x).val,fun x _ => (f x).isLt,fun x hx y hy a e => ?_⟩
    obtain ⟨hx,nx⟩ := List.mem_filter.mp hx
    obtain ⟨hy,ny⟩ := List.mem_filter.mp hy
    have q := l.H_iff.mp a
    exact p x y ⟨(mL x).mp hx,(mL y).mp hy,q.1,q.2⟩ (of_decide_eq_true nx) (of_decide_eq_true ny) (Fin.ext e)

/-- A minimal counterexample with its white set has a minimal set `K`. -/
theorem minimal_exists {i : V → Int} (S : Setting l.X i) : ∃ K, IsMin l.X i K := by
  obtain ⟨L,nL,mL⟩ := listSet l fun x => i x = 0
  obtain ⟨W,sub,nW,⟨bad,min⟩,_⟩ := Critical.pick l.H L nL fun c => l.finish S.val L (fun x m => (mL x).mpr m) c
  have ff : W.filter (fun x => decide (x ∉ ([] : List V))) = W := by simp
  refine ⟨(· ∈ W),S,fun x m => (mL x).mp (sub m),⟨fun f p => bad ?_,fun x hx => ?_⟩⟩
  · have := (colorIff l (K := (· ∈ W)) (L := W) (fun _ => Iff.rfl) []).mpr ⟨f,p⟩
    rwa [ff] at this
  · exact (colorIff l (K := (· ∈ W)) (L := W) (fun _ => Iff.rfl) [x]).mp
      (min _ List.filter_sublist.subset ⟨x,hx,fun m => by simpa using (List.mem_filter.mp m).2⟩)

/-- Lemma 11. Here `count l.X K` is `n`, and `d l.X K` is the sum of `6 - deg x` over the vertices `x` of `K`. -/
theorem density (kostochka_yancey : KostochkaYanceyStatement) {i : V → Int} {K : V → Prop} (M : IsMin l.X i K) :
    9 ≤ count l.X K ∧ 5 * Deficits.d l.X K ≤ 2 * count l.X K + 8 ∧ Deficits.d l.X K % 2 = 0 := by
  have C := M.isCore
  obtain ⟨L,nL,mL⟩ := listSet l K
  have eL : (fun x => x ∈ L) = K := funext fun x => propext (mL x)
  have ff : L.filter (fun x => decide (x ∉ ([] : List V))) = L := by simp
  obtain ⟨W,sub,nW,bad,_,dg,n9,den,_⟩ := Critical.main_of_inputs (H := l.H) (V := L) ⟨SubcubicPacking.density kostochka_yancey V,nL,
    l.noClique M.val M.opt fun x m => C.sub x ((mL x).mp m),fun x m => by
      have a := budget C.core ((mL x).mp m)
      have b := l.degree nL x
      rw [eL] at b
      have := ovnn l.X (fnn M.val) x
      have := bn l.geo i x
      have := lnn l.X i K x
      omega,fun c => by
        rw [← ff] at c
        obtain ⟨f,p⟩ := (colorIff l mL []).mp c
        exact M.crit.bad f p⟩
  have all : ∀ x, x ∈ W ↔ K x := by
    refine fun x => ⟨fun m => (mL x).mp (sub m),fun k => ?_⟩
    by_contra no
    obtain ⟨f,p⟩ := M.crit.delete x k
    refine bad (((colorIff l mL [x]).mpr ⟨f,p⟩).sub (fun y m => List.mem_filter.mpr ⟨sub m,?_⟩) (Critical.Sub.refl _ _))
    exact decide_eq_true fun q => no (List.mem_singleton.mp q ▸ m)
  have eW : (fun x => x ∈ W) = K := funext fun x => propext (all x)
  have s := l.size nW
  have e := l.deficit nW fun x m => (dg x m).2
  rw [eW] at s e
  refine ⟨by omega,by omega,dEven _ _⟩

end least

end Minimal

section Counting
open Exchange Exchange.Graph Deficits
open Crit (Nor Exch ind_true ind_false)
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop}

/-! ### Counts -/

/-- Table 2: the rows `[e,t,l,x,z,A,B,C,S]` in the order of the paper. -/
def table : List (List ℕ) := [
  [6,0,0,0,5,3,6,0,0],[6,0,0,0,5,4,4,1,0],[6,0,0,0,6,3,6,1,0],[6,0,0,3,2,0,3,0,1],[6,0,0,3,2,2,2,0,0],
  [6,0,0,6,0,0,0,0,0],[6,0,2,1,2,0,3,0,1],[6,0,2,1,2,2,2,0,0],[6,0,2,4,0,0,0,0,0],[6,0,4,2,0,0,0,0,0],
  [6,0,6,0,0,0,0,0,0],[6,1,1,1,2,1,2,0,1],[6,1,1,1,2,3,1,0,0],[6,1,1,1,3,0,4,0,1],[6,1,1,1,3,3,1,1,0],
  [6,2,0,1,2,0,2,0,2],[6,2,0,1,2,2,1,0,1],[6,2,0,1,2,4,0,0,0],[6,2,0,1,3,1,3,0,1],[6,2,0,1,3,2,1,1,1],
  [6,2,0,1,3,4,0,1,0],[8,0,0,2,6,3,6,1,0],[8,0,0,8,0,0,0,0,0],[8,0,2,0,6,3,6,1,0],[8,0,2,3,3,1,4,0,0],
  [8,0,2,6,0,0,0,0,0],[8,0,4,4,0,0,0,0,0],[8,0,6,2,0,0,0,0,0],[8,0,8,0,0,0,0,0,0],[8,1,1,0,6,4,5,1,0],
  [8,1,1,3,3,0,4,0,1],[8,1,1,3,3,2,3,0,0],[8,1,1,3,3,3,1,1,0],[8,1,3,1,3,0,4,0,1],[8,1,3,1,3,3,1,1,0],
  [8,1,3,4,1,0,1,0,0],[8,2,0,0,6,3,5,1,1],[8,2,0,0,6,5,4,1,0],[8,2,0,0,6,6,2,2,0],[8,2,0,3,3,1,3,0,1],
  [8,2,0,3,3,2,1,1,1],[8,2,0,3,3,4,0,1,0],[8,2,2,1,3,1,3,0,1],[8,2,2,1,3,2,1,1,1],[8,2,2,1,3,4,0,1,0],
  [8,2,2,4,1,1,0,0,0],[8,3,1,1,3,0,3,0,2],[8,3,1,1,3,2,2,0,1],[8,3,1,1,3,3,0,1,1],[8,3,1,1,4,2,2,1,1],
  [8,3,1,4,1,0,0,0,1],[8,4,0,1,3,1,2,0,2],[8,4,0,1,3,2,0,1,2],[8,4,0,1,3,3,1,0,1],[8,4,0,1,4,3,1,1,1],
  [10,1,3,6,1,0,1,0,0],[10,1,5,4,1,0,1,0,0],[10,2,2,3,4,0,5,0,1],[10,2,2,3,4,3,2,1,0],[10,2,2,6,1,1,0,0,0],
  [10,2,4,4,1,1,0,0,0],[10,3,1,0,7,3,6,1,1],[10,3,1,0,7,6,3,2,0],[10,3,1,3,4,1,4,0,1],[10,3,1,3,4,2,2,1,1],
  [10,3,1,3,4,4,1,1,0],[10,3,1,6,1,0,0,0,1],[10,3,3,1,4,2,2,1,1],[10,3,3,4,1,0,0,0,1],[10,4,0,0,7,4,5,1,1],
  [10,4,0,0,7,7,2,2,0],[10,4,0,3,4,3,1,1,1],[10,4,2,1,4,0,4,0,2],[10,4,2,1,4,3,1,1,1],[12,4,2,6,2,0,1,0,1],
  [12,5,1,3,5,3,2,1,1],[12,6,0,0,8,3,6,1,2],[12,6,0,0,8,6,3,2,1],[12,6,0,3,5,2,2,1,2],[12,6,0,6,2,0,0,0,2]]

theorem table_facts : table.length = 80 ∧ (∀ r ∈ Rows.rows, r ++ [Search.types r .F] ∈ table) ∧
    ∀ r ∈ table, r.take 8 ∈ Rows.rows ∧ r = r.take 8 ++ [Search.types r .F] ∧ Search.types (r.take 8) .F = Search.types r .F ∧
      r.getD 0 0 + r.getD 1 0 + r.getD 2 0 + r.getD 3 0 + r.getD 4 0 ≤ 26 ∧ 0 < r.getD 0 0 := by
  decide +kernel

theorem owner_iff (C : IsCore G i K) {w : V} {p q r : Int} (o : Owner G i K w p q r) :
    G.N (ind (EC G i K)) w = bit (p = 1) + bit (q = 1) + bit (r = 1) ∧
    G.N (ind (ZC G i K)) w = bit (p = 0) + bit (q = 0) + bit (r = 0) := by
  obtain ⟨_,a,b,c,t,ka,kb,kc,pa,pb,pc⟩ := o
  rw [t.eval,t.eval]
  simp [ind,EC,ZC,ka,kb,kc,pa,pb,pc]

/-- The neighbors of a white vertex with three `E`s and `Z`s of `K`. -/
theorem owner_of {w : V} (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (geo : G.Geometry) (iw : i w = 1)
    (s : G.N (ind (EC G i K)) w + G.N (ind (ZC G i K)) w = 3) :
    ∃ a b c, G.Triple w a b c ∧ (EC G i K a ∨ ZC G i K a) ∧ (EC G i K b ∨ ZC G i K b) ∧ (EC G i K c ∨ ZC G i K c) := by
  obtain ⟨a,b,c,t⟩ := geo.three w
  rw [t.eval,t.eval] at s
  have f : ∀ x, ind (EC G i K) x + ind (ZC G i K) x ≤ 1 ∧ (ind (EC G i K) x + ind (ZC G i K) x = 1 → EC G i K x ∨ ZC G i K x) := by
    intro x
    by_cases e : EC G i K x <;> by_cases z : ZC G i K x
    · have := e.2; have := z.2; omega
    all_goals simp [ind,bit,e,z]
  have fa := f a; have fb := f b; have fc := f c
  exact ⟨a,b,c,t,fa.2 (by omega),fb.2 (by omega),fc.2 (by omega)⟩

/-- The counts of owners in the other files are those of the types here. -/
theorem owner_counts (C : IsCore G i K) : EEZ G i K = Crit.tA G i K ∧ EZZ G i K = Crit.tB G i K ∧
    ZZZ G i K = Crit.tC G i K ∧ EEE G i K = Crit.tF G i K := by
  have nn : ∀ (P : V → Prop) w, 0 ≤ G.N (ind P) w := fun P w => nNN C.geo (ib P) w
  have three : ∀ w, G.N (ind (EC G i K)) w + G.N (ind (ZC G i K)) w ≤ 3 := by
    intro w
    obtain ⟨a,b,c,t⟩ := C.geo.three w
    rw [t.eval,t.eval]
    have f : ∀ x, ind (EC G i K) x + ind (ZC G i K) x ≤ 1 := by
      intro x
      by_cases e : EC G i K x <;> by_cases z : ZC G i K x
      · have := e.2; have := z.2; omega
      all_goals simp [ind,bit,e,z]
    have := f a; have := f b; have := f c
    omega
  have val : ∀ {x}, EC G i K x → ind (EC G i K) x = 1 ∧ ind (ZC G i K) x = 0 := fun e =>
    ⟨ind_true e,ind_false fun z => by have := e.2; have := z.2; omega⟩
  have val' : ∀ {x}, ZC G i K x → ind (EC G i K) x = 0 ∧ ind (ZC G i K) x = 1 := fun e =>
    ⟨ind_false fun z => by have := e.2; have := z.2; omega,ind_true e⟩
  have mk : ∀ w, i w = 1 → G.N (ind (EC G i K)) w + G.N (ind (ZC G i K)) w = 3 →
      (G.N (ind (EC G i K)) w = 2 → EEZ G i K w) ∧ (G.N (ind (EC G i K)) w = 1 → EZZ G i K w) ∧
      (G.N (ind (EC G i K)) w = 0 → ZZZ G i K w) ∧ (G.N (ind (EC G i K)) w = 3 → EEE G i K w) := by
    intro w iw s
    obtain ⟨a,b,c,t,fa,fb,fc⟩ := owner_of G i K C.geo iw s
    have ev := t.eval (ind (EC G i K))
    have q : ∀ {x}, (EC G i K x ∨ ZC G i K x) → K x ∧ ind (EC G i K) x = G.paint i x ∧ (G.paint i x = 0 ∨ G.paint i x = 1) := by
      rintro x (e|e)
      · have := (val e).1; have := e.2; exact ⟨e.1,by omega,by omega⟩
      · have := (val' e).1; have := e.2; exact ⟨e.1,by omega,by omega⟩
    obtain ⟨ka,ea,oa⟩ := q fa; obtain ⟨kb,eb,ob⟩ := q fb; obtain ⟨kc,ec,oc⟩ := q fc
    rw [ev,ea,eb,ec]
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> rcases oa with pa|pa <;> rcases ob with pb|pb <;> rcases oc with pc|pc <;>
      first
      | exact ⟨iw,a,b,c,t,ka,kb,kc,pa,pb,pc⟩
      | exact ⟨iw,b,c,a,rotate t,kb,kc,ka,pb,pc,pa⟩
      | exact ⟨iw,c,a,b,rotate (rotate t),kc,ka,kb,pc,pa,pb⟩
      | (exfalso; omega)
  refine ⟨funext fun w => propext ⟨fun o => ?_,fun o => ?_⟩,funext fun w => propext ⟨fun o => ?_,fun o => ?_⟩,
    funext fun w => propext ⟨fun o => ?_,fun o => ?_⟩,funext fun w => propext ⟨fun o => ?_,fun o => ?_⟩⟩
  · have := owner_iff C o; simp [bit] at this; exact ⟨o.1,by omega,by omega⟩
  · exact (mk w o.1 (by have := o.2.1; have := o.2.2; omega)).1 o.2.1
  · have := owner_iff C o; simp [bit] at this; exact ⟨o.1,by omega,by omega⟩
  · exact (mk w o.1 (by have := o.2.1; have := o.2.2; omega)).2.1 o.2.1
  · have := owner_iff C o; simp [bit] at this; exact ⟨o.1,by omega⟩
  · have := three w; have := nn (EC G i K) w; have := o.2
    exact (mk w o.1 (by omega)).2.2.1 (by omega)
  · have := owner_iff C o; simp [bit] at this; exact ⟨o.1,by omega⟩
  · have := three w; have := nn (ZC G i K) w; have := o.2
    exact (mk w o.1 (by omega)).2.2.2 (by omega)

/-- Proposition 12 for a set with the bounds of Lemma 11. The number of exceptional pairs is counted by their owners. -/
theorem rows_of (M : IsMin G i K) (n9 : 9 ≤ count G K) (dn : 5 * d G K ≤ 2 * count G K + 8) :
    d G K = count G (EC G i K) ∧ count G (mixed G i K) = 0 ∧ q G i K = 0 ∧ count G (R G i K) = 0 ∧
    count G K ≤ 26 ∧ ∃ e t l x z A B C S : ℕ, [e,t,l,x,z,A,B,C,S] ∈ table ∧
      count G (EC G i K) = e ∧ count G (tight G i K) = t ∧ count G (loose G i K) = l ∧ count G (XC G i K) = x ∧
      count G (ZC G i K) = z ∧ count G (EEZ G i K) = A ∧ count G (EZZ G i K) = B ∧ count G (ZZZ G i K) = C ∧
      count G (EEE G i K) = S := by
  have H := M.toCrit
  obtain ⟨m,r,q0,de,e,t,l,x,z,A,B,C,mem,ee,et,el,ex,ez,eA,eB,eC⟩ := H.row n9 dn
  obtain ⟨o1,o2,o3,o4⟩ := owner_counts M.isCore
  have sl := (H.exactSlots m r).1
  have cF := H.cPos (Crit.tF G i K)
  have f1 := table_facts.2.1 _ mem
  have f2 := (table_facts.2.2 _ f1).2.2.2.1
  have o := order H.core
  refine ⟨de,m,q0,r,?_,e,t,l,x,z,A,B,C,_,f1,ee,et,el,ex,ez,by rw [o1]; exact eA,by rw [o2]; exact eB,by rw [o3]; exact eC,?_⟩
  · simp at f2
    omega
  · rw [o4]
    simp only [Search.types,List.getD_cons_zero,List.getD_cons_succ]
    omega

/-- Proposition 12. -/
theorem rows [Fintype V] {Γ : SimpleGraph V} (l : Least Γ) (kostochka_yancey : KostochkaYanceyStatement) {i : V → Int} {K : V → Prop}
    (M : IsMin l.X i K) :
    d l.X K = count l.X (EC l.X i K) ∧ count l.X (mixed l.X i K) = 0 ∧ q l.X i K = 0 ∧ count l.X (R l.X i K) = 0 ∧
    count l.X K ≤ 26 ∧ ∃ e t l' x z A B C S : ℕ, [e,t,l',x,z,A,B,C,S] ∈ table ∧
      count l.X (EC l.X i K) = e ∧ count l.X (tight l.X i K) = t ∧ count l.X (loose l.X i K) = l' ∧ count l.X (XC l.X i K) = x ∧
      count l.X (ZC l.X i K) = z ∧ count l.X (EEZ l.X i K) = A ∧ count l.X (EZZ l.X i K) = B ∧ count l.X (ZZZ l.X i K) = C ∧
      count l.X (EEE l.X i K) = S := by
  obtain ⟨a,b,_⟩ := density l kostochka_yancey M
  exact rows_of M a b

end Counting

section Configurations
open Search (Ty Ob World Mates Colors Form Link Low)

/-! ### Configurations (Definition 17) and Proposition 15 -/

/-- A configuration. `P` is the vertex set of the graph `pi`, `E` and `Z` are the sets of vertices of these types. The owners are
`Sum.inl v`, the owner of `v` in `P`, and `Sum.inr q` for the further owners `q`. The type `ty w` of an owner is
`T`, `L` or `X` if it is the owner of a tight end, a loose end or an inner vertex, and `A`, `B`, `C` or `F` if it is of type `EEZ`, `EZZ`,
`ZZZ` or `EEE`. `Ty.e`, `Ty.z` and `Ty.p` are the numbers of its `E`s and `Z`s, and the degree in `pi`: one at the ends and two at inner vertices.
Without 3- and 4-cycles, the components of `pi` are then paths with at least two vertices and cycles with at least five. -/
structure Config where
  (P Q E Z : Type)
  finP : Finite P
  finQ : Finite Q
  finE : Finite E
  finZ : Finite Z
  pi : SimpleGraph P
  ty : P ⊕ Q → Ty
  tyP : ∀ v, (ty (.inl v)).isP = true
  tyQ : ∀ q, (ty (.inr q)).isP = false
  degree : ∀ v, Nat.card {u // pi.Adj v u} = (ty (.inl v)).p
  noTriangle : ∀ u v w, pi.Adj u v → pi.Adj v w → ¬ pi.Adj u w
  noSquare : ∀ u v a b, u ≠ v → pi.Adj u a → pi.Adj v a → pi.Adj u b → pi.Adj v b → a = b
  /-- `e w h` and `z w y` say that `w` is an owner of `h` in `E` or of `y` in `Z`. -/
  e : P ⊕ Q → E → Prop
  z : P ⊕ Q → Z → Prop
  twoOwners : ∀ h, Nat.card {w // e w h} = 2
  threeOwners : ∀ y, Nat.card {w // z w y} = 3
  countE : ∀ w, Nat.card {h // e w h} = (ty w).e
  countZ : ∀ w, Nat.card {y // z w y} = (ty w).z
  /-- Two owners have at most one common vertex. -/
  meetE : ∀ w w', w ≠ w' → ∀ h h', e w h → e w' h → e w h' → e w' h' → h = h'
  meetZ : ∀ w w', w ≠ w' → ∀ y y', z w y → z w' y → z w y' → z w' y' → y = y'
  meetEZ : ∀ w w', w ≠ w' → ∀ h y, e w h → e w' h → z w y → ¬ z w' y
  /-- `mate v h` says that `h` is the mate of the path end `v`. -/
  mate : P → E → Prop
  mateEnd : ∀ v h, mate v h → ty (.inl v) ≠ .X
  mateEx : ∀ v, ty (.inl v) ≠ .X → ∃ h, mate v h
  mateOne : ∀ v h h', mate v h → mate v h' → h = h'
  mateInj : ∀ v v' h, mate v h → mate v' h → v = v'
  /-- The pairs of good `E`s. -/
  pair : E → E → Prop
  pairSymm : ∀ h h', pair h h' → pair h' h
  pairGood : ∀ h h', pair h h' → h ≠ h' ∧ ∀ v, ¬ mate v h
  pairEx : ∀ h, (∀ v, ¬ mate v h) → ∃ h', pair h h'
  pairOne : ∀ h a b, pair h a → pair h b → a = b
  mateApart : ∀ v h, mate v h → ¬ e (.inl v) h ∧ ∀ u, pi.Adj v u → ¬ e (.inl u) h
  pairApart : ∀ h h', pair h h' → ∀ w, e w h → ¬ e w h'
  F1 : ∀ w w' h, w ≠ w' → e w h → e w' h → ty w = .B →
    ty w' ≠ .B ∧ ty w' ≠ .T ∧ ty w' ≠ .X ∧ ((∃ v, mate v h) → ty w' = .F)
  F2 : ∀ v v' h, v ≠ v' → e (.inl v) h → e (.inl v') h →
    ((ty (.inl v) = .L ∧ ty (.inl v') = .L) ∨ (pi.Adj v v' ∧ (ty (.inl v) = .X ∨ ty (.inl v') = .X)) ∨
      ((∃ u, pi.Adj v u ∧ pi.Adj v' u) ∧ (ty (.inl v) = .L ∨ ty (.inl v') = .L))) ∧
    ((∃ u, mate u h) → ¬ (ty (.inl v) = .L ∧ ty (.inl v') = .L) →
      pi.Adj v v' ∧ ty (.inl v) ≠ .T ∧ ty (.inl v') ≠ .T)
  F3 : ∀ v q h, (ty (.inl v) = .T ∨ ty (.inl v) = .X) → e (.inl v) h → (∃ u, mate u h) → e (.inr q) h → ty (.inr q) = .F
  F4 : ∀ v, (ty (.inl v) = .T ∨ ty (.inl v) = .X) →
    Nat.card {h // e (.inl v) h ∧ ∃ u, mate u h} ≤ Nat.card {u // pi.Adj v u ∧ ty (.inl u) = .X}
  F5 : ∀ v u h, ty (.inl v) = .T → mate v h → ty (.inl u) = .X → e (.inl u) h → ∃ m, pi.Adj v m ∧ pi.Adj u m
  F6 : ∀ w y, z w y → ty w = .C → (∀ w', z w' y → ty w' = .C → w' = w) ∧
    ((∃ w', z w' y ∧ ty w' = .A) ∨ ∃ v v', v ≠ v' ∧ z (.inl v) y ∧ z (.inl v') y ∧ ty (.inl v) = .T ∧ ty (.inl v') = .T ∧
      ∃ m, pi.Adj v m ∧ pi.Adj v' m)

namespace Config

/-- The counts `[e,t,l,x,z,A,B,C,S]` of a configuration. -/
def Counts (c : Config) (r : List ℕ) : Prop :=
  r = [Nat.card c.E,Nat.card {w // c.ty w = .T},Nat.card {w // c.ty w = .L},Nat.card {w // c.ty w = .X},Nat.card c.Z,
    Nat.card {w // c.ty w = .A},Nat.card {w // c.ty w = .B},Nat.card {w // c.ty w = .C},Nat.card {w // c.ty w = .F}]

/-- The vertices of the graph of a configuration. -/
inductive Vert (c : Config)
  | P (v : c.P) | E (h : c.E) | Z (y : c.Z)

/-- `w` is an owner of the vertex. -/
def At (c : Config) (w : c.P ⊕ c.Q) : Vert c → Prop
  | .P v => w = .inl v | .E h => c.e w h | .Z y => c.z w y

/-- Adjacency that does not come from a common owner. -/
def Near (c : Config) : Vert c → Vert c → Prop
  | .P u,.P v => c.pi.Adj u v ∨ ∃ m, c.pi.Adj u m ∧ c.pi.Adj m v
  | .P v,.E h => c.mate v h ∨ ∃ u, c.pi.Adj v u ∧ c.mate u h
  | .E h,.P v => c.mate v h ∨ ∃ u, c.pi.Adj v u ∧ c.mate u h
  | .E h,.E h' => c.pair h h'
  | _,_ => False

theorem near_symm (c : Config) {x y : Vert c} (h : c.Near x y) : c.Near y x := by
  cases x <;> cases y <;> first | exact h | skip
  · exact h.imp (fun h => h.symm) fun ⟨m,a,b⟩ => ⟨m,b.symm,a.symm⟩
  · exact c.pairSymm _ _ h

/-- The graph of the configuration. -/
def graph (c : Config) : SimpleGraph (Vert c) where
  Adj x y := x ≠ y ∧ ((∃ w, c.At w x ∧ c.At w y) ∨ c.Near x y)
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.imp (fun ⟨w,a,b⟩ => ⟨w,b,a⟩) c.near_symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- `b` is one at inner vertices, bad `E`s and `Z`s, and zero at the other vertices. -/
noncomputable def b (c : Config) : Vert c → ℕ
  | .P v => if c.ty (.inl v) = .X then 1 else 0
  | .E h => if ∃ v, c.mate v h then 1 else 0
  | .Z _ => 1

end Config

/-- A nonempty set `R` is reducible if the graph on `R` can be colored from all lists of at least `deg v - b v` of the five colors. -/
def Reducible {W : Type} (Γ : SimpleGraph W) (b : W → ℕ) (R : Finset W) : Prop :=
  R.Nonempty ∧ ∀ L : W → Finset (Fin 5), (∀ v ∈ R, (R.filter fun u => Γ.Adj v u).card - b v ≤ (L v).card) →
    ∃ f : W → Fin 5, (∀ v ∈ R, f v ∈ L v) ∧ ∀ u ∈ R, ∀ v ∈ R, Γ.Adj u v → f u ≠ f v

theorem listCard {α : Type} (fin : Finite α) (p : α → Prop) : ∃ l : List α, l.Nodup ∧ l.length = Nat.card {x // p x} ∧ ∀ x, x ∈ l ↔ p x := by
  have := Fintype.ofFinite α
  refine ⟨(Finset.univ.filter p).toList,Finset.nodup_toList _,?_,fun x => by simp⟩
  rw [Finset.length_toList,Nat.card_eq_fintype_card,Fintype.card_subtype]

namespace Config
variable (c : Config)

theorem finOwn : Finite (c.P ⊕ c.Q) := by have := c.finP; have := c.finQ; infer_instance
theorem finVert : Finite (Vert c) := by
  have := c.finP; have := c.finE; have := c.finZ
  refine Finite.of_injective (β := c.P ⊕ c.E ⊕ c.Z) (fun x => match x with | .P v => .inl v | .E h => .inr (.inl h) | .Z y => .inr (.inr y)) ?_
  intro x y h
  cases x <;> cases y <;> simp_all

/-- The three vertices at an owner. -/
theorem atList (w : c.P ⊕ c.Q) : ∃ l : List (Vert c), l.length = 3 ∧ ∀ x, c.At w x → x ∈ l := by
  obtain ⟨a,_,al,am⟩ := listCard c.finE (c.e w)
  obtain ⟨d,_,dl,dm⟩ := listCard c.finZ (c.z w)
  rw [c.countE] at al; rw [c.countZ] at dl
  have t : ∃ l : List (Vert c), l.length + (c.ty w).e + (c.ty w).z = 3 ∧ ∀ v, w = .inl v → Vert.P v ∈ l := by
    cases w with
    | inl v =>
      refine ⟨[Vert.P v],?_,fun u h => by obtain rfl := Sum.inl.inj h; simp⟩
      have := c.tyP v; revert this; generalize c.ty (.inl v) = y; cases y <;> simp [Ty.isP,Ty.e,Ty.z]
    | inr v =>
      refine ⟨[],?_,fun u h => by cases h⟩
      have := c.tyQ v; revert this; generalize c.ty (.inr v) = y; cases y <;> simp [Ty.isP,Ty.e,Ty.z]
  obtain ⟨l,t1,t2⟩ := t
  refine ⟨l ++ a.map Vert.E ++ d.map Vert.Z,?_,fun x h => ?_⟩
  · simp only [List.length_append,List.length_map,al,dl]; exact t1
  · cases x with
    | P v => simp only [List.mem_append]; exact .inl (.inl (t2 v h))
    | E h' => simp only [List.mem_append,List.mem_map]; exact .inl (.inr ⟨h',(am _).mpr h,rfl⟩)
    | Z y => simp only [List.mem_append,List.mem_map]; exact .inr ⟨y,(dm _).mpr h,rfl⟩

/-- The other two vertices at an owner. -/
theorem rest (w : c.P ⊕ c.Q) (x : Vert c) (h : c.At w x) : ∃ l : List (Vert c), l.length = 2 ∧ ∀ y, y ≠ x → c.At w y → y ∈ l := by
  obtain ⟨l,a,d⟩ := c.atList w
  exact ⟨l.erase x,by rw [List.length_erase_of_mem (d x h),a],fun y n q => (List.mem_erase_of_ne n).mpr (d y q)⟩

theorem owners (x : Vert c) : ∃ l : List (c.P ⊕ c.Q), l.Nodup ∧
    l.length = (match x with | .P _ => 1 | .E _ => 2 | .Z _ => 3) ∧ ∀ w, w ∈ l ↔ c.At w x := by
  cases x with
  | P v => exact ⟨[.inl v],by simp,rfl,fun w => by simp [At]⟩
  | E h => obtain ⟨l,a,d,e⟩ := listCard c.finOwn fun w => c.e w h; exact ⟨l,a,d.trans (c.twoOwners h),e⟩
  | Z y => obtain ⟨l,a,d,e⟩ := listCard c.finOwn fun w => c.z w y; exact ⟨l,a,d.trans (c.threeOwners y),e⟩

/-- A list covering the unions of lists of a common length. -/
theorem cover {α β : Type} (k : ℕ) (p : α → β → Prop) (l : List α) (h : ∀ a ∈ l, ∃ m : List β, m.length ≤ k ∧ ∀ y, p a y → y ∈ m) :
    ∃ m : List β, m.length ≤ k * l.length ∧ ∀ a ∈ l, ∀ y, p a y → y ∈ m := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨m,h1,h2⟩ := ih fun a m => h a (List.mem_cons_of_mem _ m)
    obtain ⟨m',h3,h4⟩ := h a List.mem_cons_self
    refine ⟨m' ++ m,by rw [List.length_append,List.length_cons,Nat.mul_succ]; omega,fun d hd y q => ?_⟩
    rcases List.mem_cons.mp hd with rfl|hd
    · exact List.mem_append_left _ (h4 y q)
    · exact List.mem_append_right _ (h2 d hd y q)

theorem nbP (v : c.P) : ∃ l : List c.P, l.length = (c.ty (.inl v)).p ∧ ∀ u, u ∈ l ↔ c.pi.Adj v u := by
  obtain ⟨l,_,a,d⟩ := listCard c.finP (c.pi.Adj v); exact ⟨l,a.trans (c.degree v),d⟩

/-- What a vertex of `pi` reaches beyond a neighbor. -/
theorem beyond (v u : c.P) (vu : c.pi.Adj v u) : ∃ l : List (Vert c), l.length ≤ 2 ∧
    ∀ y, (y = .P u ∨ (∃ m, y = .P m ∧ m ≠ v ∧ c.pi.Adj u m) ∨ ∃ h, y = .E h ∧ c.mate u h) → y ∈ l := by
  obtain ⟨l,a,d⟩ := c.nbP u
  have mv := (d v).mpr vu.symm
  have len := List.length_erase_of_mem mv
  by_cases x : c.ty (.inl u) = .X
  · refine ⟨.P u :: (l.erase v).map .P,by rw [List.length_cons,List.length_map,len,a,x]; decide,?_⟩
    rintro y (rfl|⟨m,rfl,n,q⟩|⟨h,rfl,q⟩)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((List.mem_erase_of_ne n).mpr ((d m).mpr q)))
    · exact absurd x (c.mateEnd _ _ q)
  · obtain ⟨h,q⟩ := c.mateEx u x
    have p1 : (c.ty (.inl u)).p = 1 := by
      have := c.tyP u; revert x this; generalize c.ty (.inl u) = y; cases y <;> simp [Ty.isP,Ty.p]
    refine ⟨[.P u,.E h],by simp,?_⟩
    rintro y (rfl|⟨m,rfl,n,q'⟩|⟨h',rfl,q'⟩)
    · simp
    · have := (List.mem_erase_of_ne n).mpr ((d m).mpr q')
      rw [List.eq_nil_of_length_eq_zero (by rw [len,a,p1] : (l.erase v).length = 0)] at this
      cases this
    · obtain rfl := c.mateOne _ _ _ q q'; simp

/-- The neighbors that do not come from a common owner. -/
theorem nearList (x : Vert c) : ∃ l : List (Vert c),
    l.length + 2 * (match x with | .P _ => 1 | .E _ => 2 | .Z _ => 3) ≤ 5 + c.b x ∧ ∀ y, y ≠ x → c.Near x y → y ∈ l := by
  cases x with
  | Z y => exact ⟨[],by simp [b],fun y _ h => by cases y <;> exact h.elim⟩
  | P v =>
    obtain ⟨l,a,d⟩ := c.nbP v
    obtain ⟨m,m1,m2⟩ := cover 2 (fun u y => y = .P u ∨ (∃ m, y = .P m ∧ m ≠ v ∧ c.pi.Adj u m) ∨ ∃ h, y = Vert.E h ∧ c.mate u h) l
      fun u hu => c.beyond v u ((d u).mp hu)
    rw [a] at m1
    have key : ∀ y, y ≠ .P v → c.Near (.P v) y → y ∈ m ∨ ∃ h, y = .E h ∧ c.mate v h := by
      intro y ne h
      cases y with
      | P u =>
        left
        rcases h with h|⟨k,h1,h2⟩
        · exact m2 u ((d u).mpr h) _ (.inl rfl)
        · exact m2 k ((d k).mpr h1) _ (.inr (.inl ⟨u,rfl,fun q => ne (congrArg _ q),h2⟩))
      | E g =>
        rcases h with h|⟨k,h1,h2⟩
        · exact .inr ⟨g,rfl,h⟩
        · exact .inl (m2 k ((d k).mpr h1) _ (.inr (.inr ⟨g,rfl,h2⟩)))
      | Z _ => exact h.elim
    by_cases x : c.ty (.inl v) = .X
    · refine ⟨m,?_,fun y n h => (key y n h).resolve_right fun ⟨h,_,q⟩ => c.mateEnd _ _ q x⟩
      rw [x] at m1
      simp only [b,x,if_true]
      simp only [Ty.p] at m1
      omega
    · obtain ⟨h,q⟩ := c.mateEx v x
      have p1 : (c.ty (.inl v)).p = 1 := by
        have := c.tyP v; revert x this; generalize c.ty (.inl v) = y; cases y <;> simp [Ty.isP,Ty.p]
      refine ⟨.E h :: m,?_,fun y n h => ?_⟩
      · simp only [b,x,if_false,List.length_cons]; rw [p1] at m1; omega
      · rcases key y n h with h|⟨h,rfl,q'⟩
        · exact List.mem_cons_of_mem _ h
        · obtain rfl := c.mateOne _ _ _ q q'; exact List.mem_cons_self
  | E h =>
    by_cases bad : ∃ v, c.mate v h
    · obtain ⟨v,q⟩ := bad
      obtain ⟨l,a,d⟩ := c.nbP v
      have p1 : (c.ty (.inl v)).p = 1 := by
        have := c.tyP v; have x := c.mateEnd _ _ q; revert x this; generalize c.ty (.inl v) = y; cases y <;> simp [Ty.isP,Ty.p]
      refine ⟨.P v :: l.map .P,?_,fun y n k => ?_⟩
      · simp only [b,if_pos (⟨v,q⟩ : ∃ v, c.mate v h),List.length_cons,List.length_map,a,p1]; omega
      · cases y with
        | P u =>
          rcases k with k|⟨m,k1,k2⟩
          · obtain rfl := c.mateInj _ _ _ q k; exact List.mem_cons_self
          · obtain rfl := c.mateInj _ _ _ q k2
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((d u).mpr k1.symm))
        | E g => exact absurd q ((c.pairGood _ _ k).2 v)
        | Z _ => exact k.elim
    · have bad' : ∀ v, ¬ c.mate v h := fun v q => bad ⟨v,q⟩
      obtain ⟨g,q⟩ := c.pairEx h bad'
      refine ⟨[.E g],by simp [b,bad],fun y n k => ?_⟩
      cases y with
      | P u =>
        rcases k with k|⟨m,_,k⟩
        · exact absurd k (bad' _)
        · exact absurd k (bad' _)
      | E g' => obtain rfl := c.pairOne _ _ _ q k; simp
      | Z _ => exact k.elim

/-- The degrees in the graph of a configuration are at most `5 + b`. -/
theorem degree_le (x : Vert c) : ∃ N : List (Vert c), N.Nodup ∧ (∀ y, y ∈ N ↔ c.graph.Adj x y) ∧ N.length ≤ 5 + c.b x := by
  obtain ⟨N,n1,_,n3⟩ := listCard c.finVert (c.graph.Adj x)
  refine ⟨N,n1,n3,?_⟩
  obtain ⟨o,_,o1,o2⟩ := c.owners x
  obtain ⟨m,m1,m2⟩ := cover 2 (fun w y => y ≠ x ∧ c.At w y) o fun w hw => by
    obtain ⟨l,a,d⟩ := c.rest w x ((o2 w).mp hw); exact ⟨l,a.le,fun y h => d y h.1 h.2⟩
  obtain ⟨l,l1,l2⟩ := c.nearList x
  have := (List.subperm_of_subset (l₂ := l ++ m) n1 fun y hy => by
    obtain ⟨ne,h|h⟩ := (n3 y).mp hy
    · obtain ⟨w,a,d⟩ := h; exact List.mem_append_right _ (m2 w ((o2 w).mpr a) y ⟨ne.symm,d⟩)
    · exact List.mem_append_left _ (l2 y ne.symm h)).length_le
  rw [List.length_append] at this
  rw [o1] at m1
  omega

/-! The configuration in the form that the search reads. -/

def Rel (r : Bool) (s t : c.P ⊕ c.Q) : Prop :=
  if r then s ≠ t ∧ ∃ h, c.e s h ∧ c.e t h else ∃ u v, s = .inl u ∧ t = .inl v ∧ c.pi.Adj u v

theorem relT {s t : c.P ⊕ c.Q} : c.Rel true s t ↔ s ≠ t ∧ ∃ h, c.e s h ∧ c.e t h := by simp [Rel]
theorem relF {s t : c.P ⊕ c.Q} : c.Rel false s t ↔ ∃ u v, s = .inl u ∧ t = .inl v ∧ c.pi.Adj u v := by simp [Rel]
theorem relF' {u v : c.P} : c.Rel false (.inl u) (.inl v) ↔ c.pi.Adj u v := by simp [Rel]

theorem otherE {s : c.P ⊕ c.Q} {h : c.E} (a : c.e s h) : ∃ t, t ≠ s ∧ c.e t h ∧ ∀ u, c.e u h → u = s ∨ u = t := by
  obtain ⟨l,n,len,m⟩ := listCard c.finOwn fun w => c.e w h
  rw [c.twoOwners] at len
  obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp len
  simp only [List.nodup_cons,List.mem_singleton] at n
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases (m s).mpr a with rfl|rfl
  · exact ⟨q,Ne.symm n.1,(m q).mp (.inr rfl),fun u hu => (m u).mpr hu⟩
  · exact ⟨p,n.1,(m p).mp (.inl rfl),fun u hu => ((m u).mpr hu).symm⟩

theorem ofP {s : c.P ⊕ c.Q} (h : (c.ty s).isP = true) : ∃ v, s = .inl v := by
  cases s with
  | inl v => exact ⟨v,rfl⟩
  | inr q => rw [c.tyQ] at h; cases h

/-- The common neighbor of two vertices of `pi` is inner. -/
theorem inner {u v m : c.P} (n : u ≠ v) (a : c.pi.Adj u m) (d : c.pi.Adj v m) : c.ty (.inl m) = .X := by
  obtain ⟨l,ll,lm⟩ := c.nbP m
  by_contra x
  have p1 : (c.ty (.inl m)).p = 1 := by
    have := c.tyP m; revert x this; generalize c.ty (.inl m) = y; cases y <;> simp [Ty.isP,Ty.p]
  rw [p1] at ll
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp ll
  have h1 := (lm u).mpr a.symm; have h2 := (lm v).mpr d.symm
  simp only [List.mem_singleton] at h1 h2
  exact n (h1.trans h2.symm)

theorem relNb (r : Bool) (s : c.P ⊕ c.Q) : ∃ l : List (c.P ⊕ c.Q), l.Nodup ∧ l.length = (c.ty s).deg r ∧ ∀ u, u ∈ l ↔ c.Rel r s u := by
  cases r with
  | true =>
    obtain ⟨l,ln,ll,lm⟩ := listCard c.finE (c.e s)
    have ch : ∀ h, ∃ t, c.e s h → t ≠ s ∧ c.e t h ∧ ∀ u, c.e u h → u = s ∨ u = t := by
      intro h
      by_cases a : c.e s h
      · obtain ⟨t,q⟩ := c.otherE a; exact ⟨t,fun _ => q⟩
      · exact ⟨s,fun q => absurd q a⟩
    choose o ho using ch
    refine ⟨l.map o,List.Nodup.map_on (fun x hx y hy e => ?_) ln,by rw [List.length_map,ll,c.countE]; rfl,fun u => ?_⟩
    · have a := ho x ((lm x).mp hx); have d := ho y ((lm y).mp hy)
      rw [← e] at d
      exact c.meetE _ _ a.1.symm _ _ ((lm x).mp hx) a.2.1 ((lm y).mp hy) d.2.1
    · rw [c.relT,List.mem_map]
      constructor
      · rintro ⟨x,hx,rfl⟩
        have a := ho x ((lm x).mp hx); exact ⟨a.1.symm,x,(lm x).mp hx,a.2.1⟩
      · rintro ⟨n,x,a,d⟩
        exact ⟨x,(lm x).mpr a,(((ho x a).2.2 u d).resolve_left (Ne.symm n)).symm⟩
  | false =>
    cases s with
    | inl v =>
      obtain ⟨l,ln,ll,lm⟩ := listCard c.finP (c.pi.Adj v)
      refine ⟨l.map .inl,ln.map Sum.inl_injective,by rw [List.length_map,ll,c.degree]; rfl,fun u => ?_⟩
      rw [List.mem_map]
      constructor
      · rintro ⟨x,hx,rfl⟩; exact c.relF'.mpr ((lm x).mp hx)
      · intro h; obtain ⟨a,d,e1,rfl,h⟩ := c.relF.mp h; obtain rfl := Sum.inl.inj e1; exact ⟨d,(lm d).mpr h,rfl⟩
    | inr q =>
      refine ⟨[],.nil,?_,fun u => ?_⟩
      · have := c.tyQ q; revert this; generalize c.ty (.inr q) = y; cases y <;> simp [Ty.isP,Ty.deg,Ty.p]
      · simp only [List.not_mem_nil,false_iff]; intro h; obtain ⟨a,d,e1,_⟩ := c.relF.mp h; cases e1

noncomputable def world : World where
  S := c.P ⊕ c.Q
  ty := c.ty
  n t := Nat.card {w // c.ty w = t}
  r := c.Rel
  sym r s t h := by
    cases r
    · obtain ⟨u,v,rfl,rfl,h'⟩ := c.relF.mp h; exact c.relF'.mpr h'.symm
    · obtain ⟨n,x,a,d⟩ := c.relT.mp h; exact c.relT.mpr ⟨n.symm,x,d,a⟩
  irr r s h := by
    cases r
    · obtain ⟨u,v,rfl,e,h⟩ := c.relF.mp h; exact h.ne (Sum.inl.inj e)
    · exact (c.relT.mp h).1 rfl
  nb := c.relNb
  cnt t := listCard c.finOwn _
  tri s t u h1 h2 h3 := by
    obtain ⟨a,d,rfl,rfl,k1⟩ := c.relF.mp h1
    obtain ⟨a',d',e1,rfl,k2⟩ := c.relF.mp h2; obtain rfl := Sum.inl.inj e1
    exact c.noTriangle _ _ _ k1 k2 (c.relF'.mp h3)
  sq s a t d h1 h2 h3 h4 ne := by
    obtain ⟨s,a,rfl,rfl,k1⟩ := c.relF.mp h1
    obtain ⟨_,t,e1,rfl,k2⟩ := c.relF.mp h2; obtain rfl := Sum.inl.inj e1
    obtain ⟨_,d,e1,rfl,k3⟩ := c.relF.mp h3; obtain rfl := Sum.inl.inj e1
    exact congrArg _ (c.noSquare s t a d (fun q => ne (congrArg _ q)) k1 k2.symm k3 (c.relF'.mp h4).symm)
  own s t h ps pt nl := by
    obtain ⟨n,x,a,d⟩ := c.relT.mp h
    obtain ⟨u,rfl⟩ := c.ofP ps; obtain ⟨v,rfl⟩ := c.ofP pt
    have uv : u ≠ v := fun q => n (congrArg _ q)
    rcases (c.F2 u v x uv a d).1 with q|⟨q,q'⟩|⟨⟨m,q1,q2⟩,q'⟩
    · exact absurd q nl
    · exact .inl ⟨c.relF'.mpr q,q'⟩
    · exact .inr ⟨fun k => c.noTriangle _ _ _ (c.relF'.mp k) q2 q1,q',.inl m,c.inner uv q1 q2,c.relF'.mpr q1,c.relF'.mpr q2⟩
  notB s t h tB := by
    obtain ⟨n,x,a,d⟩ := c.relT.mp h
    have := c.F1 t s x n.symm d a tB
    exact ⟨this.2.1,this.2.2.1,this.1⟩

def MP (u s t : c.P ⊕ c.Q) : Prop := s ≠ t ∧ ∃ v h, u = .inl v ∧ c.mate v h ∧ c.e s h ∧ c.e t h
def ME (s t a d : c.P ⊕ c.Q) : Prop := s ≠ t ∧ a ≠ d ∧ ∃ x y, c.pair x y ∧ c.e s x ∧ c.e t x ∧ c.e a y ∧ c.e d y

theorem same2 {s t a d : c.P ⊕ c.Q} {h : c.E} (st : s ≠ t) (ad : a ≠ d) (h1 : c.e s h) (h2 : c.e t h) (h3 : c.e a h) (h4 : c.e d h) :
    (a = s ∧ d = t) ∨ (a = t ∧ d = s) := by
  obtain ⟨k,_,_,all⟩ := c.otherE h1
  have ht := (all t h2).resolve_left (Ne.symm st)
  subst ht
  rcases all a h3 with rfl|rfl <;> rcases all d h4 with rfl|rfl
  · exact absurd rfl ad
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact absurd rfl ad

theorem notMP {s t : c.P ⊕ c.Q} {x y : c.E} (st : s ≠ t) (q : c.pair x y) (a : c.e s x) (d : c.e t x) (u) : ¬ c.MP u s t := by
  rintro ⟨_,v,h,_,m,a',d'⟩
  obtain rfl := c.meetE _ _ st _ _ a d a' d'
  exact (c.pairGood _ _ q).2 v m

theorem capF4 {s : c.P ⊕ c.Q} (es : c.ty s = .T ∨ c.ty s = .X) (l : List (c.P ⊕ c.Q)) (ln : l.Nodup) (hl : ∀ t ∈ l, ∃ u, c.MP u s t) :
    ∃ l' : List (c.P ⊕ c.Q), l'.Nodup ∧ l.length ≤ l'.length ∧ ∀ v ∈ l', c.ty v = .X ∧ c.Rel false s v := by
  obtain ⟨v,rfl⟩ := c.ofP (s := s) (by rcases es with q|q <;> rw [q] <;> rfl)
  obtain ⟨a,an,al,am⟩ := listCard c.finE fun h => c.e (.inl v) h ∧ ∃ u, c.mate u h
  obtain ⟨d,dn,dl,dm⟩ := listCard c.finP fun u => c.pi.Adj v u ∧ c.ty (.inl u) = .X
  refine ⟨d.map .inl,dn.map Sum.inl_injective,?_,fun u hu => ?_⟩
  · have := c.F4 v es
    rw [List.length_map,dl]
    refine le_trans ?_ this
    rw [← al]
    have ch : ∀ t, ∃ h : c.E, t ∈ l → Sum.inl v ≠ t ∧ c.e (.inl v) h ∧ c.e t h ∧ ∃ u, c.mate u h := by
      intro t
      by_cases m : t ∈ l
      · obtain ⟨u,n,k,h,_,q,e1,e2⟩ := hl t m; exact ⟨h,fun _ => ⟨n,e1,e2,k,q⟩⟩
      · obtain ⟨h,_⟩ : ∃ h, c.e (.inl v) h := by
          obtain ⟨l',_,l2,l3⟩ := listCard c.finE (c.e (.inl v))
          have : 0 < l'.length := by rw [l2,c.countE]; rcases es with q|q <;> rw [q] <;> decide
          obtain ⟨h,hh⟩ := List.exists_mem_of_length_pos this; exact ⟨h,(l3 h).mp hh⟩
        exact ⟨h,fun q => absurd q m⟩
    choose g hg using ch
    rw [← List.length_map g]
    refine (List.subperm_of_subset (List.Nodup.map_on (fun x hx y hy e => ?_) ln) fun h hh => ?_).length_le
    · obtain ⟨n1,a1,a2,_⟩ := hg x hx; obtain ⟨n2,b1,b2,_⟩ := hg y hy
      rw [← e] at b1 b2
      rcases c.same2 n1 n2 a1 a2 b1 b2 with q|q
      · exact q.2.symm
      · exact absurd q.1 n1
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hh
      obtain ⟨_,a1,_,a3⟩ := hg t ht; exact (am _).mpr ⟨a1,a3⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    have := (dm k).mp hk; exact ⟨this.2,c.relF'.mpr this.1⟩

theorem pairsList : ∃ l : List (Sym2 (c.P ⊕ c.Q)), l.length = Nat.card c.E ∧ ∀ s t, c.Rel true s t → s(s,t) ∈ l := by
  have := c.finE
  have := Fintype.ofFinite c.E
  have ch : ∀ h, ∃ p : Sym2 (c.P ⊕ c.Q), ∀ s t, s ≠ t → c.e s h → c.e t h → s(s,t) = p := by
    intro h
    by_cases q : ∃ s t, s ≠ t ∧ c.e s h ∧ c.e t h
    · obtain ⟨s,t,st,a,d⟩ := q
      refine ⟨s(s,t),fun s' t' n a' d' => ?_⟩
      rcases c.same2 st n a d a' d' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · obtain ⟨l,_,l2,l3⟩ := listCard c.finOwn fun w => c.e w h
      rw [c.twoOwners] at l2
      obtain ⟨s,hs⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
      exact ⟨s(s,s),fun s t n a d => absurd ⟨s,t,n,a,d⟩ q⟩
  choose g hg using ch
  refine ⟨(Finset.univ.toList).map g,by rw [List.length_map,Finset.length_toList,Nat.card_eq_fintype_card,Finset.card_univ],fun s t r => ?_⟩
  obtain ⟨n,h,a,d⟩ := c.relT.mp r
  exact List.mem_map.mpr ⟨h,by simp,(hg h s t n a d).symm⟩

noncomputable def mates : Mates c.world where
  m := Nat.card c.E
  all := c.pairsList
  mP := c.MP
  symP := by rintro u s t ⟨n,v,h,e,m,a,d⟩; exact ⟨n.symm,v,h,e,m,d,a⟩
  edge := by rintro u s t ⟨n,v,h,e,m,a,d⟩; exact c.relT.mpr ⟨n,h,a,d⟩
  ex := by
    intro u h
    have h' : c.ty u = .T ∨ c.ty u = .L := h
    obtain ⟨v,rfl⟩ := c.ofP (s := u) (by rcases h' with q|q <;> rw [q] <;> rfl)
    obtain ⟨h,m⟩ := c.mateEx v (by rcases h' with q|q <;> rw [q] <;> simp)
    obtain ⟨l,l1,l2,l3⟩ := listCard c.finOwn fun w => c.e w h
    rw [c.twoOwners] at l2
    obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp l2
    exact ⟨p,q,by simpa using l1,v,h,rfl,m,(l3 p).mp (by simp),(l3 q).mp (by simp)⟩
  src := by
    rintro u s t ⟨n,v,h,rfl,m,_⟩
    have a := c.tyP v; have d := c.mateEnd _ _ m
    change c.ty (.inl v) = .T ∨ c.ty (.inl v) = .L
    revert a d; generalize c.ty (.inl v) = y; cases y <;> simp [Ty.isP]
  one := by
    rintro u v s t ⟨n,p,h,rfl,m,a,d⟩ ⟨_,p',h',rfl,m',a',d'⟩
    obtain rfl := c.meetE _ _ n _ _ a d a' d'
    exact congrArg _ (c.mateInj _ _ _ m m')
  uniq := by
    rintro u s t a d ⟨n,p,h,rfl,m,a1,d1⟩ ⟨n',p',h',e,m',a',d'⟩
    obtain rfl := Sum.inl.inj e
    obtain rfl := c.mateOne _ _ _ m m'
    exact c.same2 n n' a1 d1 a' d'
  side := by
    rintro u s t ⟨n,p,h,rfl,m,a,d⟩
    refine ⟨fun q => (c.mateApart _ _ m).1 (q ▸ a),fun q => ?_,fun q => (c.F1 s t h n a d q).2.2.2 ⟨p,m⟩,fun q q' => ?_,fun q q' => ?_⟩
    · obtain ⟨x,y,e1,rfl,q⟩ := c.relF.mp q
      obtain rfl := Sum.inl.inj e1
      exact (c.mateApart _ _ m).2 y q a
    · have q1 : c.ty s = .T ∨ c.ty s = .X := q
      obtain ⟨v,rfl⟩ := c.ofP (s := s) (by rcases q1 with q|q <;> rw [q] <;> rfl)
      cases t with
      | inl y => have := c.tyP y; rw [show c.ty (.inl y) = c.world.ty (.inl y) from rfl,q'] at this; cases this
      | inr y => exact c.F3 v y h q a ⟨p,m⟩ d
    · obtain ⟨v,rfl⟩ := c.ofP (s := s) (by rw [show c.ty s = .X from q']; rfl)
      obtain ⟨k,k1,k2⟩ := c.F5 p v h q m q' a
      have pv : p ≠ v := by rintro rfl; have q1 : c.ty (.inl p) = .T := q; have q2 : c.ty (.inl p) = .X := q'; rw [q1] at q2; cases q2
      exact ⟨.inl k,c.inner pv k1 k2,c.relF'.mpr k2,c.relF'.mpr k1⟩
  both := by
    rintro u s t ⟨n,p,h,rfl,m,a,d⟩ ps pt nl
    obtain ⟨x,rfl⟩ := c.ofP ps; obtain ⟨y,rfl⟩ := c.ofP pt
    have := (c.F2 x y h (fun q => n (congrArg _ q)) a d).2 ⟨p,m⟩ nl
    exact ⟨c.relF'.mpr this.1,this.2⟩
  cap _ es l ln hl := c.capF4 es l ln hl
  mE := c.ME
  symE := by
    rintro s t a d ⟨n,n',x,y,q,h1,h2,h3,h4⟩
    exact ⟨⟨n',n,y,x,c.pairSymm _ _ q,h3,h4,h1,h2⟩,⟨n.symm,n',x,y,q,h2,h1,h3,h4⟩,⟨n,n'.symm,x,y,q,h1,h2,h4,h3⟩⟩
  exE := by
    intro s t r nm
    obtain ⟨n,x,a,d⟩ := c.relT.mp r
    obtain ⟨y,q⟩ := c.pairEx x fun v m => nm (.inl v) ⟨n,v,x,rfl,m,a,d⟩
    obtain ⟨l,l1,l2,l3⟩ := listCard c.finOwn fun w => c.e w y
    rw [c.twoOwners] at l2
    obtain ⟨p,p',rfl⟩ := List.length_eq_two.mp l2
    have h1 := (l3 p).mp (by simp); have h2 := (l3 p').mp (by simp)
    have pp : p ≠ p' := by simpa using l1
    have ap : ∀ {u v}, c.e u x → c.e v y → u ≠ v := fun hu hv k => c.pairApart _ _ q _ hu (k ▸ hv)
    exact ⟨p,p',⟨n,pp,x,y,q,a,d,h1,h2⟩,c.relT.mpr ⟨pp,y,h1,h2⟩,c.notMP pp (c.pairSymm _ _ q) h1 h2,ap a h1,ap a h2,ap d h1,ap d h2⟩
  uniqE := by
    rintro s t a b' a' d' ⟨n,n1,x,y,q,h1,h2,h3,h4⟩ ⟨_,n2,x',y',q',h1',h2',h3',h4'⟩
    obtain rfl := c.meetE _ _ n _ _ h1 h2 h1' h2'
    obtain rfl := c.pairOne _ _ _ q q'
    exact c.same2 n1 n2 h3 h4 h3' h4'
  notE := by
    rintro s t a d ⟨n,_,x,y,q,h1,h2,_⟩ u
    exact c.notMP n q h1 h2 u

/-- What a name says about its vertex. -/
inductive Say : Ob (c.P ⊕ c.Q) → Vert c → Prop
  | P (v : c.P) : Say (.P (.inl v)) (.P v)
  | E {s t : c.P ⊕ c.Q} {h : c.E} : s ≠ t → c.e s h → c.e t h → Say (.E s t) (.E h)
  | Z {s t u : c.P ⊕ c.Q} {y : c.Z} : s ≠ t → s ≠ u → t ≠ u → c.z s y → c.z t y → c.z u y → Say (.Z s t u) (.Z y)

def I (y : c.Z) (s : c.P ⊕ c.Q) : Prop := c.z s y

theorem say_ex {o : Ob (c.P ⊕ c.Q)} (f : Form (W := c.world) c.I o) : ∃ x, c.Say o x := by
  cases o with
  | P s => obtain ⟨v,rfl⟩ := c.ofP f; exact ⟨_,.P v⟩
  | E s t => obtain ⟨n,h,a,d⟩ := c.relT.mp f; exact ⟨_,.E n a d⟩
  | Z s t u => obtain ⟨a,d,e,y,h1,h2,h3⟩ := f; exact ⟨_,.Z a d e h1 h2 h3⟩

theorem say_one {o : Ob (c.P ⊕ c.Q)} {x y : Vert c} (f : c.Say o x) (g : c.Say o y) : x = y := by
  cases f with
  | P v => cases g; rfl
  | E n a d => cases g with | E _ a' d' => exact congrArg _ (c.meetE _ _ n _ _ a d a' d')
  | Z n _ _ a d _ => cases g with | Z _ _ _ a' d' _ => exact congrArg _ (c.meetZ _ _ n _ _ a d a' d')

theorem say_sites {o : Ob (c.P ⊕ c.Q)} {x : Vert c} (f : c.Say o x) (s : c.P ⊕ c.Q) : s ∈ o.sites ↔ c.At s x := by
  cases f with
  | P v => simp [Ob.sites,At]
  | E n a d =>
    simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,At]
    refine ⟨?_,fun q => ?_⟩
    · rintro (rfl|rfl) <;> assumption
    · obtain ⟨t,_,_,all⟩ := c.otherE a
      rcases all s q with q|q
      · exact .inl q
      · exact .inr (q.trans ((all _ d).resolve_left (Ne.symm n)).symm)
  | @Z p q r y n1 n2 n3 a d g =>
    simp only [Ob.sites,List.mem_cons,List.mem_nil_iff,or_false,At]
    refine ⟨?_,fun k => ?_⟩
    · rintro (rfl|rfl|rfl) <;> assumption
    · obtain ⟨l,l1,l2,l3⟩ := listCard c.finOwn fun w => c.z w y
      rw [c.threeOwners] at l2
      have sp := List.subperm_of_subset (l₁ := [p,q,r]) (l₂ := l) (by simp [n1,n2,n3]) (by
        intro w m; simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
        rcases m with rfl|rfl|rfl <;> exact (l3 _).mpr (by assumption))
      have := (sp.perm_of_length_le (by rw [l2]; simp)).mem_iff (a := s) |>.mpr ((l3 s).mpr k)
      simpa using this

theorem link_iff {o o' : Ob (c.P ⊕ c.Q)} {x y : Vert c} (f : c.Say o x) (g : c.Say o' y) :
    (Link c.mates o o' ∨ Link c.mates o' o) ↔ c.Near x y := by
  have pp : ∀ u v : c.P, Link c.mates (.P (.inl u)) (.P (.inl v)) ↔ c.Near (.P u) (.P v) := by
    intro u v
    refine or_congr c.relF' ⟨?_,?_⟩
    · rintro ⟨w,h1,h2⟩
      obtain ⟨_,m,_,rfl,_⟩ := c.relF.mp h1
      exact ⟨m,c.relF'.mp h1,c.relF'.mp h2⟩
    · rintro ⟨m,h1,h2⟩; exact ⟨.inl m,c.relF'.mpr h1,c.relF'.mpr h2⟩
  have mp : ∀ {u : c.P} {s t : c.P ⊕ c.Q} {h : c.E}, s ≠ t → c.e s h → c.e t h → (c.MP (.inl u) s t ↔ c.mate u h) := by
    intro u s t h n a d
    constructor
    · rintro ⟨_,v,h',e,m,a',d'⟩
      obtain rfl := Sum.inl.inj e
      obtain rfl := c.meetE _ _ n _ _ a d a' d'; exact m
    · intro m; exact ⟨n,u,h,rfl,m,a,d⟩
  have pe : ∀ {u : c.P} {s t : c.P ⊕ c.Q} {h : c.E}, s ≠ t → c.e s h → c.e t h → (Link c.mates (.P (.inl u)) (.E s t) ↔ c.Near (.P u) (.E h)) := by
    intro u s t h n a d
    refine or_congr (mp n a d) ⟨?_,?_⟩
    · rintro ⟨w,h1,h2⟩
      obtain ⟨_,m,_,rfl,_⟩ := c.relF.mp h1
      exact ⟨m,c.relF'.mp h1,(mp n a d).mp h2⟩
    · rintro ⟨m,h1,h2⟩; exact ⟨.inl m,c.relF'.mpr h1,(mp n a d).mpr h2⟩
  have ee : ∀ {s t s' t' : c.P ⊕ c.Q} {h h' : c.E}, s ≠ t → c.e s h → c.e t h → s' ≠ t' → c.e s' h' → c.e t' h' →
      (Link c.mates (.E s t) (.E s' t') ↔ c.pair h h') := by
    intro s t s' t' h h' n a d n' a' d'
    constructor
    · rintro ⟨_,_,x,y,q,h1,h2,h3,h4⟩
      obtain rfl := c.meetE _ _ n _ _ a d h1 h2
      obtain rfl := c.meetE _ _ n' _ _ a' d' h3 h4; exact q
    · intro q; exact ⟨n,n',h,h',q,a,d,a',d'⟩
  cases f with
  | P u => cases g with
    | P v => exact (or_congr (pp u v) (pp v u)).trans (or_iff_left_of_imp c.near_symm)
    | E n a d => exact (or_congr (pe n a d) Iff.rfl).trans (or_iff_left fun q => q.elim)
    | Z => exact ⟨fun h => h.elim id id,fun h => h.elim⟩
  | E n a d => cases g with
    | P v => exact (or_congr Iff.rfl (pe n a d)).trans (or_iff_right fun q => q.elim)
    | E n' a' d' => exact (or_congr (ee n a d n' a' d') (ee n' a' d' n a d)).trans (or_iff_left_of_imp (c.pairSymm _ _))
    | Z => exact ⟨fun h => h.elim id id,fun h => h.elim⟩
  | Z => cases g <;> exact ⟨fun h => h.elim id id,fun h => h.elim⟩

/-- The vertex with a given name. -/
noncomputable def nm (o : Ob (c.P ⊕ c.Q)) : Option (Vert c) := if h : ∃ x, c.Say o x then some h.choose else none
theorem nm_eq {o : Ob (c.P ⊕ c.Q)} {x : Vert c} (f : c.Say o x) : c.nm o = some x := by
  have h : ∃ x, c.Say o x := ⟨x,f⟩
  unfold nm; rw [dif_pos h]; exact congrArg _ (c.say_one h.choose_spec f)

/-- The neighbors of a vertex. -/
noncomputable def nbs (x : Vert c) : List (Vert c) := (c.degree_le x).choose

/-- The graph, with new neighbors of degree one that raise the degrees to `5 + b`. -/
def pad : (Option (Vert c) ⊕ (Vert c × ℕ)) → (Option (Vert c) ⊕ (Vert c × ℕ)) → Prop
  | .inl (some x),.inl (some y) => c.graph.Adj x y
  | .inl (some x),.inr (y,k) => x = y ∧ k < 5 + c.b x - (c.nbs x).length
  | _,_ => False

theorem low_b {o : Ob (c.P ⊕ c.Q)} {x : Vert c} (f : c.Say o x) (l : Low c.mates o) : c.b x = 0 := by
  cases f with
  | P v => exact if_neg l
  | @E s t h n a d => exact if_neg fun ⟨v,m⟩ => l (.inl v) ⟨n,v,h,rfl,m,a,d⟩
  | Z => exact l.elim

theorem b_le (x : Vert c) : c.b x ≤ 1 := by cases x <;> simp only [b] <;> try split
                                            all_goals omega

theorem killed (no : ∀ R, ¬ Reducible c.graph c.b R) (R : List (Ob (c.P ⊕ c.Q))) (ne : R ≠ []) (fm : ∀ o ∈ R, Form (W := c.world) c.I o)
    (col : ∀ L : Ob (c.P ⊕ c.Q) → Finset (Fin 5),
      (∀ o ∈ R, ∀ N : List (Option (Vert c) ⊕ (Vert c × ℕ)), (∀ x, c.pad (.inl (c.nm o)) x → x ∈ R.map (fun o => .inl (c.nm o)) ∨ x ∈ N) →
        5 ≤ (L o).card + N.length) →
      ∃ f : Ob (c.P ⊕ c.Q) → Fin 5, ∀ o ∈ R, f o ∈ L o ∧ ∀ o' ∈ R, c.pad (.inl (c.nm o)) (.inl (c.nm o')) → f o ≠ f o') : False := by
  have := c.finVert
  have := Fintype.ofFinite (Vert c)
  let S : Finset (Vert c) := Finset.univ.filter fun x => ∃ o ∈ R, c.nm o = some x
  have mS : ∀ x, x ∈ S ↔ ∃ o ∈ R, c.nm o = some x := fun x => by simp [S]
  have sm : ∀ o ∈ R, ∃ x, c.nm o = some x := fun o m => by obtain ⟨x,f⟩ := c.say_ex (fm o m); exact ⟨x,c.nm_eq f⟩
  refine no S ⟨?_,fun L hL => ?_⟩
  · obtain ⟨o,m⟩ := List.exists_mem_of_ne_nil R ne
    obtain ⟨x,e⟩ := sm o m; exact ⟨x,(mS x).mpr ⟨o,m,e⟩⟩
  · obtain ⟨F,hF⟩ := col (fun o => match c.nm o with | some x => L x | none => Finset.univ) (by
      intro o m N hN
      obtain ⟨x,e⟩ := sm o m
      have xS := (mS x).mpr ⟨o,m,e⟩
      rw [e] at hN ⊢
      dsimp only
      have hx := hL x xS
      obtain ⟨n1,n2,n3⟩ := (c.degree_le x).choose_spec
      change (c.nbs x).Nodup at n1
      change ∀ y, y ∈ c.nbs x ↔ _ at n2
      change (c.nbs x).length ≤ _ at n3
      have out : ((((c.nbs x).filter fun y => decide (y ∉ S)).map fun y => (Sum.inl (some y) : Option (Vert c) ⊕ (Vert c × ℕ))) ++
          (List.range (5 + c.b x - (c.nbs x).length)).map fun k => Sum.inr (x,k)).length ≤ N.length := by
        refine (List.subperm_of_subset (List.nodup_append.mpr ⟨(n1.filter _).map fun a d h => by simpa using h,
          List.nodup_range.map fun a d h => by simpa using h,?_⟩) fun y hy => ?_).length_le
        · intro a ha d hd q
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd; cases q
        · rcases List.mem_append.mp hy with hy|hy
          · obtain ⟨y,hy1,rfl⟩ := List.mem_map.mp hy
            obtain ⟨hy2,hs⟩ := List.mem_filter.mp hy1
            refine (hN (.inl (some y)) ((n2 y).mp hy2)).resolve_left fun q => of_decide_eq_true hs ?_
            obtain ⟨o',m',q⟩ := List.mem_map.mp q
            exact (mS y).mpr ⟨o',m',by simpa using q⟩
          · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
            refine (hN (.inr (x,k)) ⟨rfl,List.mem_range.mp hk⟩).resolve_left fun q => ?_
            obtain ⟨_,_,q⟩ := List.mem_map.mp q; cases q
      rw [List.length_append,List.length_map,List.length_map,List.length_range] at out
      have s1 := List.length_eq_length_filter_add (l := c.nbs x) (fun y => decide (y ∈ S))
      have s2 : ((c.nbs x).filter fun y => !decide (y ∈ S)) = (c.nbs x).filter fun y => decide (y ∉ S) :=
        List.filter_congr fun y _ => (decide_not ..).symm
      rw [s2] at s1
      have s3 : ((c.nbs x).filter fun y => decide (y ∈ S)).length = (S.filter fun u => c.graph.Adj x u).card := by
        rw [← List.toFinset_card_of_nodup (n1.filter _)]
        congr 1; ext y; simp [n2,and_comm]
      omega)
    have ch : ∀ x, ∃ o, x ∈ S → o ∈ R ∧ c.nm o = some x := by
      intro x
      by_cases m : x ∈ S
      · obtain ⟨o,a,d⟩ := (mS x).mp m; exact ⟨o,fun _ => ⟨a,d⟩⟩
      · obtain ⟨o,_⟩ := List.exists_mem_of_ne_nil R ne; exact ⟨o,fun q => absurd q m⟩
    choose g hg using ch
    refine ⟨fun x => F (g x),fun x hx => ?_,fun x hx y hy a => ?_⟩
    · obtain ⟨m,e⟩ := hg x hx
      have := (hF _ m).1; rw [e] at this; exact this
    · obtain ⟨m,e⟩ := hg x hx; obtain ⟨m',e'⟩ := hg y hy
      exact (hF _ m).2 _ m' (by rw [e,e']; exact a)

noncomputable def colors (no : ∀ R, ¬ Reducible c.graph c.b R) : Colors c.mates where
  Z := c.Z
  I := c.I
  cnt s := by
    obtain ⟨l,a,d,e⟩ := listCard c.finZ (c.z s); exact ⟨l,a,d.trans (c.countZ s),e⟩
  tri y := by
    obtain ⟨l,l1,l2,l3⟩ := listCard c.finOwn fun w => c.z w y
    rw [c.threeOwners] at l2
    obtain ⟨p,q,r,rfl⟩ := List.length_eq_three.mp l2
    simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or] at l1
    have lm : ∀ s : c.P ⊕ c.Q, s ∈ [p,q,r] ↔ s = p ∨ s = q ∨ s = r := fun s => by simp
    exact ⟨p,q,r,l1.1.1,l1.1.2,l1.2.1,fun s => (l3 s).symm.trans (lm s)⟩
  two y y' s t a d a' d' n := c.meetZ s t n y y' a d a' d'
  noE y s t a d h := by
    obtain ⟨n,x,e1,e2⟩ := c.relT.mp h; exact c.meetEZ s t n x y e1 e2 a d
  oneC y s t a d hs ht := ((c.F6 s y a hs).1 t d ht).symm
  withC y s a hs := by
    rcases (c.F6 s y a hs).2 with ⟨t,h1,h2⟩|⟨v,_,_,h1,_,h2,_⟩
    · exact ⟨t,h1,.inl h2⟩
    · exact ⟨_,h1,.inr h2⟩
  V := Option (Vert c) ⊕ (Vert c × ℕ)
  v o := .inl (c.nm o)
  adj := c.pad
  irr x h := by
    rcases x with (_|x)|x
    · exact h
    · exact (h : c.graph.Adj x x).ne rfl
    · exact h
  inj o o' f f' e s m := by
    obtain ⟨x,hx⟩ := c.say_ex f; obtain ⟨y,hy⟩ := c.say_ex f'
    rw [c.nm_eq hx,c.nm_eq hy] at e
    have : x = y := by simpa using e
    subst this
    exact (c.say_sites hy s).mpr ((c.say_sites hx s).mp m)
  near o o' f f' h := by
    obtain ⟨x,hx⟩ := c.say_ex f; obtain ⟨y,hy⟩ := c.say_ex f'
    rw [c.nm_eq hx,c.nm_eq hy] at h
    rcases (h : c.graph.Adj x y).2 with ⟨w,a,d⟩|h
    · exact .inl ⟨w,(c.say_sites hx w).mpr a,(c.say_sites hy w).mpr d⟩
    · exact .inr ((c.link_iff hx hy).mpr h)
  adjOf o o' f f' ne h := by
    obtain ⟨x,hx⟩ := c.say_ex f; obtain ⟨y,hy⟩ := c.say_ex f'
    rw [c.nm_eq hx,c.nm_eq hy] at ne ⊢
    refine (show c.graph.Adj x y from ⟨fun q => ne (by rw [q]),?_⟩)
    rcases h with ⟨s,h1,h2⟩|h
    · exact .inl ⟨s,(c.say_sites hx s).mp h1,(c.say_sites hy s).mp h2⟩
    · exact .inr ((c.link_iff hx hy).mp h)
  deg o f := by
    obtain ⟨x,hx⟩ := c.say_ex f
    rw [c.nm_eq hx]
    obtain ⟨n1,n2,n3⟩ := (c.degree_le x).choose_spec
    change ∀ y, y ∈ c.nbs x ↔ _ at n2
    change (c.nbs x).length ≤ _ at n3
    have len : ((c.nbs x).map (fun y => (Sum.inl (some y) : Option (Vert c) ⊕ (Vert c × ℕ))) ++
        (List.range (5 + c.b x - (c.nbs x).length)).map fun k => Sum.inr (x,k)).length = 5 + c.b x := by
      simp only [List.length_append,List.length_map,List.length_range]; omega
    refine ⟨_,fun y h => ?_,by rw [len]; have := c.b_le x; omega,fun l => by rw [len,c.low_b hx l]⟩
    rcases y with (_|y)|⟨y,k⟩
    · exact h.elim
    · exact List.mem_append_left _ (List.mem_map_of_mem ((n2 y).mpr h))
    · obtain ⟨rfl,h⟩ := h; exact List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩)
  kill := c.killed no

end Config

/-- Proposition 15: every configuration whose counts form a row of Table 2 has a reducible set in its graph. -/
theorem finite (c : Config) {r : List ℕ} (hr : r ∈ table) (hc : c.Counts r) : ∃ R, Reducible c.graph c.b R := by
  by_contra no
  push Not at no
  obtain ⟨h1,h2,h3,_,h5⟩ := table_facts.2.2 r hr
  obtain ⟨D,d1,d2⟩ := Search.rows_refuted _ h1
  have n : c.world.n = Search.types (r.take 8) := by
    funext y
    have hF : Nat.card {w // c.ty w = .F} = Search.types (r.take 8) .F := by
      rw [h3]
      have q : r.getD 8 0 = Search.types r .F := by
        have := congrArg (fun l => l.getD 8 0) h2
        have len : (r.take 8).length = 8 := by rw [hc]; rfl
        simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right,len] using this
      rw [← q,hc]; rfl
    change Nat.card {w // c.ty w = y} = _
    cases y
    case F => exact hF
    all_goals rw [hc]; rfl
  have m : c.mates.m = (r.take 8).getD 0 0 := by rw [hc]; rfl
  have ne : Nonempty c.world.S := by
    have := c.finE
    have pos : 0 < Nat.card c.E := by rw [hc] at h5; simpa using h5
    obtain ⟨h⟩ := (Nat.card_pos_iff.mp pos).1
    have := c.twoOwners h
    obtain ⟨w,_⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card {w // c.e w h})).1
    exact ⟨w⟩
  refine Search.refuted (c.colors no) ne (by rw [n]; exact d1) fun d hd φ => ?_
  have q := d2 d hd
  rw [← n,← m] at q
  exact q.sound (c.colors no) φ

end Configurations

section Construction
open Exchange Exchange.Graph Deficits
open Crit (Nor Exch ind_true ind_false)

/-! ### The configuration of `H[K]` (Lemmas 13 and 14) -/

/-- The graph `H[K]`. -/
def HK {V : Type} (G : Exchange.Graph V) (K : V → Prop) : SimpleGraph {x // K x} where
  Adj x y := near G x.1 y.1
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.elim (fun a => .inl (rev a)) fun ⟨w,a,b⟩ => .inr ⟨w,b,a⟩⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

section cards
variable {α β : Type}

theorem cardList {p : α → Prop} {l : List α} (nd : l.Nodup) (m : ∀ x, x ∈ l ↔ p x) : Nat.card {x // p x} = l.length := by
  rw [← List.toFinset_card_of_nodup nd]
  exact Nat.subtype_card _ fun x => by rw [List.mem_toFinset]; exact m x

theorem cardOf {p : α → Prop} {q : β → Prop} (f : α → β) (hf : ∀ x, p x → q (f x)) (inj : ∀ x y, p x → p y → f x = f y → x = y)
    (surj : ∀ y, q y → ∃ x, p x ∧ f x = y) : Nat.card {x // p x} = Nat.card {y // q y} := by
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨f x.1,hf _ x.2⟩) ⟨fun x y h => Subtype.ext (inj _ _ x.2 y.2 (congrArg Subtype.val h)),fun y => ?_⟩)
  obtain ⟨x,a,b⟩ := surj y.1 y.2
  exact ⟨⟨x,a⟩,Subtype.ext b⟩

theorem lenLe (fin : Finite α) {p : α → Prop} {l : List α} (nd : l.Nodup) (m : ∀ x ∈ l, p x) : l.length ≤ Nat.card {x // p x} := by
  obtain ⟨a,_,a2,a3⟩ := listCard fin p
  rw [← a2]; exact (List.subperm_of_subset nd fun x h => (a3 x).mpr (m x h)).length_le

end cards

section conf
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (H : Crit.Exact G i K)
include H

theorem finV (G : Exchange.Graph V) : Finite V := by
  refine Set.finite_univ_iff.mp ((G.vs.toFinset.finite_toSet).subset fun x _ => ?_)
  simpa using inVs G x

theorem cardCount (P : V → Prop) : (Nat.card {x // P x} : Int) = count G P := by
  rw [cardList (l := G.vs.filter fun x => decide (P x)) (H.nd.filter _) (fun x => by simp [inVs G x]),length_filter]; rfl

/-- The owners: those of the vertices of type `P`, and the others. -/
noncomputable def own : {x // PC G i K x} ⊕ {s : Crit.Own H // (Crit.ty H s).isP = false} → Crit.Own H
  | .inl v => (Crit.owner H v.2).choose
  | .inr q => q.1

theorem own_P (v : {x // PC G i K x}) : Nor G i K v.1 (own H (.inl v)).1 ∧ (Crit.ty H (own H (.inl v))).isP = true ∧ Crit.pv H (own H (.inl v)) = v.1 :=
  (Crit.owner H v.2).choose_spec

theorem own_inj {w w' : {x // PC G i K x} ⊕ {s : Crit.Own H // (Crit.ty H s).isP = false}} (h : own H w = own H w') : w = w' := by
  cases w with
  | inl v => cases w' with
    | inl v' => exact congrArg _ (Subtype.ext ((own_P H v).2.2.symm.trans ((congrArg _ h).trans (own_P H v').2.2)))
    | inr q => have a := (own_P H v).2.1; rw [h] at a; exact absurd (a.symm.trans q.2) (by decide)
  | inr q => cases w' with
    | inl v => have a := (own_P H v).2.1; rw [← h] at a; exact absurd (a.symm.trans q.2) (by decide)
    | inr q' => exact congrArg _ (Subtype.ext h)

theorem own_surj (s : Crit.Own H) : ∃ w, own H w = s := by
  by_cases p : (Crit.ty H s).isP = true
  · have n := Crit.isP_nor H p
    let v : {x // PC G i K x} := ⟨Crit.pv H s,n.k,n.p⟩
    exact ⟨.inl v,Crit.pv_inj H (own_P H v).2.1 p (own_P H v).2.2⟩
  · exact ⟨.inr ⟨s,by simpa using p⟩,rfl⟩

theorem cardOwn (q : Crit.Own H → Prop) : Nat.card {w // q (own H w)} = Nat.card {s // q s} :=
  cardOf (own H) (fun _ h => h) (fun _ _ _ _ h => own_inj H h) fun s h => by
    obtain ⟨w,rfl⟩ := own_surj H s; exact ⟨w,h,rfl⟩

theorem relP {u v : {x // PC G i K x}} : Crit.Rel H false (own H (.inl u)) (own H (.inl v)) ↔ G.A u.1 v.1 = 1 := by
  rw [Crit.relF,(own_P H u).2.2,(own_P H v).2.2]
  exact ⟨fun h => h.2.2,fun h => ⟨(own_P H u).2.1,(own_P H v).2.1,h⟩⟩

/-- An inner vertex, as an owner, comes from a vertex of `pi`. -/
theorem fromP {s : Crit.Own H} (p : (Crit.ty H s).isP = true) : ∃ v, own H (.inl v) = s := by
  obtain ⟨w,e⟩ := own_surj H s
  cases w with
  | inl v => exact ⟨v,e⟩
  | inr q => have := q.2; rw [show q.1 = s from e,p] at this; cases this

omit H in
/-- The pairs of good `E`s: adjacent, or with a common nonwhite neighbor. -/
def Pair (_ : Crit.Exact G i K) (x y : {x // EC G i K x}) : Prop := x ≠ y ∧ Crit.Lk (G := G) (i := i) x.1 y.1

theorem two_E (x : {x // EC G i K x}) : ∃ s t : Crit.Own H, s ≠ t ∧ G.A s.1 x.1 = 1 ∧ G.A t.1 x.1 = 1 ∧
    ∀ u : Crit.Own H, G.A u.1 x.1 = 1 → u = s ∨ u = t := by
  obtain ⟨f,s,t,tr,jf,st⟩ := Crit.ends H x.2
  refine ⟨s,t,st,rev tr.xb,rev tr.xc,fun u h => ?_⟩
  rcases tr.casesOf (rev h) with q|q|q
  · have := u.2.1; rw [q] at this; omega
  · exact .inl (Subtype.ext q)
  · exact .inr (Subtype.ext q)

theorem mp_of {v : {x // PC G i K x}} {x : {x // EC G i K x}} (m : G.A v.1 x.1 = 1) {s t : Crit.Own H} (st : s ≠ t) (a : G.A s.1 x.1 = 1)
    (d : G.A t.1 x.1 = 1) : Crit.MP H (own H (.inl v)) s t :=
  ⟨(own_P H v).2.1,st,x.1,x.2,by rw [(own_P H v).2.2]; exact m,a,d⟩

theorem of_mp {u s t : Crit.Own H} {x : V} (e : EC G i K x) (st : s ≠ t) (a : G.A s.1 x = 1) (d : G.A t.1 x = 1) (m : Crit.MP H u s t) :
    ∃ v : {x // PC G i K x}, u = own H (.inl v) ∧ G.A v.1 x = 1 := by
  obtain ⟨p,_,y,_,uy,sy,ty⟩ := m
  obtain rfl := Crit.meet H st a d sy ty
  obtain ⟨v,rfl⟩ := fromP H p
  exact ⟨v,rfl,by rw [← (own_P H v).2.2]; exact uy⟩

theorem mate_nP {v : {x // PC G i K x}} {x : {x // EC G i K x}} (m : G.A v.1 x.1 = 1) : G.nP i v.1 = 1 ∧ G.nP i x.1 = 1 := by
  have := Crit.mateB H (own_P H v).2.1 x.2 (by rw [(own_P H v).2.2]; exact m)
  rwa [(own_P H v).2.2] at this

/-- Two paired vertices with their owners. -/
theorem pair_me {x y : {x // EC G i K x}} (p : Pair H x y) {s t a b : Crit.Own H} (st : s ≠ t) (ab : a ≠ b) (h1 : G.A s.1 x.1 = 1)
    (h2 : G.A t.1 x.1 = 1) (h3 : G.A a.1 y.1 = 1) (h4 : G.A b.1 y.1 = 1) : Crit.ME H s t a b :=
  ⟨st,ab,x.1,y.1,x.2,y.2,fun q => p.1 (Subtype.ext q),p.2,h1,h2,h3,h4⟩

theorem pair_symm {x y : {x // EC G i K x}} (p : Pair H x y) : Pair H y x := ⟨p.1.symm,Crit.lkS H p.2⟩

theorem pair_good {x y : {x // EC G i K x}} (p : Pair H x y) (v : {x // PC G i K x}) : G.A v.1 x.1 ≠ 1 := by
  intro m
  obtain ⟨s,t,st,h1,h2,_⟩ := two_E H x; obtain ⟨a,b,ab,h3,h4,_⟩ := two_E H y
  exact Crit.mE_not H (pair_me H p st ab h1 h2 h3 h4) _ (mp_of H m st h1 h2)

theorem pair_one {x y z : {x // EC G i K x}} (p : Pair H x y) (q : Pair H x z) : y = z := by
  obtain ⟨s,t,st,h1,h2,_⟩ := two_E H x; obtain ⟨a,b,ab,h3,h4,_⟩ := two_E H y; obtain ⟨c,d,cd,h5,h6,_⟩ := two_E H z
  rcases Crit.mE_uniq H (pair_me H p st ab h1 h2 h3 h4) (pair_me H q st cd h1 h2 h5 h6) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Subtype.ext (Crit.meet H ab h3 h4 h5 h6)
  · exact Subtype.ext (Crit.meet H ab h3 h4 h6 h5)

theorem pair_ex (x : {x // EC G i K x}) (no : ∀ v : {x // PC G i K x}, G.A v.1 x.1 ≠ 1) :
    ∃ y, Pair H x y ∧ ∀ s : Crit.Own H, G.A s.1 x.1 = 1 → G.A s.1 y.1 ≠ 1 := by
  obtain ⟨s,t,st,h1,h2,all⟩ := two_E H x
  obtain ⟨a,b,⟨_,ab,x',y,ex,ey,ne,l,h1',h2',h3,h4⟩,_,_,n1,n2,n3,n4⟩ := Crit.mE_ex H ((Crit.relT H).mpr ⟨st,x.1,x.2,h1,h2⟩) fun u m => by
    obtain ⟨v,_,q⟩ := of_mp H x.2 st h1 h2 m; exact no v q
  obtain rfl := Crit.meet H st h1 h2 h1' h2'
  refine ⟨⟨y,ey⟩,⟨fun q => ne (congrArg Subtype.val q),l⟩,fun u hu hy => ?_⟩
  obtain ⟨c,d,cd,c1,c2,all'⟩ := two_E H ⟨y,ey⟩
  have o : ∀ u : Crit.Own H, G.A u.1 y = 1 → u = a ∨ u = b := by
    intro u h
    have := all' u h; have ha := all' a h3; have hb := all' b h4
    rcases this with rfl|rfl <;> rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact .inl rfl | exact .inr rfl | exact absurd rfl ab
  rcases all u hu with rfl|rfl <;> rcases o _ hy with rfl|rfl
  exacts [n1 rfl,n2 rfl,n3 rfl,n4 rfl]

omit H in
theorem exchL {t : Search.Ty} (p : t.isP = true) (n : t ≠ .X) : t = .T ∨ t = .L := by
  cases t <;> simp_all [Search.Ty.isP]

/-- The configuration of an exactly counted critical set. -/
noncomputable def conf : Config where
  P := {x // PC G i K x}
  Q := {s : Crit.Own H // (Crit.ty H s).isP = false}
  E := {x // EC G i K x}
  Z := {x // ZC G i K x}
  finP := by have := finV H G; infer_instance
  finQ := by have := finV H G; infer_instance
  finE := by have := finV H G; infer_instance
  finZ := by have := finV H G; infer_instance
  pi := { Adj := fun u v => G.A u.1 v.1 = 1, symm := ⟨fun _ _ h => rev h⟩, loopless := ⟨fun _ h => adjNe h rfl⟩ }
  ty w := Crit.ty H (own H w)
  tyP v := (own_P H v).2.1
  tyQ q := q.2
  degree v := by
    obtain ⟨l,l1,l2,l3⟩ := Crit.relNb H false (own H (.inl v))
    refine Eq.trans ?_ ((cardList l1 l3).trans l2)
    exact cardOf (fun u => own H (.inl u)) (fun u h => (relP H).mpr h) (fun _ _ _ _ h => Sum.inl.inj (own_inj H h)) fun s h => by
      obtain ⟨u,rfl⟩ := fromP H ((Crit.relF H).mp h).2.1; exact ⟨u,(relP H).mp h,rfl⟩
  noTriangle u v w a b c := by
    have := H.clear u.2.1 _ _ a c
    have : G.A v.1 w.1 = 1 := b
    omega
  noSquare u v a b n h1 h2 h3 h4 := Subtype.ext (H.geo.square _ _ _ _ (fun q => n (Subtype.ext q)) h1 h3 h2 h4)
  e w h := G.A (own H w).1 h.1 = 1
  z w y := G.A (own H w).1 y.1 = 1
  twoOwners h := by
    obtain ⟨s,t,st,a,b,all⟩ := two_E H h
    rw [cardOwn H fun s => G.A s.1 h.1 = 1]
    exact cardList (l := [s,t]) (by simp [st]) fun u => ⟨fun m => by simp only [List.mem_cons,List.mem_nil_iff,or_false] at m; rcases m with rfl|rfl <;> assumption,fun m => by simpa using all u m⟩
  threeOwners y := by
    obtain ⟨a,b,c,t,ab,ac,bc⟩ := Crit.frame3 H y.2
    rw [cardOwn H fun s => G.A s.1 y.1 = 1]
    refine cardList (l := [a,b,c]) (by simp [ab,ac,bc]) fun u => ⟨fun m => ?_,fun m => ?_⟩
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at m; rcases m with rfl|rfl|rfl
      exacts [rev t.xa,rev t.xb,rev t.xc]
    · have := (t.casesOf (rev m)).imp Subtype.ext fun h => h.imp Subtype.ext Subtype.ext
      simpa using this
  countE w := by
    obtain ⟨l,l1,l2,l3⟩ := Crit.listOf H (EC G i K) (own H w).1
    have q := (Crit.sums H (own H w)).1
    rw [← l2] at q
    refine Eq.trans ?_ ((cardList l1 l3).trans (by exact_mod_cast q))
    exact cardOf Subtype.val (fun x h => ⟨x.2,h⟩) (fun _ _ _ _ h => Subtype.ext h) fun x h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  countZ w := by
    obtain ⟨l,l1,l2,l3⟩ := Crit.listOf H (ZC G i K) (own H w).1
    have q := (Crit.sums H (own H w)).2.1
    rw [← l2] at q
    refine Eq.trans ?_ ((cardList l1 l3).trans (by exact_mod_cast q))
    exact cardOf Subtype.val (fun x h => ⟨x.2,h⟩) (fun _ _ _ _ h => Subtype.ext h) fun x h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  meetE w w' n h h' a b c d := Subtype.ext (Crit.meet H (fun q => n (own_inj H q)) a b c d)
  meetZ w w' n h h' a b c d := Subtype.ext (Crit.meet H (fun q => n (own_inj H q)) a b c d)
  meetEZ w w' n h y a b c d := by
    have := Crit.meet H (fun q => n (own_inj H q)) a b c d
    have h1 := h.2.2; have h2 := y.2.2; rw [this] at h1; omega
  mate v h := G.A v.1 h.1 = 1
  mateEnd v h m x := by
    have a := (mate_nP H m).1
    have b := Crit.nPval H (own_P H v).2.1
    rw [(own_P H v).2.2,x,a] at b
    exact absurd b (by decide)
  mateEx v x := by
    have c := Crit.class_ H (own H (.inl v))
    rw [(own_P H v).2.2] at c
    have t : TC G i K v.1 := (exchL (own_P H v).2.1 x).elim (fun q => (c.1.mp q).2.1) fun q => (c.2.1.mp q).2.1
    obtain ⟨y,a,e,_⟩ := tMate H.core t
    exact ⟨⟨y,e⟩,a⟩
  mateOne v h h' a b := Subtype.ext (Crit.mateE H (own_P H v).2.1 h.2 h'.2 (by rw [(own_P H v).2.2]; exact a) (by rw [(own_P H v).2.2]; exact b))
  mateInj v v' h a b := Subtype.ext (eUnique H.core h.2.2 a b (H.core.sub _ v.2.1) (H.core.sub _ v'.2.1))
  pair := Pair H
  pairSymm _ _ := pair_symm H
  pairGood h h' p := ⟨p.1,pair_good H p⟩
  pairEx h no := by obtain ⟨y,p,_⟩ := pair_ex H h no; exact ⟨y,p⟩
  pairOne _ _ _ := pair_one H
  mateApart v h m := by
    obtain ⟨s,t,st,a,b,all⟩ := two_E H h
    have key : ∀ u : Crit.Own H, G.A u.1 h.1 = 1 → u ≠ own H (.inl v) ∧ ¬ Crit.Rel H false (own H (.inl v)) u := by
      intro u hu
      rcases all u hu with rfl|rfl
      · have := Crit.mateSide H (mp_of H m st a b); exact ⟨this.1,this.2.1⟩
      · have := Crit.mateSide H (mp_of H m st.symm b a); exact ⟨this.1,this.2.1⟩
    exact ⟨fun q => (key _ q).1 rfl,fun u vu q => (key _ q).2 ((relP H).mpr vu)⟩
  pairApart h h' p w a := by
    obtain ⟨y,p',q⟩ := pair_ex H h (pair_good H p)
    obtain rfl := pair_one H p p'
    exact q _ a
  F1 w w' h n a b tB := by
    have := Crit.noB H (fun q => n (own_inj H q.symm)) h.2 b a tB
    exact ⟨this.2.2.1,this.1,this.2.1,fun ⟨v,m⟩ => this.2.2.2 (mate_nP H m).2⟩
  F2 v v' h n a b := by
    have ne : own H (.inl v) ≠ own H (.inl v') := fun q => n (Sum.inl.inj (own_inj H q))
    have pv := (own_P H v).2.1; have pv' := (own_P H v').2.1
    refine ⟨?_,fun ⟨u,m⟩ nl => ?_⟩
    · by_cases ll : Crit.ty H (own H (.inl v)) = .L ∧ Crit.ty H (own H (.inl v')) = .L
      · exact .inl ll
      · rcases (Crit.world H).own _ _ ((Crit.relT H).mpr ⟨ne,h.1,h.2,a,b⟩) pv pv' ll with ⟨q,q'⟩|⟨_,q,u,ux,q1,q2⟩
        · exact .inr (.inl ⟨(relP H).mp q,q'⟩)
        · obtain ⟨m,rfl⟩ := fromP H ((Crit.relF H).mp q1).2.1
          exact .inr (.inr ⟨⟨m,(relP H).mp q1,(relP H).mp q2⟩,q⟩)
    · have := Crit.mateBoth H (mp_of H m ne a b) pv pv' nl
      exact ⟨(relP H).mp this.1,this.2⟩
  F3 v q h es a m b := by
    obtain ⟨u,m⟩ := m
    refine (Crit.mateSide H (mp_of H m (fun k => by cases own_inj H k) a b)).2.2.2.1 es q.2
  F4 v es := by
    obtain ⟨a,a1,a2,a3⟩ := listCard (by have := finV H G; infer_instance) fun h : {x // EC G i K x} => G.A (own H (.inl v)).1 h.1 = 1 ∧ ∃ u : {x // PC G i K x}, G.A u.1 h.1 = 1
    have sp := fun h : {x // EC G i K x} => fun m : h ∈ a => Crit.oth_spec H h.2 ((a3 h).mp m).1
    obtain ⟨l,l1,l2,l3⟩ := Crit.mateCap H es (a.map fun h => Crit.oth H (own H (.inl v)) h.1) (List.Nodup.map_on (fun x hx y hy e => by
        have q := sp x hx; have q' := sp y hy
        rw [← e] at q'
        exact Subtype.ext (Crit.meet H q.1.symm ((a3 x).mp hx).1 q.2.1 ((a3 y).mp hy).1 q'.2.1)) a1) (fun t m => by
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp m
      obtain ⟨k,u,m⟩ := (a3 h).mp hh
      exact ⟨_,mp_of H m (sp h hh).1.symm k (sp h hh).2.1⟩)
    rw [List.length_map,a2] at l2
    refine l2.trans ((lenLe (by have := finV H G; infer_instance) l1 l3).trans (le_of_eq ?_))
    exact (cardOf (fun u => own H (.inl u)) (fun u h => ⟨h.2,(relP H).mpr h.1⟩) (fun _ _ _ _ h => Sum.inl.inj (own_inj H h)) fun s h => by
      obtain ⟨u,rfl⟩ := fromP H ((Crit.relF H).mp h.2).2.1; exact ⟨u,⟨(relP H).mp h.2,h.1⟩,rfl⟩).symm
  F5 v u h tv m tu a := by
    obtain ⟨s,t,st,h1,h2,all⟩ := two_E H h
    have key : ∃ t', own H (.inl u) ≠ t' ∧ G.A t'.1 h.1 = 1 := by
      rcases all _ a with q|q
      · exact ⟨t,by rw [q]; exact st,h2⟩
      · exact ⟨s,by rw [q]; exact st.symm,h1⟩
    obtain ⟨t',n,b⟩ := key
    obtain ⟨m',_,q1,q2⟩ := (Crit.mateSide H (mp_of H m n a b)).2.2.2.2 tv tu
    obtain ⟨m',rfl⟩ := fromP H ((Crit.relF H).mp q1).2.1
    exact ⟨m',(relP H).mp q2,(relP H).mp q1⟩
  F6 w y a c := by
    refine ⟨fun w' a' c' => own_inj H ((Crit.named H).oneC y _ _ a' a c' c),?_⟩
    obtain ⟨p,q,t1,h1,h2⟩ := Crit.atC H c y.2 a
    obtain ⟨u,m,t,iw,iu,im⟩ := H.frameZ y.2 (rev a)
    let u' : Crit.Own H := ⟨u,Crit.site iu (rev t.xb) y.2.1⟩
    let m' : Crit.Own H := ⟨m,Crit.site im (rev t.xc) y.2.1⟩
    by_cases ua : Crit.ty H u' = .A
    · obtain ⟨x,hx⟩ := own_surj H u'
      exact .inl ⟨x,by rw [hx]; exact rev t.xb,by rw [hx]; exact ua⟩
    by_cases ma : Crit.ty H m' = .A
    · obtain ⟨x,hx⟩ := own_surj H m'
      exact .inl ⟨x,by rw [hx]; exact rev t.xc,by rw [hx]; exact ma⟩
    obtain ⟨x1,x2,tu⟩ := first H.geo (rev t.xb)
    obtain ⟨y1,y2,tm⟩ := first H.geo (rev t.xc)
    obtain ⟨v,v',k,n,tv,n',tv',ne,xk,vk,vk'⟩ := H.withC y.2 t iw iu im t1 h1 h2 tu tm (H.all u'.2 tu.xb) (H.all u'.2 tu.xc) (H.all m'.2 tm.xb) (H.all m'.2 tm.xc)
      (fun q => ua (Crit.isA H (s := u') y.2 tu q.1 q.2)) (fun q => ma (Crit.isA H (s := m') y.2 tm q.1 q.2))
    have np := Crit.nor_isP H (s := u') n; have np' := Crit.nor_isP H (s := m') n'
    have e1 : own H (.inl ⟨v,n.k,n.p⟩) = u' := Crit.pv_inj H (own_P H _).2.1 np.1 ((own_P H _).2.2.trans np.2.symm)
    have e2 : own H (.inl ⟨v',n'.k,n'.p⟩) = m' := Crit.pv_inj H (own_P H _).2.1 np'.1 ((own_P H _).2.2.trans np'.2.symm)
    exact .inr ⟨⟨v,n.k,n.p⟩,⟨v',n'.k,n'.p⟩,fun q => ne (congrArg Subtype.val q),by rw [e1]; exact rev t.xb,by rw [e2]; exact rev t.xc,
      by rw [e1]; exact (Crit.class_ H u').1.mpr ⟨np.1,by rw [np.2]; exact tv⟩,
      by rw [e2]; exact (Crit.class_ H m').1.mpr ⟨np'.1,by rw [np'.2]; exact tv'⟩,⟨k,xk.1⟩,vk,vk'⟩

end conf

end Construction

section Reducibility
open Exchange Exchange.Graph Deficits
open Crit (Nor Exch ind_true ind_false)

section iso
variable {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (H : Crit.Exact G i K)
include H

/-- The vertices of the configuration are those of `K`. -/
def toK : Config.Vert (conf H) → {x // K x}
  | .P v => ⟨v.1,v.2.1⟩ | .E h => ⟨h.1,h.2.1⟩ | .Z y => ⟨y.1,y.2.1⟩

theorem toK_bij : Function.Bijective (toK H) := by
  constructor
  · intro x y h
    have h := congrArg Subtype.val h
    cases x with
    | P x => cases y with
      | P y => exact congrArg _ (Subtype.ext h)
      | E y => have h1 := x.2.2; have h2 := y.2.2; rw [show x.1 = y.1 from h] at h1; omega
      | Z y => have h1 := x.2.2; have h2 := y.2.2; rw [show x.1 = y.1 from h] at h1; omega
    | E x => cases y with
      | P y => have h1 := x.2.2; have h2 := y.2.2; rw [show x.1 = y.1 from h] at h1; omega
      | E y => exact congrArg _ (Subtype.ext h)
      | Z y => have h1 := x.2.2; have h2 := y.2.2; rw [show x.1 = y.1 from h] at h1; omega
    | Z x => cases y with
      | P y => have h1 := x.2.2; have h2 := y.2.2; rw [show x.1 = y.1 from h] at h1; omega
      | E y => have h1 := x.2.2; have h2 := y.2.2; rw [show x.1 = y.1 from h] at h1; omega
      | Z y => exact congrArg _ (Subtype.ext h)
  · rintro ⟨x,k⟩
    have p := palette H.val x
    have := H.core.sub x k
    have c : G.paint i x = 0 ∨ G.paint i x = 1 ∨ G.paint i x = 2 := by omega
    rcases c with c|c|c
    exacts [⟨.Z ⟨x,k,c⟩,rfl⟩,⟨.E ⟨x,k,c⟩,rfl⟩,⟨.P ⟨x,k,c⟩,rfl⟩]

/-- `w` is an owner of a vertex if they are adjacent. -/
theorem at_iff (w) (x : Config.Vert (conf H)) : (conf H).At w x ↔ G.A (own H w).1 (toK H x).1 = 1 := by
  cases x with
  | P v =>
    have n := (own_P H v).1
    constructor
    · rintro rfl; exact n.own
    · intro h; exact own_inj H (Subtype.ext (H.same n (own H w).2.1 h))
  | E h => exact Iff.rfl
  | Z y => exact Iff.rfl

/-- A nonwhite vertex between a vertex of type `P` and another one is of type `P` in `K`. -/
theorem between (v : {x // PC G i K x}) {a y : V} (ia : i a = 0) (va : G.A v.1 a = 1) (ya : G.A y a = 1) (iy : i y = 0) (ne : v.1 ≠ y) :
    PC G i K a := by
  have e := (own_P H v).2.2
  obtain ⟨u,pu,rfl⟩ := Crit.between H (own_P H v).2.1 ia (by rw [e]; exact va) ya iy (by rw [e]; exact ne)
  exact ⟨(Crit.isP_nor H pu).k,(Crit.isP_nor H pu).p⟩

theorem near_iff (x y : Config.Vert (conf H)) (ne : (toK H x).1 ≠ (toK H y).1) :
    Crit.Lk (G := G) (i := i) (toK H x).1 (toK H y).1 ↔ (conf H).Near x y := by
  have pe : ∀ (v : {x // PC G i K x}) (h : {x // EC G i K x}), v.1 ≠ h.1 → (Crit.Lk (G := G) (i := i) v.1 h.1 ↔
      G.A v.1 h.1 = 1 ∨ ∃ u : {x // PC G i K x}, G.A v.1 u.1 = 1 ∧ G.A u.1 h.1 = 1) := by
    intro v h ne
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨a,ia,va,ha⟩
      exact ⟨⟨a,between H v ia va ha (H.core.sub _ h.2.1) ne⟩,va,rev ha⟩
    · rintro ⟨u,a,b⟩; exact ⟨u.1,H.core.sub _ u.2.1,a,rev b⟩
  have z : ∀ (y : {x // ZC G i K x}) (x : V), i x = 0 → ¬ Crit.Lk (G := G) (i := i) x y.1 := by
    rintro y x ix (h|⟨a,ia,_,h⟩)
    · have := Crit.noNon H y.2 (rev h); omega
    · have := Crit.noNon H y.2 h; omega
  have sw : ∀ {x y : V}, Crit.Lk (G := G) (i := i) x y ↔ Crit.Lk (G := G) (i := i) y x := ⟨Crit.lkS H,Crit.lkS H⟩
  cases x with
  | P v => cases y with
    | P u =>
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨a,ia,va,ua⟩
        exact ⟨⟨a,between H v ia va ua (H.core.sub _ u.2.1) ne⟩,va,rev ua⟩
      · rintro ⟨m,a,b⟩; exact ⟨m.1,H.core.sub _ m.2.1,a,rev b⟩
    | E h => exact pe v h ne
    | Z y => exact iff_of_false (z y _ (H.core.sub _ v.2.1)) id
  | E h => cases y with
    | P u => exact sw.trans (pe u h ne.symm)
    | E h' => exact ⟨fun l => ⟨fun q => ne (by rw [q]),l⟩,fun p => p.2⟩
    | Z y => exact iff_of_false (z y _ (H.core.sub _ h.2.1)) id
  | Z w => cases y with
    | P u => exact iff_of_false (fun l => z w _ (H.core.sub _ u.2.1) (sw.mp l)) id
    | E h => exact iff_of_false (fun l => z w _ (H.core.sub _ h.2.1) (sw.mp l)) id
    | Z y => exact iff_of_false (z y _ (H.core.sub _ w.2.1)) id

/-- `H[K]` is the graph of the configuration. -/
noncomputable def isoK : HK G K ≃g (conf H).graph :=
  RelIso.symm {
    toEquiv := Equiv.ofBijective (toK H) (toK_bij H)
    map_rel_iff' := by
      intro x y
      change near G (toK H x).1 (toK H y).1 ↔ x ≠ y ∧ ((∃ w, (conf H).At w x ∧ (conf H).At w y) ∨ (conf H).Near x y)
      have ne : (toK H x).1 ≠ (toK H y).1 ↔ x ≠ y := not_congr ⟨fun q => (toK_bij H).1 (Subtype.ext q),fun q => by rw [q]⟩
      constructor
      · rintro ⟨n,l⟩
        refine ⟨ne.mp n,?_⟩
        by_cases w : ∃ w, i w = 1 ∧ G.A (toK H x).1 w = 1 ∧ G.A (toK H y).1 w = 1
        · obtain ⟨w,iw,a,b⟩ := w
          obtain ⟨o,ho⟩ := own_surj H ⟨w,Crit.site iw (rev a) (toK H x).2⟩
          exact .inl ⟨o,(at_iff H o x).mpr (by rw [ho]; exact rev a),(at_iff H o y).mpr (by rw [ho]; exact rev b)⟩
        · refine .inr ((near_iff H x y n).mp ?_)
          rcases l with l|⟨a,xa,ya⟩
          · exact .inl l
          · exact .inr ⟨a,by have := flags H.val a; by_contra q; exact w ⟨a,by omega,xa,ya⟩,xa,ya⟩
      · rintro ⟨n,l⟩
        have n := ne.mpr n
        refine ⟨n,?_⟩
        rcases l with ⟨w,a,b⟩|l
        · exact .inr ⟨(own H w).1,rev ((at_iff H w x).mp a),rev ((at_iff H w y).mp b)⟩
        · exact ((near_iff H x y n).mpr l).imp id fun ⟨f,_,q⟩ => ⟨f,q⟩ }

/-- The counts of the configuration. -/
theorem conf_counts {e t l x z A B C S : ℕ} (ee : count G (EC G i K) = e) (et : count G (tight G i K) = t) (el : count G (loose G i K) = l)
    (ex : count G (XC G i K) = x) (ez : count G (ZC G i K) = z) (eA : count G (Crit.tA G i K) = A) (eB : count G (Crit.tB G i K) = B)
    (eC : count G (Crit.tC G i K) = C) (eS : count G (Crit.tF G i K) = S) : (conf H).Counts [e,t,l,x,z,A,B,C,S] := by
  have n : ∀ y, Nat.card {w // (conf H).ty w = y} = Crit.num H y := by
    intro y
    obtain ⟨l,l1,l2,l3⟩ := (Crit.world H).cnt y
    exact (cardOwn H fun s => Crit.ty H s = y).trans ((cardList l1 l3).trans l2)
  have q := Crit.nums H
  have cE : Nat.card (conf H).E = e := by have := cardCount H (EC G i K); rw [ee] at this; exact_mod_cast this
  have cZ : Nat.card (conf H).Z = z := by have := cardCount H (ZC G i K); rw [ez] at this; exact_mod_cast this
  rw [et,el,ex,eA,eB,eC,eS] at q
  unfold Config.Counts
  rw [cE,cZ,n,n,n,n,n,n,n]
  congr <;> omega

end iso

theorem counted {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (M : IsMin G i K) (nd : G.vs.Nodup) (n9 : 9 ≤ count G K)
    (dn : 5 * d G K ≤ 2 * count G K + 8) :
    ∃ (c : Config) (r : List ℕ), r ∈ table ∧ c.Counts r ∧ Nonempty (HK G K ≃g c.graph) ∧
      ∀ x, Nat.card {y // c.graph.Adj x y} ≤ 5 + c.b x := by
  obtain ⟨de,m,_,r0,_,e,t,l,x,z,A,B,C,S,mem,ee,et,el,ex,ez,eA,eB,eC,eS⟩ := rows_of M n9 dn
  obtain ⟨o1,o2,o3,o4⟩ := owner_counts M.isCore
  rw [o1] at eA; rw [o2] at eB; rw [o3] at eC; rw [o4] at eS
  let H : Crit.Exact G i K := ⟨M.toCrit,m,r0,de,nd⟩
  refine ⟨conf H,_,mem,conf_counts H ee et el ex ez eA eB eC eS,⟨isoK H⟩,fun x => ?_⟩
  obtain ⟨N,n1,n2,n3⟩ := (conf H).degree_le x
  rw [cardList n1 n2]; exact n3

/-- Lemma 13. The degree in the graph is at most six at inner vertices, bad `E`s and `Z`s, and at most five at the other vertices. -/
theorem config {V : Type} [Fintype V] {Γ : SimpleGraph V} (l : Least Γ) (kostochka_yancey : KostochkaYanceyStatement) {i : V → Int}
    {K : V → Prop} (M : IsMin l.X i K) :
    ∃ (c : Config) (r : List ℕ), r ∈ table ∧ c.Counts r ∧ Nonempty (HK l.X K ≃g c.graph) ∧
      ∀ x, Nat.card {y // c.graph.Adj x y} ≤ 5 + c.b x := by
  obtain ⟨a,b,_⟩ := density l kostochka_yancey M
  exact counted M l.nodup a b

/-- Lemma 14: if `H[K]` is the graph of a configuration, then it has no reducible set. -/
theorem reducible {V : Type} {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (M : IsMin G i K) (c : Config) (φ : HK G K ≃g c.graph)
    (R : Finset (Config.Vert c)) : ¬ Reducible c.graph c.b R := by
  rintro ⟨⟨x0,h0⟩,red⟩
  let g : Config.Vert c → V := fun x => (φ.symm x).1
  have gK : ∀ x, K (g x) := fun x => (φ.symm x).2
  have ginj : ∀ {x y}, g x = g y → x = y := fun h => φ.symm.injective (Subtype.ext h)
  have edge : ∀ x y, Lists.Edge G K (g x) (g y) ↔ c.graph.Adj x y := fun x y =>
    ⟨fun e => φ.symm.map_rel_iff.mp e.2.2,fun a => ⟨gK x,gK y,φ.symm.map_rel_iff.mpr a⟩⟩
  have gsurj : ∀ y, K y → ∃ x, g x = y := fun y k => ⟨φ ⟨y,k⟩,congrArg Subtype.val (φ.symm_apply_apply ⟨y,k⟩)⟩
  let t : List V := R.toList.map g
  have mt : ∀ x, g x ∈ t ↔ x ∈ R := fun x => by
    constructor
    · intro m; obtain ⟨y,hy,e⟩ := List.mem_map.mp m; rw [← ginj e]; exact Finset.mem_toList.mp hy
    · intro m; exact List.mem_map_of_mem (Finset.mem_toList.mpr m)
  obtain ⟨f,hf⟩ := M.crit.rest (t := t) (gK x0) ((mt x0).mpr h0)
  obtain ⟨L,mL⟩ : ∃ L : Config.Vert c → Finset (Fin 5), ∀ x a, a ∈ L x ↔ Lists.Free G K t f (g x) a :=
    ⟨fun x => Finset.univ.filter fun a => Lists.Free G K t f (g x) a,fun x a => by simp⟩
  obtain ⟨F,F1,F2⟩ := red L (by
    intro x hx
    obtain ⟨N,n1,n2,n3⟩ := c.degree_le x
    have cov : (Finset.univ : Finset (Fin 5)) ⊆ L x ∪
        ((N.filter fun y => decide (y ∉ R)).map fun y => f (g y)).toFinset := by
      intro a _
      rw [Finset.mem_union]
      by_cases q : Lists.Free G K t f (g x) a
      · exact .inl ((mL x a).mpr q)
      · right
        unfold Lists.Free at q
        push Not at q
        obtain ⟨y,⟨e,ny⟩,rfl⟩ := q
        obtain ⟨y,rfl⟩ := gsurj y e.2.1
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨(n2 y).mpr ((edge x y).mp e),decide_eq_true fun q => ny ((mt y).mpr q)⟩,rfl⟩
    have c1 := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
    have c3 := List.toFinset_card_le ((N.filter fun y => decide (y ∉ R)).map fun y => f (g y))
    rw [List.length_map] at c3
    rw [Finset.card_univ,Fintype.card_fin] at c1
    have s1 := List.length_eq_length_filter_add (l := N) (fun y => decide (y ∈ R))
    have s2 : (N.filter fun y => !decide (y ∈ R)) = N.filter fun y => decide (y ∉ R) := List.filter_congr fun y _ => (decide_not ..).symm
    rw [s2] at s1
    have s3 : (N.filter fun y => decide (y ∈ R)).length = (R.filter fun u => c.graph.Adj x u).card := by
      rw [← List.toFinset_card_of_nodup (n1.filter _)]
      congr 1; ext y; simp [n2,and_comm]
    have fin : (R.filter fun u => c.graph.Adj x u).card - c.b x ≤ (L x).card := by omega
    convert fin)
  refine Lists.extend M.crit hf (fun y => if k : K y then F (φ ⟨y,k⟩) else 0) (fun u mu => ?_) (fun u mu v mv e => ?_)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mu
    have e : φ ⟨g x,gK x⟩ = x := φ.apply_symm_apply x
    rw [dif_pos (gK x),e]
    exact (mL x _).mp (F1 x (Finset.mem_toList.mp hx))
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mv
    have e1 : φ ⟨g x,gK x⟩ = x := φ.apply_symm_apply x
    have e2 : φ ⟨g y,gK y⟩ = y := φ.apply_symm_apply y
    rw [dif_pos (gK x),dif_pos (gK y),e1,e2]
    exact F2 x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) ((edge x y).mp e)

end Reducibility

/-- A minimal counterexample leads to a contradiction, by Lemmas 11, 13 and 14 and Proposition 15. -/
theorem no_counterexample {V : Type} [Fintype V] {Γ : SimpleGraph V} (kostochka_yancey : KostochkaYanceyStatement) (l : Least Γ) : False := by
  obtain ⟨i,S⟩ := setting_exists l
  obtain ⟨K,M⟩ := minimal_exists l S
  obtain ⟨c,r,mem,counts,⟨φ⟩,_⟩ := config l kostochka_yancey M
  obtain ⟨R,red⟩ := finite c mem counts
  exact reducible M c φ R red

end SubcubicPacking.Paper

/-! ### Axioms -/

/--
info: 'SubcubicPacking.Paper.basic_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.basic_a

/--
info: 'SubcubicPacking.Paper.basic_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.basic_b

/--
info: 'SubcubicPacking.Paper.IsCore.core_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.core_a

/--
info: 'SubcubicPacking.Paper.IsCore.core_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.core_b

/--
info: 'SubcubicPacking.Paper.IsCore.core_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.core_c

/--
info: 'SubcubicPacking.Paper.IsCore.inactive_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.inactive_a

/--
info: 'SubcubicPacking.Paper.IsCore.inactive_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.inactive_b

/--
info: 'SubcubicPacking.Paper.IsCore.pp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.pp

/--
info: 'SubcubicPacking.Paper.IsCore.share_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.share_a

/--
info: 'SubcubicPacking.Paper.IsCore.share_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.share_b

/--
info: 'SubcubicPacking.Paper.IsCore.share_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsCore.share_c

/--
info: 'SubcubicPacking.Paper.IsMin.adjacent_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsMin.adjacent_a

/--
info: 'SubcubicPacking.Paper.IsMin.adjacent_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.IsMin.adjacent_b

/--
info: 'SubcubicPacking.Paper.density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.density

/-- info: 'SubcubicPacking.Paper.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SubcubicPacking.Paper.rows

/--
info: 'SubcubicPacking.Paper.config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.config

/--
info: 'SubcubicPacking.Paper.reducible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.reducible

/--
info: 'SubcubicPacking.Paper.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.finite

/--
info: 'SubcubicPacking.Paper.no_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SubcubicPacking.Paper.no_counterexample
