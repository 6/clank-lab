-- The local rules at a critical set, stated for its own vertices.
import Mathlib
import SubcubicPacking.CliqueFrame
import SubcubicPacking.Lists
import SubcubicPacking.Adjacent

namespace SubcubicPacking
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type}

structure Crit (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) : Prop where
  core : Core G i K
  opt : G.Optimal i
  crit : Lists.Critical G K

theorem inVs (G : Exchange.Graph V) (x : V) : x ∈ G.vs := by
  by_contra n
  have p := G.point x (fun _ => 1)
  have : S G.vs (fun y => (if y = x then 1 else 0) * 1) = S G.vs (fun _ => 0) := by
    unfold S; congr 1; apply List.map_congr_left; intro y hy
    rw [if_neg (by rintro rfl; exact n hy)]; rfl
  rw [this,zeroS] at p
  exact absurd p (by decide)

theorem edge_near {G : Exchange.Graph V} {K : V → Prop} {x y : V} (e : Lists.Edge G K x y) :
    near G x y := ⟨e.2.2.1,e.2.2.2⟩

theorem length_filter (l : List V) (p : V → Prop) [DecidablePred p] :
    ((l.filter (fun x => decide (p x))).length : Int) = S l (fun x => bit (p x)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : S (x :: l) (fun x => bit (p x)) = bit (p x) + S l (fun x => bit (p x)) := by simp [S]
    rw [this,← ih]
    by_cases q : p x <;> simp [q,bit]; omega

theorem atMost {G : Exchange.Graph V} {K : V → Prop} {x : V} {n : Nat} (d : deg G K x ≤ n) :
    Lists.AtMost G K x n := by
  refine ⟨G.vs.filter (fun y => decide (near G x y ∧ K y)),?_,?_⟩
  · have := length_filter G.vs (fun y => near G x y ∧ K y)
    have e : (fun y => bit (near G x y ∧ K y)) = fun y => bit (near G x y) * ind K y := by
      funext y; by_cases a : near G x y <;> by_cases b : K y <;> simp [ind,bit,a,b]
    rw [e] at this
    unfold deg at d
    omega
  · intro y e
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨inVs G y,edge_near e,e.2.1⟩

namespace Crit
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (h : Crit G i K)
include h

theorem geo : G.Geometry := h.core.geo
theorem val : G.Valid i := h.core.val
theorem zero {x : V} (p : 0 ≤ G.paint i x) : i x = 0 := by have := palette h.val x; omega
theorem white_paint {x : V} (p : i x = 1) : G.paint i x = -1 := by have := palette h.val x; omega

/-- At most `6 - b` neighbors in the critical set. -/
theorem low {x : V} (k : K x) {n : Nat} (b : 6 - G.b i x ≤ n) : Lists.AtMost G K x n := by
  have := budget h.core k
  have := ovnn G (fnn h.val) x
  have := lnn G i K x
  exact atMost (by omega)

theorem lowOut {x p : V} (k : K x) (e : near G x p) (ip : i p = 0) (np : ¬ K p) : Lists.AtMost G K x 5 := by
  have := budget h.core k
  have := ovnn G (fnn h.val) x
  have := bn h.geo i x
  have := oneLe G (f := fun y => bit (near G x y) * outside i K y)
    (fun y => Int.mul_nonneg (bnn _) (ob i K y)) p
  change _ ≤ lost G i K x at this
  simp [bit,e,outside,ip,np] at this
  exact atMost (by push_cast; omega)

/-- A normal vertex of type `P`. -/
structure Nor (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (v w : V) : Prop where
  k : K v
  p : G.paint i v = 2
  clear : G.Clear v
  white : i w = 1
  own : G.A w v = 1

theorem nor {v : V} (p : PC G i K v) (c : G.Clear v) : ∃ w, Nor G i K v w := by
  obtain ⟨w,a,b⟩ := whiteExists h.core p.1
  exact ⟨w,p.1,p.2,c,a,b⟩

theorem xNor {v : V} (x : XC G i K v) : ∃ w, Nor G i K v w := h.nor x.1 x.2.2
theorem tClear {v : V} (t : TC G i K v) : G.Clear v := by
  by_contra n
  have := (jType h.core ⟨t.1.1,n⟩).2.1
  have := t.2
  omega
theorem tNor {v : V} (t : TC G i K v) : ∃ w, Nor G i K v w := h.nor t.1 (h.tClear t)

variable {v w b u x a s z d : V}

theorem facts (n : Nor G i K v w) : G.Clear w ∧ G.r i w = 1 ∧ G.D i w = G.nP i v ∧
    G.nP i v ≤ G.b i w ∧ G.b i w ≤ 2 ∧ G.c i w = 2 - G.b i w :=
  normal h.core n.k n.p n.clear n.white n.own

theorem np (n : Nor G i K v w) : G.b i v + G.nP i v = 2 ∧ 1 ≤ G.nP i v ∧ G.nP i v ≤ 2 :=
  pCore h.core n.k n.p

/-- The other two neighbors of an owner have types `E` or `Z`, and `b` counts the `E`s. -/
theorem slots (n : Nor G i K v w) (t : G.Triple w v a s) :
    (G.paint i a = 0 ∨ G.paint i a = 1) ∧ (G.paint i s = 0 ∨ G.paint i s = 1) ∧
    G.b i w = G.paint i a + G.paint i s := by
  have f := h.facts n
  have c := whiteLeaf h.geo h.val n.white t.xb
  have d := whiteLeaf h.geo h.val n.white t.xc
  have r1 := f.2.1
  unfold Exchange.Graph.r at r1
  unfold Exchange.Graph.b
  rw [t.eval] at r1 ⊢
  have p := n.p
  simp only [P,E,bit,p] at r1 ⊢
  split_ifs at r1 <;> split_ifs <;> omega

def Exch (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (v : V) : Prop :=
  XC G i K v ∨ tight G i K v

theorem exch_nor (e : Exch G i K v) : ∃ w, Nor G i K v w := e.elim h.xNor (fun t => h.tNor t.1)

theorem same (n : Nor G i K v w) (iu : i u = 1) (uv : G.A u v = 1) : u = w :=
  ownUnique h.geo h.val n.p iu n.white uv n.own

theorem tight_b (t : tight G i K v) (n : Nor G i K v w) : G.b i w = 1 := by
  obtain ⟨_,u,iu,uv,b⟩ := t
  rwa [h.same n iu uv] at b
theorem loose_b (t : loose G i K v) (n : Nor G i K v w) : G.b i w = 2 := by
  obtain ⟨_,u,iu,uv,b⟩ := t
  rwa [h.same n iu uv] at b

theorem ex (e : Exch G i K v) (n : Nor G i K v w) : G.Ex i w v := by
  obtain ⟨a,b,t⟩ := first h.geo n.own
  refine (fromNormal h.geo h.val h.opt n.white t n.p (h.np n).2.1
    (missM h.core n.k n.p n.white t) (h.facts n).1 n.clear ?_).1
  rcases e with x | t
  · exact .inl x.2.1
  · exact .inr (h.tight_b t n)

theorem nJ (c : G.Clear v) : ¬ J G K v := fun j => j.2 c

theorem npE (e : G.paint i x = 1) : G.nP i x = 0 ∨ G.nP i x = 1 := by
  have := pCapacity h.geo h.val x (by omega)
  have := nonneg h.geo i x
  omega

/-- A nonadjacent share: the second owner is loose, and the target is good. -/
theorem apart (ev : Exch G i K v) (n : Nor G i K v w) (m : Nor G i K b u) (wu : w ≠ u)
    (wx : G.A w x = 1) (ux : G.A u x = 1) (ex : G.paint i x = 1) (vb : G.A v b = 0) :
    G.nP i b = 1 ∧ G.b i u = 2 ∧ G.nP i x = 0 ∧ ∃ y, G.Common i v b y ∧ XC G i K y := by
  have xb : x ≠ b := by rintro rfl; have := m.p; omega
  obtain ⟨z,t⟩ := two h.geo ux m.own xb
  have sm := (h.slots m (rotate t)).1
  have ne : v ≠ b := by rintro rfl; exact wu (h.same m n.white n.own)
  obtain ⟨p,q,r,_,y,c,_⟩ := activeShareCore (padded i K) (J G K) (h.ex ev n) wu m.white (h.facts m).1 t wx ex
    m.p (h.np m).2.1 sm vb (h.nJ n.clear) (h.nJ m.clear) (fun e => retain h.core ⟨m.k,m.p⟩ e) (partner h.core)
  exact ⟨p,q,r,y,c,commonCore h.core ⟨n.k,n.p⟩ ⟨m.k,m.p⟩ ne n.clear m.clear (.inr p) c⟩

/-- The nonwhite neighbors of a normal vertex next to a given one. -/
theorem third (n : Nor G i K v w) (vb : G.A v b = 1) (ib : i b = 0) :
    ∃ d, G.Triple v w b d ∧ i d = 0 := by
  obtain ⟨d,t⟩ := two h.geo (rev n.own) vb (by rintro rfl; have := n.white; omega)
  refine ⟨d,t,?_⟩
  have := h.val v
  have e := n.p
  unfold paint at e
  have iv := h.core.sub v n.k
  rw [if_neg (by omega)] at e
  rw [t.eval i] at e
  have := n.white
  have := flags h.val d
  omega

/-- A target shared by a tight vertex and an adjacent normal vertex is good. The second vertex has two
`P`-neighbors, and its other target is bad. -/
theorem besideP (tv : tight G i K v) (n : Nor G i K v w) (m : Nor G i K b u) (vb : G.A v b = 1)
    (wu : w ≠ u) (t : G.Triple u b x s) (wx : G.A w x = 1) (ex : G.paint i x = 1) (kx : K x)
    (eb : Exch G i K b ∨ G.nP i b = 1) :
    G.nP i x = 0 ∧ XC G i K b ∧ K s ∧ G.paint i s = 1 ∧ G.nP i s = 1 ∧ ∃ p, K p ∧ G.A s p = 1 ∧ G.paint i p = 2 := by
  have geo := h.geo
  have val := h.val
  have xv : x ≠ v := by rintro rfl; have := n.p; omega
  obtain ⟨r,tw⟩ := two geo wx n.own xv
  have zr : G.paint i r = 0 := by
    have := h.slots n (rotate tw)
    have := h.tight_b tv n
    have := h.slots n (Deficits.flip (rotate tw))
    omega
  have good := adjacentTightGood (h.ex (.inr tv) n) tw vb m.p tv.1.2 ex zr
    (eb.symm.imp id (fun e => ⟨u,h.ex e m,t.xb⟩))
  have ix := h.core.sub x kx
  have ib := h.core.sub b m.k
  have iv := h.core.sub v n.k
  have ir := h.zero (by omega : 0 ≤ G.paint i r)
  obtain ⟨e,te,ie⟩ := h.third n vb ib
  obtain ⟨d,td,id'⟩ := h.third m (rev vb) iv
  have ee : G.paint i e = 1 := by
    have q := (h.np n)
    have q' := q.1
    have q2 := tv.1.2
    unfold Exchange.Graph.b at q'
    rw [te.eval] at q'
    have w1 := h.white_paint n.white
    have p1 := m.p
    simp only [E,bit,w1,p1] at q'
    by_contra k
    simp [k] at q'
    omega
  obtain ⟨j,tj⟩ := two geo (rev wx) (rev t.xb) wu
  have ij : i j = 0 := by
    have q := ex
    unfold paint at q
    rw [if_neg (by omega),tj.eval i] at q
    have := n.white; have := m.white; have := flags val j
    omega
  have ej := good.2 j tj.xc (by have := palette val j; omega)
  -- the only nonwhite neighbor of a vertex of type E
  have onlyE : ∀ {p q q' : V}, G.paint i p = 1 → G.A p q = 1 → i q = 0 → G.A p q' = 1 → i q' = 0 → q = q' :=
    fun ep pq iq pq' iq' => eUnique h.core ep (rev pq) (rev pq') iq iq'
  have hw := n.white
  have hu := m.white
  have ks : ∀ {y}, K y → i y = 0 := fun k => h.core.sub _ k
  have bxs : b ≠ x := t.ab
  have su : G.A u s = 1 := t.xc
  have is := (whiteLeaf geo val m.white t.xc).1
  -- the shared triple
  have sh : Lists.Share G K v x b e d r s j := by
    refine ⟨⟨n.k,kx,xv.symm,.inr ⟨w,rev n.own,rev wx⟩⟩,⟨n.k,m.k,adjNe vb,.inl vb⟩,
      ⟨kx,m.k,t.ab.symm,.inr ⟨u,rev t.xb,rev m.own⟩⟩,?_,?_,?_⟩
    · rintro y ⟨⟨_,ky,vy,e'⟩,out⟩
      have iy := ks ky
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
    · rintro y ⟨⟨_,ky,vy,e'⟩,out⟩
      have iy := ks ky
      simp only [Lists.tri,List.mem_cons,List.not_mem_nil,or_false,not_or] at out ⊢
      rcases e' with e'|⟨q,q1,q2⟩
      · rcases tj.casesOf e' with g|g|g
        · subst g; omega
        · subst g; omega
        · exact .inr (.inr g)
      · rcases tj.casesOf q1 with g|g|g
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
        · subst g
          exact (out.2.1 (onlyE ej (rev q2) iy (rev tj.xc) ix)).elim
    · have := bn geo i b
      exact h.low m.k (by push_cast; omega)
  have nodup : s ∉ [e,d,r] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact t.ac (geo.square v u b s (by rintro rfl; omega) vb te.xc t.xa t.xc)
    · rintro rfl
      have := m.clear u s (rev m.own) td.xc
      omega
    · rintro rfl
      exact t.bc (geo.square w u x s wu wx tw.xc t.xb t.xc)
  have nPs : G.paint i s = 0 ∨ G.paint i s = 1 := (h.slots m t).2.1
  have loc : Lists.Local G i K v x b e d r s j := by
    refine ⟨sh,nodup,fun k => ⟨k,m.k,t.ac.symm,.inr ⟨u,rev t.xc,rev m.own⟩⟩,td.xc,
      vb,td.bc,n.p,m.p,id',?_,.inl ej,?_,?_,?_⟩
    · rintro y ⟨⟨_,ky,vy,e'⟩,out⟩ no
      have iy := ks ky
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
      have q := pCore h.core kd pd
      exact h.low kd (by push_cast; omega)
    · intro xb
      have := h.facts m
      have := h.slots m t
      have := xb.2
      omega
    · intro kd es nb
      rcases h.npE es with g|g
      · -- the nonwhite neighbor has type E
        have cnt : G.N (F i) s = 1 := by have := palette val s; omega
        have bs : G.b i s = G.N (F i) s := by
          have := full geo val (h.core.sub s kd)
          have e0 : G.nP i s = 0 := g
          omega
        exact h.low kd (by push_cast; omega)
      · have : ∃ p, G.A s p = 1 ∧ G.paint i p = 2 := by
          by_contra q
          push Not at q
          obtain ⟨p,q1,r',tp⟩ := geo.three s
          unfold nP at g
          rw [tp.eval] at g
          simp [P,bit,q p tp.xa,q q1 tp.xb,q r' tp.xc] at g
        obtain ⟨p,sp,pp⟩ := this
        have ip := h.zero (by omega : 0 ≤ G.paint i p)
        have kp : ¬ K p := by
          intro kp
          refine nb ⟨es,p,kp,sp,pp,?_⟩
          have c := pCore h.core kp pp
          have l := nLower geo (f := E (G.paint i)) (fun _ => bnn _) (rev sp)
          change _ ≤ G.b i p at l
          simp [E,bit,es] at l
          omega
        exact h.lowOut kd (close sp) ip kp
  obtain ⟨xb,_,_,ks',bad,_⟩ := Lists.goodAdjacent geo val h.crit loc
  refine ⟨good.1,⟨⟨m.k,m.p⟩,xb.2,m.clear⟩,ks',bad.1,?_⟩
  obtain ⟨p,kp,sp,pp,_⟩ := bad.2
  have l := nLower geo (f := P (G.paint i)) (fun _ => bnn _) sp
  change _ ≤ G.nP i s at l
  simp [P,bit,pp] at l
  have := h.npE bad.1
  exact ⟨by omega,p,kp,sp,pp⟩

theorem beside (tv : tight G i K v) (n : Nor G i K v w) (m : Nor G i K b u) (vb : G.A v b = 1)
    (wu : w ≠ u) (t : G.Triple u b x s) (wx : G.A w x = 1) (ex : G.paint i x = 1) (kx : K x)
    (eb : Exch G i K b ∨ G.nP i b = 1) :
    G.nP i x = 0 ∧ XC G i K b ∧ K s ∧ G.paint i s = 1 ∧ G.nP i s = 1 := by
  obtain ⟨a,b,c,d,e,_⟩ := h.besideP tv n m vb wu t wx ex kx eb
  exact ⟨a,b,c,d,e⟩

/-- If one target of `b` is bad and shared with an adjacent exchangeable vertex, then its other
target is not shared with an exchangeable vertex. -/
theorem jOther {g k : V} (ev : Exch G i K v) (n : Nor G i K v w) (xb : XC G i K b) (m : Nor G i K b u)
    (vb : G.A v b = 1) (t : G.Triple u x b g) (wx : G.A w x = 1) (ex : G.paint i x = 1)
    (bad : G.nP i x = 1) (ed : Exch G i K d) (n' : Nor G i K d k) (kg : G.A k g = 1) (ku : u ≠ k) :
    False := by
  have geo := h.geo
  have eg : G.paint i g = 1 := by
    have := h.facts m
    have := h.slots m (rotate t)
    have := xb.2.1
    omega
  have db : b ≠ d := by rintro rfl; exact ku (h.same m n'.white n'.own).symm
  rcases G.binary b d with q|bd
  · have a := h.apart (.inl xb) m n' ku t.xc kg eg q
    rcases ed with e|e
    · have := e.2.1; omega
    · have := h.tight_b e n'; omega
  · have gd : g ≠ d := by rintro rfl; have := n'.p; omega
    obtain ⟨z,tk⟩ := two geo n'.own kg gd.symm
    have zz := (h.slots n' tk).2.1
    have wu : w ≠ u := by
      rintro rfl
      have := (h.facts n).1 v b n.own m.own
      omega
    have r := adjacentJ (z := z) ⟨h.ex ev n,m.white,(h.facts m).1,m.clear,t,wx,vb,m.p,ex,bad,eg,n'.white,
      (h.facts n').1,tk,bd,n'.p,by omega⟩
    rcases ed with e|e
    · have := e.2.1; omega
    · have := h.tight_b e n'; omega

/-- Bad targets at an exchangeable vertex are at most its neighbors with two `P`-neighbors. -/
theorem badCount {e₁ e₂ : V} (ev : Exch G i K v) (n : Nor G i K v w) (t : G.Triple w v e₁ e₂)
    {p₁ p₂ : V} (tv : G.Triple v w p₁ p₂) :
    bit (G.paint i e₁ = 1 ∧ G.nP i e₁ = 1) + bit (G.paint i e₂ = 1 ∧ G.nP i e₂ = 1) ≤
    bit (G.paint i p₁ = 2 ∧ G.nP i p₁ = 2) + bit (G.paint i p₂ = 2 ∧ G.nP i p₂ = 2) := by
  have c := compareCounts (h.ex ev n)
  have l : S G.vs (fun x => G.target i w x * bit (G.nP i x = 1)) =
      G.N (fun x => bit (G.paint i x = 1 ∧ G.nP i x = 1)) w := by
    unfold N target; congr 1; funext x
    rw [Int.mul_assoc]; congr 1
    by_cases a : G.paint i x = 1 <;> by_cases b : G.nP i x = 1 <;> simp [E,bit,a,b]
  have r : S G.vs (fun x => G.former i w x * bit (G.nP i x = 2)) =
      G.N (fun x => bit (G.paint i x = 2 ∧ G.nP i x = 2)) v := by
    unfold N; congr 1; funext x
    rw [formerEq (h.ex ev n).toSingle,Int.mul_assoc]; congr 1
    by_cases a : G.paint i x = 2 <;> by_cases b : G.nP i x = 2 <;> simp [P,bit,a,b]
  rw [l,r,t.eval,tv.eval] at c
  have := n.p
  have := h.white_paint n.white
  have e1 : bit (G.paint i v = 1 ∧ G.nP i v = 1) = 0 := by simp [bit]; omega
  have e2 : bit (G.paint i w = 2 ∧ G.nP i w = 2) = 0 := by simp [bit]; omega
  omega

/-- The three neighbors of a white vertex with no normal vertex are not in a triangle, unless exceptional. -/
theorem whiteClear {x y : V} (iw : i w = 1) (wx : G.A w x = 1) (k : K x) (wy : G.A w y = 1)
    (zy : G.paint i y = 0) : G.Clear w := by
  by_contra nc
  obtain ⟨a,b,c,t,_,ja,jb,_,ec⟩ := exceptional h.core ⟨iw,nc,x,wx,k⟩
  have := (jType h.core ja).1
  have := (jType h.core jb).1
  rcases t.casesOf wy with e|e|e <;> subst y <;> omega

theorem zerosOf {a b : V} (iw : i w = 1) (k : K x) (t : G.Triple w x a b) (za : G.paint i a = 0)
    (zb : G.paint i b = 0) : Inactive.Zeros G i x w :=
  ⟨iw,h.whiteClear iw t.xa k t.xb za,a,b,t,za,zb⟩

/-- The second owner at a target of a `B` owner. -/
theorem besideB {a b c d : V} (ex : G.paint i x = 1) (k : K x) (iw : i w = 1) (iu : i u = 1) (wu : w ≠ u)
    (t : G.Triple w x a b) (za : G.paint i a = 0) (zb : G.paint i b = 0) (t' : G.Triple u x c d) (cu : G.Clear u) :
    ¬ (G.paint i c = 0 ∧ G.paint i d = 0) ∧ ¬ (G.paint i c = 2 ∧ G.nP i c = 1 ∧ G.paint i d = 0) ∧
    ¬ (G.paint i c = 2 ∧ G.nP i c = 2 ∧ G.paint i d = 1) ∧
    (G.nP i x = 1 → ¬ (G.paint i c = 0 ∧ G.paint i d = 1) ∧
      ¬ (G.paint i c = 2 ∧ G.nP i c = 1 ∧ G.paint i d = 1)) :=
  Inactive.B_exclusions h.geo h.val h.core.opt ex (h.zerosOf iw k t za zb) iu wu cu t'

/-- A bad target of an exchangeable vertex is not at an `A` owner. -/
theorem besideA {c d : V} (ev : Exch G i K v) (n : Nor G i K v w) (ex : G.paint i x = 1) (k : K x)
    (wx : G.A w x = 1) (iu : i u = 1) (wu : w ≠ u) (t : G.Triple u x c d)
    (zc : G.paint i c = 0) (ed : G.paint i d = 1) : G.nP i x = 0 := by
  rcases h.npE ex with q|q
  · exact q
  · have cu := h.whiteClear iu t.xa k t.xb zc
    have r := (inactiveUnmixed (h.ex ev n) wu iu t wx ex q (.inl ⟨cu,by omega,by omega⟩)).1
    unfold Exchange.Graph.c at r
    rw [t.eval] at r
    simp [Z,bit,zc,ex,ed] at r

theorem pClear {c : V} (p : PC G i K c) (iu : i u = 1) (uc : G.A u c = 1) (cu : G.Clear u) : G.Clear c := by
  by_contra nc
  obtain ⟨w,y,iw,wc,wy,cy⟩ := oriented h.core ⟨p.1,nc⟩
  have := ownUnique h.geo h.val p.2 iu iw uc wc
  subst w
  have := cu c y wc wy
  omega

theorem atZ {q : V} (z : ZC G i K x) (iu : i u = 1) (ux : G.A u x = 1) : G.Clear u :=
  h.whiteClear iu ux z.1 ux z.2

/-- The other two vertices at an unmixed white neighbor of a `Z`. -/
theorem zTypes {c d : V} (zx : ZC G i K x) (iu : i u = 1) (t : G.Triple u x c d) (kc : K c) (kd : K d) :
    (G.paint i c = 0 ∧ G.paint i d = 0) ∨ (G.paint i c = 1 ∧ G.paint i d = 1) ∨
    (∃ v e, G.Triple u x v e ∧ G.paint i e = 1 ∧ K e ∧ K v ∧ (G.paint i v = 0 ∨ tight G i K v) ∧
      ((v = c ∧ e = d) ∨ (v = d ∧ e = c))) := by
  have cu := h.atZ (q := x) zx iu t.xa
  have pc := whiteLeaf h.geo h.val iu t.xb
  have pd := whiteLeaf h.geo h.val iu t.xc
  have isT : ∀ {c d}, G.Triple u x c d → K c → K d → G.paint i c = 2 → tight G i K c ∧ G.paint i d = 1 := by
    intro c d t kc kd p
    have n : Nor G i K c u := ⟨kc,p,h.pClear ⟨kc,p⟩ iu t.xb cu,iu,t.xb⟩
    have f := h.facts n
    have s := h.slots n (Deficits.flip (rotate t))
    have q := h.np n
    have := zx.2
    exact ⟨⟨⟨⟨kc,p⟩,by omega⟩,u,iu,t.xb,by omega⟩,by omega⟩
  by_cases p : G.paint i c = 2
  · have := isT t kc kd p
    exact .inr (.inr ⟨c,d,t,this.2,kd,kc,.inr this.1,.inl ⟨rfl,rfl⟩⟩)
  by_cases p' : G.paint i d = 2
  · have := isT (Deficits.flip t) kd kc p'
    exact .inr (.inr ⟨d,c,Deficits.flip t,this.2,kc,kd,.inr this.1,.inr ⟨rfl,rfl⟩⟩)
  have a : G.paint i c = 0 ∨ G.paint i c = 1 := by omega
  have b : G.paint i d = 0 ∨ G.paint i d = 1 := by omega
  rcases a with a|a <;> rcases b with b|b
  · exact .inl ⟨a,b⟩
  · exact .inr (.inr ⟨c,d,t,b,kd,kc,.inl a,.inl ⟨rfl,rfl⟩⟩)
  · exact .inr (.inr ⟨d,c,Deficits.flip t,a,kc,kd,.inl b,.inr ⟨rfl,rfl⟩⟩)
  · exact .inr (.inl ⟨a,b⟩)

theorem notEdge {m z a e : V} (zx : ZC G i K x) (tz : tight G i K z)
    (nz : Nor G i K z m) (um : u ≠ m) (iu : i u = 1) (ux : G.A u x = 1) (mx : G.A m x = 1) (ua : G.A u a = 1)
    (ax : a ≠ x) (uv : G.A u v = 1) (vz : G.A v z = 1) (iv : i v = 0) (ga : ∀ q, G.A a q = 1 → 0 ≤ G.paint i q → G.paint i q = 1)
    (az : a ≠ z) (ia : i a = 0) (cu : G.Clear u) : ¬ Lists.Edge G K a z := by
  rintro ⟨_,_,_,e|⟨q,aq,zq⟩⟩
  · have := ga z e (by have := nz.p; omega)
    have := nz.p; omega
  · obtain ⟨g,tg,ig⟩ := h.third nz (rev vz) iv
    rcases tg.casesOf zq with r|r|r <;> subst r
    · exact ax (h.geo.square u q a x um ua ux (rev aq) mx)
    · have := cu a q ua uv
      omega
    · have eg : G.paint i q = 1 := ga q aq (by have := palette h.val q; omega)
      exact az (eUnique h.core eg aq zq ia (h.core.sub _ nz.k))

/-- Two tight vertices whose owners meet at a `Z` are not adjacent. -/
theorem separate {m z : V} (zx : ZC G i K x) (tv : tight G i K v) (tz : tight G i K z)
    (nv : Nor G i K v u) (nz : Nor G i K z m) (um : u ≠ m) (ux : G.A u x = 1) (mx : G.A m x = 1) :
    G.A v z = 0 := by
  rcases G.binary v z with q|vz
  · exact q
  exfalso
  have geo := h.geo
  have xv : x ≠ v := by rintro rfl; have := nv.p; have := zx.2; omega
  have xz : x ≠ z := by rintro rfl; have := nz.p; have := zx.2; omega
  obtain ⟨a,ta⟩ := two geo ux nv.own xv
  obtain ⟨d,td⟩ := two geo mx nz.own xz
  have cu := (h.facts nv).1
  have cm := (h.facts nz).1
  have ea : G.paint i a = 1 := by
    have := h.slots nv (rotate ta); have := h.tight_b tv nv; have := zx.2; omega
  have ed : G.paint i d = 1 := by
    have := h.slots nz (rotate td); have := h.tight_b tz nz; have := zx.2; omega
  have ga := adjacentTightGood (h.ex (.inr tv) nv) (Deficits.flip (rotate (rotate ta))) vz nz.p tv.1.2 ea zx.2 (.inl tz.1.2)
  have gd := adjacentTightGood (h.ex (.inr tz) nz) (Deficits.flip (rotate (rotate td))) (rev vz) nv.p tz.1.2 ed zx.2 (.inl tv.1.2)
  have ia := h.zero (by omega : 0 ≤ G.paint i a)
  have id' := h.zero (by omega : 0 ≤ G.paint i d)
  have ka : K a := tKeep h.core nv.k nv.p tv.1.2 a ia ⟨ta.bc,.inr ⟨u,rev nv.own,rev ta.xc⟩⟩
  have kd : K d := tKeep h.core nz.k nz.p tz.1.2 d id' ⟨td.bc,.inr ⟨m,rev nz.own,rev td.xc⟩⟩
  have iv := h.core.sub v nv.k
  have iz := h.core.sub z nz.k
  have az : a ≠ z := by rintro rfl; have := nz.p; omega
  have dv : d ≠ v := by rintro rfl; have := nv.p; omega
  have ad : a ≠ d := by
    rintro rfl
    exact ta.ac (geo.square u m x a um ux ta.xc mx td.xc)
  have five : ∀ {a}, K a → G.paint i a = 1 → G.nP i a = 0 → Lists.AtMost G K a 5 := by
    intro a ka ea na
    have := full geo h.val (h.core.sub a ka)
    have : G.N (F i) a = 1 := by have := palette h.val a; omega
    exact h.low ka (by push_cast; omega)
  have fiveT : ∀ {a w}, Nor G i K a w → tight G i K a → Lists.AtMost G K a 5 := by
    intro a w n t
    have := h.np n; have := t.1.2
    exact h.low n.k (by push_cast; omega)
  refine Lists.zAdjacentT h.crit (z := x) (a := a) (b := v) (c := z) (d := d) ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
    exact ⟨⟨ta.ac,xv,xz,td.ac⟩,⟨ta.bc.symm,az,ad⟩,⟨adjNe vz,dv.symm⟩,td.bc⟩
  · exact ⟨zx.1,ka,ta.ac,.inr ⟨u,rev ux,rev ta.xc⟩⟩
  · exact ⟨zx.1,nv.k,xv,.inr ⟨u,rev ux,rev nv.own⟩⟩
  · exact ⟨zx.1,nz.k,xz,.inr ⟨m,rev mx,rev nz.own⟩⟩
  · exact ⟨zx.1,kd,td.ac,.inr ⟨m,rev mx,rev td.xc⟩⟩
  · exact ⟨ka,nv.k,ta.bc.symm,.inr ⟨u,rev ta.xc,rev nv.own⟩⟩
  · exact ⟨nv.k,nz.k,adjNe vz,.inl vz⟩
  · exact ⟨nz.k,kd,td.bc,.inr ⟨m,rev nz.own,rev td.xc⟩⟩
  · exact h.notEdge (e := a) zx tz nz um nv.white ux mx ta.xc ta.ac.symm nv.own vz iv ga.2 az ia cu
  · intro e
    exact h.notEdge (e := d) zx tv nv um.symm nz.white mx ux td.xc td.ac.symm nz.own (rev vz) iz gd.2 dv id' cm e.rev
  · have := bn geo i x
    exact h.low zx.1 (by push_cast; omega)
  · exact five ka ea ga.1
  · exact fiveT nv tv
  · exact fiveT nz tz
  · exact five kd ed gd.1

/-- At most one `C` owner at a `Z`. -/
theorem oneC {a b c d : V} (zx : ZC G i K x) (iw : i w = 1) (iu : i u = 1)
    (t : G.Triple w x a b) (t' : G.Triple u x c d) (za : G.paint i a = 0) (zb : G.paint i b = 0)
    (zc : G.paint i c = 0) (zd : G.paint i d = 0) : w = u := by
  have own : ∀ q, G.A x q = 1 → i q = 1 := by
    intro q e
    have p := h.val x
    have := h.core.sub x zx.1
    have z := zx.2
    unfold paint at z
    rw [if_neg (by omega)] at z
    obtain ⟨a,b,c,t⟩ := h.geo.three x
    rw [t.eval] at z
    have := flags h.val a; have := flags h.val b; have := flags h.val c
    rcases t.casesOf e with rfl|rfl|rfl <;> omega
  refine Inactive.C_unique K h.geo h.val h.core.opt zx.2 (h.zerosOf iw zx.1 t za zb)
    (h.zerosOf iu zx.1 t' zc zd) (fun q e => h.atZ (q := x) zx (own q e) (rev e)) ?_ ?_
  · intro q a b e t
    by_contra m
    push Not at m
    have iq := own q e
    have u := viaWhite h.core zx.1 iq (rev e)
    rw [t.eval] at u
    have ia := (whiteLeaf h.geo h.val iq t.xb).1
    have ib := (whiteLeaf h.geo h.val iq t.xc).1
    have := ob i K x
    simp [outside,bit,ia,ib,m.1,m.2,zx.1] at u
  · intro q a e e' ka pa
    have cq := h.atZ (q := x) zx (own q e) (rev e)
    exact (h.facts (⟨ka,pa,h.pClear ⟨ka,pa⟩ (own q e) e' cq,own q e,e'⟩ : Nor G i K a q)).2.1

/-- A `C` owner whose other owners are unmixed and not of type `A` or `C` has two tight neighbors with a
common `P`-neighbor. -/
theorem withC {a b m c d c' d' : V} (zx : ZC G i K x) (t : G.Triple x w u m) (iw : i w = 1) (iu : i u = 1)
    (im : i m = 1) (tw : G.Triple w x a b) (za : G.paint i a = 0) (zb : G.paint i b = 0)
    (tu : G.Triple u x c d) (tm : G.Triple m x c' d') (kc : K c) (kd : K d) (kc' : K c') (kd' : K d')
    (na : ¬ (G.paint i c = 1 ∧ G.paint i d = 1)) (na' : ¬ (G.paint i c' = 1 ∧ G.paint i d' = 1)) :
    ∃ v z y, Nor G i K v u ∧ tight G i K v ∧ Nor G i K z m ∧ tight G i K z ∧ v ≠ z ∧
      XC G i K y ∧ G.A v y = 1 ∧ G.A z y = 1 := by
  have wu := t.ab
  have wm := t.ac
  have cl := fun {q} iq xq => h.atZ (q := x) (u := q) zx iq xq
  have side : ∀ {u c d}, i u = 1 → w ≠ u → G.Triple u x c d → K c → K d → ¬ (G.paint i c = 1 ∧ G.paint i d = 1) →
      ∃ v, Inactive.Side G i x u v ∧ K v ∧ (G.paint i v = 2 → tight G i K v) := by
    intro u c d iu wu t kc kd na
    rcases h.zTypes zx iu t kc kd with q|q|⟨v,e,tv,ee,_,kv,q,_⟩
    · exact (wu (h.oneC zx iw iu tw t za zb q.1 q.2)).elim
    · exact (na q).elim
    · refine ⟨v,⟨cl iu t.xa,⟨e,tv,ee⟩,q.imp id (fun q => ⟨q.1.1.2,q.1.2⟩)⟩,kv,fun p => q.resolve_left (by omega)⟩
  obtain ⟨v,f,kv,qv⟩ := side iu wu tu kc kd na
  obtain ⟨z,g,kz,qz⟩ := side im wm tm kc' kd' na'
  have nv := fun p => (⟨kv,p,h.tClear (qv p).1,iu,f.edge⟩ : Nor G i K v u)
  have nz := fun p => (⟨kz,p,h.tClear (qz p).1,im,g.edge⟩ : Nor G i K z m)
  obtain ⟨pv,_,pz,_,ne,y,cy,xy,ky,jy,_⟩ := Inactive.C_common (padded i K) (J G K) h.geo h.val h.core.opt zx.2 t
    (h.zerosOf iw zx.1 tw za zb) f g
    (fun p q => h.separate zx (qv p) (qz q) (nv p) (nz q) t.bc tu.xa tm.xa)
    (fun p => h.nJ (h.tClear (qv p).1)) (fun p => h.nJ (h.tClear (qz p).1))
    (fun p q e _ => retain h.core (qv p).1.1 (qv p).1.2 q e) (partner h.core)
  have k := unpad cy.2.2 ky
  exact ⟨v,z,y,nv pv,qv pv,nz pz,qz pz,ne,⟨⟨k,cy.2.2⟩,xy,by by_contra n; exact jy ⟨k,n⟩⟩,cy.1,cy.2.1⟩

end Crit
end SubcubicPacking
