import Synchronization

/-! Pointwise action of arbitrary positive-arity idempotent polymorphisms
on the two sides of a whole component of a band. The ambient graph is
unrestricted except for a level function increasing by one on arcs. -/
namespace Triad
variable {h : Int} {V : Type} {n : Nat}

structure Projection (c a : Trace h) (p : Nat) where
  f : Nat → Nat
  start : f 0 = 0
  finish : f c.n = p
  valid : ∀ k, k ≤ c.n → f k ≤ a.n ∧ c.z k = a.z (f k)
  step : ∀ k, k < c.n → Neighbor (f k) (f (k+1))

namespace Projection
variable {a b c : Trace h} {p q : Nat}

def refl (a : Trace h) : Projection a a a.n :=
  ⟨id,rfl,rfl,fun _ hk => ⟨hk,rfl⟩,fun _ _ => .inl rfl⟩

def left (s : Schedule a b p q) : Projection s.clock a p :=
  ⟨s.left,s.start.1,s.finish.1,fun k hk => ⟨(s.valid k hk).1,(s.valid k hk).2.2.1⟩,
    fun k hk => (s.step k hk).1⟩

def right (s : Schedule a b p q) : Projection s.clock b q :=
  ⟨s.right,s.start.2,s.finish.2,fun k hk => ⟨(s.valid k hk).2.1,(s.valid k hk).2.2.2⟩,
    fun k hk => (s.step k hk).2⟩

def comp (u : Projection c b b.n) (v : Projection b a p) : Projection c a p where
  f k := v.f (u.f k)
  start := by rw [u.start,v.start]
  finish := by rw [u.finish,v.finish]
  valid k hk := by
    obtain ⟨l,e⟩ := u.valid k hk
    obtain ⟨m,d⟩ := v.valid _ l
    exact ⟨m,e.trans d⟩
  step k hk := by
    have l := (u.valid k (Nat.le_of_lt hk)).1
    have r := (u.valid (k+1) hk).1
    rcases u.step k hk with e|e
    · rw [e] at r ⊢
      exact v.step _ r
    · rw [e] at l ⊢
      exact Or.symm (v.step _ l)

theorem through (u : Projection c a a.n) (ha : Through a) : Through c := by
  have l := (u.valid 0 (Nat.zero_le _)).2
  have r := (u.valid _ (Nat.le_refl _)).2
  rw [u.start] at l
  rw [u.finish] at r
  exact ⟨l.trans ha.1, r.trans ha.2⟩

theorem returns (u : Projection c a a.n) (ha : Returns a) : Returns c := by
  have l := (u.valid 0 (Nat.zero_le _)).2
  have r := (u.valid _ (Nat.le_refl _)).2
  rw [u.start] at l
  rw [u.finish] at r
  refine ⟨l.trans ha.1,r.trans ha.2.1,fun k hk => ?_⟩
  obtain ⟨bound,e⟩ := u.valid k hk
  rw [e]
  exact ha.2.2 _ bound

/-- One distinguished trace and arbitrarily many through walks. At a return,
all the added walks finish at their own starting positions. -/
theorem family (pos : 0 < h) (a : Trace h) (b : Fin n → Trace h)
    (hb : ∀ i, Through (b i)) (mode : Bool)
    (ha : if mode then Through a else Returns a) :
    ∃ c : Trace h, Nonempty (Projection c a a.n) ∧
      ∀ i, Nonempty (Projection c (b i) (if mode then (b i).n else 0)) := by
  suffices ∀ l : List (Fin n), ∃ c : Trace h, Nonempty (Projection c a a.n) ∧
      ∀ i ∈ l, Nonempty (Projection c (b i) (if mode then (b i).n else 0)) by
    obtain ⟨c,u,w⟩ := this (List.finRange n)
    exact ⟨c,u,fun i => w i (List.mem_finRange i)⟩
  intro l
  induction l with
  | nil => exact ⟨a,⟨refl a⟩,by simp⟩
  | cons i l ih =>
    obtain ⟨c,⟨u⟩,w⟩ := ih
    have both := Sync.synchronize pos c (b i) (hb i)
    have r : Sync.Reach c (b i) c.n (if mode then (b i).n else 0) := by
      cases mode
      · exact both.2 (u.returns ha)
      · exact both.1 (u.through ha)
    obtain ⟨s⟩ := r
    refine ⟨s.clock,⟨(left s).comp u⟩,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|mem
    · exact ⟨right s⟩
    · obtain ⟨v⟩ := w j mem
      exact ⟨(left s).comp v⟩
end Projection

structure Graph (V : Type) where
  arc : V → V → Prop
  z : V → Int
  rise : ∀ {x y}, arc x y → z y = z x + 1

namespace Graph
variable (G : Graph V)

def Adj (x y : V) := G.arc x y ∨ G.arc y x

structure Poly (n : Nat) where
  positive : 0 < n
  f : (Fin n → V) → V
  idem : ∀ x, f (fun _ => x) = x
  map : ∀ x y, (∀ i, G.arc (x i) (y i)) → G.arc (f x) (f y)

/-- A walk, with an explicit interval bound but no component assumption. -/
structure Walk (h : Int) (x y : V) where
  t : Trace h
  v : Nat → V
  start : v 0 = x
  finish : v t.n = y
  level : ∀ k, k ≤ t.n → G.z (v k) = t.z k
  adj : ∀ k, k < t.n → G.Adj (v k) (v (k+1))

def Bottom (x : V) := G.z x = 0
def Top (h : Int) (x : V) := G.z x = h

/-- A whole connected component of the induced band meeting both extremes. -/
structure Band (h : Int) where
  pos : 0 < h
  mem : V → Prop
  low : ∃ x, mem x ∧ G.Bottom x
  high : ∃ y, mem y ∧ G.Top h y
  connected : ∀ x y, mem x → mem y → Nonempty (G.Walk h x y)
  whole : ∀ x y, Nonempty (G.Walk h x y) → (mem x ↔ mem y)

variable {G} {x y : V}

theorem Walk.through (w : G.Walk h x y) (lo : G.Bottom x) (hi : G.Top h y) :
    Through w.t := by
  have u := w.level 0 (Nat.zero_le _)
  have v := w.level _ (Nat.le_refl _)
  rw [w.start] at u
  rw [w.finish] at v
  exact ⟨u.symm.trans lo,v.symm.trans hi⟩

/-- Data prior to pinning the output level. -/
structure Route (c : Trace h) (x y : V) where
  v : Nat → V
  start : v 0 = x
  finish : v c.n = y
  level : ∀ k, k ≤ c.n → G.z (v k) = c.z k
  adj : ∀ k, k < c.n → G.Adj (v k) (v (k+1))

variable {c : Trace h}

def Walk.schedule (w : G.Walk h x y) {q : Nat} (u : Projection c w.t q) :
    G.Route c x (w.v q) where
  v k := w.v (u.f k)
  start := by rw [u.start,w.start]
  finish := by rw [u.finish]
  level k hk := (w.level _ (u.valid k hk).1).trans (u.valid k hk).2.symm
  adj k hk := by
    have l := (u.valid k (Nat.le_of_lt hk)).1
    have r := (u.valid (k+1) hk).1
    rcases u.step k hk with e|e
    · rw [e] at r ⊢
      exact w.adj _ r
    · rw [e] at l ⊢
      exact Or.symm (w.adj _ l)

def Walk.allSteps (w : G.Walk h x y) (u : Projection c w.t w.t.n) :
    G.Route c x y := { w.schedule u with finish := (w.schedule u).finish.trans w.finish }

def Walk.back (w : G.Walk h x y) (u : Projection c w.t 0) :
    G.Route c x x := { w.schedule u with finish := (w.schedule u).finish.trans w.start }

namespace Route
variable {a b : Fin n → V} (P : G.Poly n) (w : ∀ i, G.Route c (a i) (b i))

def out (k : Nat) := P.f (fun i => (w i).v k)

theorem first : out P w 0 = P.f a := by
  unfold out
  rw [show (fun i => (w i).v 0) = a from funext fun i => (w i).start]

theorem last : out P w c.n = P.f b := by
  unfold out
  rw [show (fun i => (w i).v c.n) = b from funext fun i => (w i).finish]

theorem edge (k : Nat) (hk : k < c.n) :
    G.Adj (out P w k) (out P w (k+1)) ∧
    G.z (out P w (k+1)) - c.z (k+1) = G.z (out P w k) - c.z k := by
  rcases c.step k hk with up|down
  · have e : G.arc (out P w k) (out P w (k+1)) := by
      apply P.map
      intro i
      rcases (w i).adj k hk with ok|bad
      · exact ok
      · have := G.rise bad
        rw [(w i).level k (Nat.le_of_lt hk),(w i).level (k+1) hk] at this
        omega
    exact ⟨.inl e,by have := G.rise e; omega⟩
  · have e : G.arc (out P w (k+1)) (out P w k) := by
      apply P.map
      intro i
      rcases (w i).adj k hk with bad|ok
      · have := G.rise bad
        rw [(w i).level k (Nat.le_of_lt hk),(w i).level (k+1) hk] at this
        omega
      · exact ok
    exact ⟨.inr e,by have := G.rise e; omega⟩

theorem shift (k : Nat) (hk : k ≤ c.n) :
    G.z (out P w k) - c.z k = G.z (P.f a) - c.z 0 := by
  induction k with
  | zero => rw [first]
  | succ k ih => exact (edge P w k hk).2.trans (ih (Nat.le_of_succ_le hk))

def applyPoly (pin : G.z (P.f a) = c.z 0 ∨ G.z (P.f b) = c.z c.n) :
    G.Walk h (P.f a) (P.f b) where
  t := c
  v := out P w
  start := first P w
  finish := last P w
  level k hk := by
    have e := shift P w k hk
    have f := shift P w _ (Nat.le_refl _)
    rw [last] at f
    omega
  adj k hk := (edge P w k hk).1

end Route

namespace Band

variable (K : G.Band h)
def Side (x : V) := K.mem x ∧ G.Bottom x

theorem closed (P : G.Poly n) (a : Fin n → V) (ha : ∀ i, K.Side (a i)) :
    K.Side (P.f a) := by
  obtain ⟨y,hy,top⟩ := K.high
  let w := fun i => Classical.choice (K.connected _ _ (ha i).1 hy)
  have t : ∀ i, Through (w i).t := fun i => (w i).through (ha i).2 top
  let j : Fin n := ⟨0,P.positive⟩
  obtain ⟨c,⟨u⟩,v⟩ := Projection.family K.pos (w j).t (fun i => (w i).t) t true (t j)
  have tc := u.through (t j)
  let r : ∀ i, G.Route c (a i) y := fun i => (w i).allSteps (Classical.choice (v i))
  have hi : G.z (P.f (fun _ => y)) = c.z c.n := by
    rw [P.idem,tc.2]
    exact top
  let z := Route.applyPoly P r (.inr hi)
  have l := z.level 0 (Nat.zero_le _)
  rw [z.start] at l
  exact ⟨(K.whole _ _ ⟨z⟩).mpr (by rw [P.idem]; exact hy),l.trans tc.1⟩

end Band

/-- Connectivity avoiding the top, with both endpoints at level zero. -/
def Avoid (G : Graph V) (h : Int) (x y : V) :=
  ∃ w : G.Walk h x y, Returns w.t

theorem Avoid.refl (hx : G.Bottom x) (pos : 0 < h) : G.Avoid h x x := by
  exact ⟨⟨⟨0,fun _ => 0,fun _ _ => ⟨by decide,Int.le_of_lt pos⟩,by simp⟩,
    fun _ => x,rfl,rfl,fun _ _ => hx,by simp⟩,rfl,rfl,fun _ _ => pos⟩

theorem Walk.append {z : V} (a : G.Walk h x y) (b : G.Walk h y z) (P : Int → Prop)
    (ha : ∀ i, i ≤ a.t.n → P (a.t.z i)) (hb : ∀ i, i ≤ b.t.n → P (b.t.z i)) :
    ∃ w : G.Walk h x z, ∀ i, i ≤ w.t.n → P (w.t.z i) := by
  let m := a.t.n
  let v := fun i => if i ≤ m then a.v i else b.v (i-m)
  have left (i) (hi : i ≤ m) : v i = a.v i := ite_eq_left hi
  have right (i) (hi : m ≤ i) : v i = b.v (i-m) := by
    by_cases e : i = m
    · subst i
      rw [left _ (Nat.le_refl _), Nat.sub_self, b.start]
      exact a.finish
    · exact ite_eq_right (by omega)
  have start : v 0 = x := (left _ (Nat.zero_le _)).trans a.start
  have finish : v (m+b.t.n) = z := by
    rw [right _ (by omega),Nat.add_sub_cancel_left,b.finish]
  have bound (i) (hi : i ≤ m+b.t.n) : (0 ≤ G.z (v i) ∧ G.z (v i) ≤ h) ∧ P (G.z (v i)) := by
    by_cases l : i ≤ m
    · rw [left i l,a.level i l]
      exact ⟨a.t.bounds i l, ha i l⟩
    · have k : i-m ≤ b.t.n := by omega
      rw [right i (by omega), b.level _ k]
      exact ⟨b.t.bounds _ k,hb _ k⟩
  have adj (i) (hi : i < m+b.t.n) : G.Adj (v i) (v (i+1)) := by
    by_cases l : i < m
    · rw [left i (by omega), left _ l]
      exact a.adj i l
    · rw [right i (by omega),right (i+1) (by omega),show i+1-m = i-m+1 by omega]
      exact b.adj _ (by omega)
  have step (i) (hi : i < m+b.t.n) : UnitStep (G.z (v i)) (G.z (v (i+1))) :=
    (adj i hi).imp (fun e => G.rise e) (fun e => G.rise e)
  exact ⟨⟨⟨m+b.t.n,fun i => G.z (v i),fun i hi => (bound i hi).1,step⟩,
    v,start,finish,fun _ _ => rfl,adj⟩,fun i hi => (bound i hi).2⟩

theorem Avoid.trans {z : V} (r : G.Avoid h x y) (s : G.Avoid h y z) : G.Avoid h x z := by
  obtain ⟨a,ha⟩ := r
  obtain ⟨b,hb⟩ := s
  obtain ⟨w,hw⟩ := a.append b (fun l => l < h) ha.2.2 hb.2.2
  have first : G.z x = 0 := by rw [← a.start,a.level _ (Nat.zero_le _),ha.1]
  have last : G.z z = 0 := by rw [← b.finish,b.level _ (Nat.le_refl _),hb.2.1]
  exact ⟨w,(w.level 0 (Nat.zero_le _)).symm.trans ((congrArg G.z w.start).trans first),
    (w.level _ (Nat.le_refl _)).symm.trans ((congrArg G.z w.finish).trans last),hw⟩

namespace Band
variable (K : G.Band h)

theorem one (P : G.Poly n) (a b : Fin n → V) (ha : ∀ i, K.Side (a i))
    (j : Fin n) (change : G.Avoid h (a j) (b j)) (same : ∀ i, i ≠ j → a i = b i) :
    G.Avoid h (P.f a) (P.f b) := by
  obtain ⟨d,hd⟩ := change
  obtain ⟨y,hy,top⟩ := K.high
  let w := fun i => Classical.choice (K.connected _ _ (ha i).1 hy)
  have t : ∀ i, Through (w i).t := fun i => (w i).through (ha i).2 top
  obtain ⟨c,⟨u⟩,v⟩ := Projection.family K.pos d.t (fun i => (w i).t) t false hd
  have back := u.returns hd
  have routes : ∀ i, Nonempty (G.Route c (a i) (b i)) := by
    intro i
    by_cases e : i = j
    · subst i
      exact ⟨d.allSteps u⟩
    · rw [← same i e]
      exact ⟨(w i).back (Classical.choice (v i))⟩
  exact ⟨Route.applyPoly P (fun i => Classical.choice (routes i))
    (.inl ((K.closed P a ha).2.trans back.1.symm)),back⟩

theorem compatible (P : G.Poly n) (a b : Fin n → V)
    (ha : ∀ i, K.Side (a i)) (hb : ∀ i, K.Side (b i))
    (change : ∀ i, G.Avoid h (a i) (b i)) : G.Avoid h (P.f a) (P.f b) := by
  let mix := fun (k : Nat) (i : Fin n) => if i.val < k then b i else a i
  have sides (k i) : K.Side (mix k i) := by
    unfold mix
    split
    · exact hb i
    · exact ha i
  have walk (k : Nat) (hk : k ≤ n) : G.Avoid h (P.f a) (P.f (mix k)) := by
    induction k with
    | zero =>
      rw [show mix 0 = a by funext i; simp [mix]]
      exact Avoid.refl (K.closed P a ha).2 K.pos
    | succ k ih =>
      refine (ih (by omega)).trans (K.one P _ _ (sides k) ⟨k,hk⟩ ?_ ?_)
      · simpa [mix] using change ⟨k,hk⟩
      · intro i ne
        have hne : i.val ≠ k := fun e => ne (Fin.ext e)
        unfold mix
        split <;> split <;> first | rfl | omega
  have all : mix n = b := by funext i; simp [mix,i.isLt]
  rw [← all]
  exact walk n (Nat.le_refl _)
end Band

/-- Reflecting the height interval also reverses the arcs. -/
def flip (G : Graph V) (h : Int) : Graph V where
  arc x y := G.arc y x
  z x := h - G.z x
  rise e := by have := G.rise e; omega

def Poly.flip (P : G.Poly n) (h : Int) : (G.flip h).Poly n :=
  ⟨P.positive,P.f,P.idem,fun x y e => P.map y x e⟩

def Walk.flip (w : G.Walk h x y) : (G.flip h).Walk h x y where
  t := ⟨w.t.n,fun i => h - w.t.z i, fun i hi => by have := w.t.bounds i hi; omega,
    fun i hi => by have e := w.t.step i hi; unfold UnitStep at *; omega⟩
  v := w.v
  start := w.start
  finish := w.finish
  level i hi := congrArg (fun k => h - k) (w.level i hi)
  adj i hi := Or.symm (w.adj i hi)

def Walk.unflip (w : (G.flip h).Walk h x y) : G.Walk h x y where
  t := w.flip.t
  v := w.v
  start := w.start
  finish := w.finish
  level i hi := by
    have e := w.level i hi
    change h - G.z (w.v i) = _ at e
    change _ = h - w.t.z i
    omega
  adj i hi := Or.symm (w.adj i hi)

def Band.flip (K : G.Band h) : (G.flip h).Band h where
  pos := K.pos
  mem := K.mem
  low := by
    obtain ⟨y,hy,e⟩ := K.high
    exact ⟨y,hy,by change h - G.z y = 0; unfold Top at e; omega⟩
  high := by
    obtain ⟨x,hx,e⟩ := K.low
    exact ⟨x,hx,by change h - G.z x = h; unfold Bottom at e; omega⟩
  connected x y hx hy := by obtain ⟨w⟩ := K.connected x y hx hy; exact ⟨w.flip⟩
  whole x y r := by obtain ⟨w⟩ := r; exact K.whole x y ⟨w.unflip⟩

def Cross (G : Graph V) (h : Int) (x y : V) :=
  ∃ w : G.Walk h x y, Through w.t ∧ ∀ i, 0 < i → i < w.t.n → 0 < w.t.z i ∧ w.t.z i < h

/-- A synchronized crossing can revisit its endpoints. The first top
and the last bottom preceding it bound a strict crossing. -/
theorem trim (w : G.Walk h x y) (full : Through w.t)
    (pinned : ∀ i, i ≤ w.t.n →
      (w.t.z i = 0 → w.v i = x) ∧ (w.t.z i = h → w.v i = y)) :
    G.Cross h x y := by
  have seek (n : Nat) (hn : n ≤ w.t.n) (hi : w.t.z n = h) :
      ∃ j, j ≤ w.t.n ∧ w.t.z j = h ∧ ∀ i, i < j → w.t.z i ≠ h := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ i, i < n ∧ w.t.z i = h
      · obtain ⟨i,l,t⟩ := e
        exact ih i l (by omega) t
      · exact ⟨n,hn,hi,fun i l t => e ⟨i,l,t⟩⟩
  obtain ⟨j,hj,top,before⟩ := seek _ (Nat.le_refl _) full.2
  have last (n : Nat) (hn : n ≤ j) :
      ∃ i, i ≤ n ∧ w.t.z i = 0 ∧ ∀ k, i < k → k ≤ n → w.t.z k ≠ 0 := by
    induction n with
    | zero => exact ⟨0,by omega,full.1,fun k u v => by omega⟩
    | succ n ih =>
      by_cases e : w.t.z (n+1) = 0
      · exact ⟨n+1,by omega,e,fun k u v => by omega⟩
      · obtain ⟨i,l,t,after⟩ := ih (by omega)
        refine ⟨i,by omega,t,fun k u v => ?_⟩
        by_cases a : k = n+1
        · exact a ▸ e
        · exact after k u (by omega)
  obtain ⟨i,hij,low,after⟩ := last j (Nat.le_refl _)
  have endEq : i + (j-i) = j := by omega
  let c : Trace h := ⟨j-i,fun k => w.t.z (i+k),fun k hk => w.t.bounds _ (by omega),
    fun k hk => by rw [← Nat.add_assoc]; exact w.t.step _ (by omega)⟩
  let u : G.Walk h x y := ⟨c,fun k => w.v (i+k),(pinned i (by omega)).1 low,
    by change w.v (i+(j-i)) = y; rw [endEq]; exact (pinned _ hj).2 top,
    fun k hk => w.level _ (by change k ≤ j-i at hk; omega),
    fun k hk => by
      change k < j-i at hk
      rw [← Nat.add_assoc]
      exact w.adj _ (by omega)⟩
  refine ⟨u,⟨low,show w.t.z (i+(j-i)) = h by rw [endEq,top]⟩,?_⟩
  intro k l r
  change k < j-i at r
  change 0 < w.t.z (i+k) ∧ w.t.z (i+k) < h
  have a := after (i+k) (by omega) (by omega)
  have b := before (i+k) (by omega)
  have d := w.t.bounds (i+k) (by omega)
  omega

namespace Band
variable (K : G.Band h)

theorem crossing (P : G.Poly n) (a b : Fin n → V)
    (ha : ∀ i, K.Side (a i)) (cross : ∀ i, G.Cross h (a i) (b i)) :
    G.Cross h (P.f a) (P.f b) := by
  let w := fun i => Classical.choose (cross i)
  have hw := fun i => Classical.choose_spec (cross i)
  have t : ∀ i, Through (w i).t := fun i => (hw i).1
  let j : Fin n := ⟨0,P.positive⟩
  obtain ⟨c,⟨u⟩,v⟩ := Projection.family K.pos (w j).t (fun i => (w i).t) t true (t j)
  let f : ∀ i, Projection c (w i).t (w i).t.n := fun i => Classical.choice (v i)
  let r := fun i => (w i).allSteps (f i)
  have tc := u.through (t j)
  let d := Route.applyPoly P r (.inl ((K.closed P a ha).2.trans tc.1.symm))
  apply trim d tc
  intro k hk
  change k ≤ c.n at hk
  have pin (i) : (c.z k = 0 → (r i).v k = a i) ∧ (c.z k = h → (r i).v k = b i) := by
    obtain ⟨l,e⟩ := (f i).valid k hk
    change (c.z k = 0 → (w i).v ((f i).f k) = a i) ∧
           (c.z k = h → (w i).v ((f i).f k) = b i)
    have pos := K.pos
    by_cases start : (f i).f k = 0
    · rw [start,(t i).1] at e
      rw [start,(w i).start]
      exact ⟨fun _ => rfl,fun _ => by omega⟩
    by_cases finish : (f i).f k = (w i).t.n
    · rw [finish,(t i).2] at e
      rw [finish,(w i).finish]
      exact ⟨fun _ => by omega,fun _ => rfl⟩
    have bounds : 0 < (w i).t.z ((f i).f k) ∧ (w i).t.z ((f i).f k) < h :=
      (hw i).2 _ (Nat.pos_of_ne_zero start) (Nat.lt_of_le_of_ne l finish)
    constructor <;> intro bad <;> omega
  exact ⟨fun e => congrArg P.f (funext fun i => (pin i).1 e),
         fun e => congrArg P.f (funext fun i => (pin i).2 e)⟩

end Band

def Walk.reverse (w : G.Walk h x y) : G.Walk h y x := by
  let m := w.t.n
  let c : Trace h := ⟨m, fun k => w.t.z (m-k), fun k _ => w.t.bounds _ (Nat.sub_le _ _),
    fun k hk => by
      have d := w.t.step (m-(k+1)) (show m-(k+1) < m by omega)
      rw [show m-(k+1)+1 = m-k by omega] at d
      exact Or.symm d⟩
  let r : G.Walk h y x := ⟨c,fun k => w.v (m-k),w.finish,
    by change w.v (m-m) = x; rw [Nat.sub_self,w.start],
    fun k _ => w.level _ (Nat.sub_le _ _), fun k hk => by
      change k < m at hk
      have d := w.adj (m-(k+1)) (show m-(k+1) < m by omega)
      rw [show m-(k+1)+1 = m-k by omega] at d
      exact Or.symm d⟩
  exact r

theorem Avoid.symm (e : G.Avoid h x y) : G.Avoid h y x := by
  obtain ⟨w,lo,hi,avoid⟩ := e
  let m := w.t.n
  exact ⟨w.reverse,hi,by change w.t.z (m-m) = 0; rw [Nat.sub_self,lo],
    fun _ _ => avoid _ (Nat.sub_le _ _)⟩

namespace Band
variable (K : G.Band h)

abbrev Vertex := { x : V // K.Side x }

def classes : Setoid K.Vertex where
  r x y := G.Avoid h x.val y.val
  iseqv := ⟨fun x => Avoid.refl x.property.2 K.pos, fun e => Avoid.symm e,
    fun e f => Avoid.trans e f⟩

abbrev SideClass := Quotient K.classes

def proj (x : K.Vertex) : K.SideClass := Quotient.mk K.classes x

noncomputable def rep (x : K.SideClass) : K.Vertex := Classical.choose (Quotient.exists_rep x)

theorem proj_rep (x : K.SideClass) : K.proj (K.rep x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

def act (P : G.Poly n) (a : Fin n → K.Vertex) : K.Vertex :=
  ⟨P.f (fun i => (a i).val), K.closed P _ (fun i => (a i).property)⟩

noncomputable def induced (P : G.Poly n) (a : Fin n → K.SideClass) : K.SideClass :=
  K.proj (K.act P (fun i => K.rep (a i)))

theorem induced_eq (P : G.Poly n) (a : Fin n → K.Vertex) :
    K.induced P (fun i => K.proj (a i)) = K.proj (K.act P a) := by
  apply Quotient.sound
  exact K.compatible P (fun i => (K.rep (K.proj (a i))).val) (fun i => (a i).val)
    (fun i => (K.rep _).property) (fun i => (a i).property)
    (fun i => Quotient.exact (K.proj_rep (K.proj (a i))))

/-- The edge relation on the two quotient sorts. -/
def Inc (s : K.SideClass) (t : K.flip.SideClass) :=
  ∃ a : K.Vertex, ∃ b : K.flip.Vertex, K.proj a = s ∧ K.flip.proj b = t ∧
    G.Cross h a.val b.val

theorem mapInc (P : G.Poly n) (s : Fin n → K.SideClass) (t : Fin n → K.flip.SideClass)
    (e : ∀ i, K.Inc (s i) (t i)) :
    K.Inc (K.induced P s) (K.flip.induced (P.flip h) t) := by
  let a := fun i => Classical.choose (e i)
  let b := fun i => Classical.choose (Classical.choose_spec (e i))
  have w (i) : K.proj (a i) = s i ∧ K.flip.proj (b i) = t i ∧ G.Cross h (a i).val (b i).val :=
    Classical.choose_spec (Classical.choose_spec (e i))
  refine ⟨K.act P a,K.flip.act (P.flip h) b,?_,?_,
    K.crossing P _ _ (fun i => (a i).property) (fun i => (w i).2.2)⟩
  · exact (K.induced_eq P a).symm.trans
      (congrArg (K.induced P) (funext fun i => (w i).1))
  · exact (K.flip.induced_eq (P.flip h) b).symm.trans
      (congrArg (K.flip.induced (P.flip h)) (funext fun i => (w i).2.1))

#print axioms closed
#print axioms compatible
#print axioms induced_eq
#print axioms mapInc
end Band
end Graph
end Triad
