import Toronto.Base

/-!
Level synchronization. The signed crossing count proof is adapted from
the Toronto 18 synchronization lemma. Here we use both of its modes:
through a band and back to the starting point below the top.
-/
namespace Toronto.Timing
variable {h : Int}

def UnitStep (x y : Int) := y = x + 1 ∨ x = y + 1
def Neighbor (i j : Nat) := j = i + 1 ∨ i = j + 1

structure Trace (h : Int) where
  n : Nat
  z : Nat → Int
  bounds : ∀ i, i ≤ n → 0 ≤ z i ∧ z i ≤ h
  step : ∀ i, i < n → UnitStep (z i) (z (i+1))

structure Schedule (a b : Trace h) (p q : Nat) where
  clock : Trace h
  left : Nat → Nat
  right : Nat → Nat
  start : left 0 = 0 ∧ right 0 = 0
  finish : left clock.n = p ∧ right clock.n = q
  valid : ∀ i, i ≤ clock.n →
    left i ≤ a.n ∧ right i ≤ b.n ∧ clock.z i = a.z (left i) ∧ clock.z i = b.z (right i)
  step : ∀ i, i < clock.n →
    Neighbor (left i) (left (i+1)) ∧ Neighbor (right i) (right (i+1))

def Through (a : Trace h) := a.z 0 = 0 ∧ a.z a.n = h
def Returns (a : Trace h) := a.z 0 = 0 ∧ a.z a.n = 0 ∧ ∀ i, i ≤ a.n → a.z i < h

namespace Sync

/-- Reachable pairs in the synchronized product, including repeated visits. -/
def Reach (a b : Trace h) (i j : Nat) := Nonempty (Schedule a b i j)
noncomputable def mark (a b : Trace h) (i j : Nat) : Int := by
  classical
  exact if Reach a b i j then 1 else 0

def tick (k x y u v : Int) : Int :=
  if x = k ∧ y = k+1 then u + v else
  if y = k ∧ x = k+1 then -(u + v) else 0

/-- Signed count of crossings of the gap k to k+1 along b. In a row at
either side of the gap, only the endpoint at the row level can be marked. -/
noncomputable def flux (a b : Trace h) (i : Nat) (k : Int) : Nat → Int
  | 0 => 0
  | j+1 => flux a b i k j + tick k (b.z j) (b.z (j+1)) (mark a b i j) (mark a b i (j+1))

def cut (h x : Int) := if x = h then h-1 else x

theorem initial (a b : Trace h) (ha : a.z 0 = 0) (hb : b.z 0 = 0) :
    Reach a b 0 0 := by
  refine ⟨⟨⟨0, fun _ => 0, ?_, by simp⟩, fun _ => 0, fun _ => 0,
    ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ?_, by simp⟩⟩
  · have := a.bounds 0 (Nat.zero_le _)
    simp [ha] at this
    simp [this]
  · simp [ha,hb]

variable {a b : Trace h} {i j p q : Nat}

theorem level (r : Reach a b i j) : a.z i = b.z j := by
  obtain ⟨s⟩ := r
  have w := (s.valid _ (Nat.le_refl _)).2.2
  rw [s.finish.1, s.finish.2] at w
  exact w.1.symm.trans w.2

theorem extend (r : Reach a b i j)
    (ip : Neighbor i p) (jq : Neighbor j q)
    (hp : p ≤ a.n) (hq : q ≤ b.n) (eq : a.z p = b.z q) :
    Reach a b p q := by
  obtain ⟨s⟩ := r
  let n := s.clock.n
  let l := fun k => if k ≤ n then s.left k else p
  let t := fun k => if k ≤ n then s.right k else q
  have steps : ∀ k, k < n+1 → Neighbor (l k) (l (k+1)) ∧ Neighbor (t k) (t (k+1)) := by
    intro k hk
    by_cases e : k = n
    · subst k
      simpa [l,t,Nat.not_succ_le_self,n,s.finish.1,s.finish.2] using And.intro ip jq
    · have hkn : k+1 ≤ n := by omega
      simpa [l,t,hkn,show k ≤ n by omega] using s.step k hkn
  have valid : ∀ k, k ≤ n+1 → l k ≤ a.n ∧ t k ≤ b.n ∧ a.z (l k) = b.z (t k) := by
    intro k _
    by_cases hk : k ≤ n
    · obtain ⟨u,v,w,x⟩ := s.valid k hk
      simpa [l,t,hk] using And.intro u (And.intro v (w.symm.trans x))
    · simp [l,t,hk,hp,hq,eq]
  refine ⟨⟨⟨n+1,fun k => a.z (l k),fun k hk => a.bounds _ (valid k hk).1,?_⟩,
    l,t,by simp [l,t,s.start.1,s.start.2],by simp [l,t],?_,steps⟩⟩
  · intro k hk
    have u := (valid k (Nat.le_of_lt hk)).1
    have v := (valid (k+1) hk).1
    rcases (steps k hk).1 with e|e
    · rw [e] at v ⊢
      exact a.step _ v
    · rw [e] at u ⊢
      exact Or.symm (a.step _ u)
  · intro k hk
    obtain ⟨u,v,w⟩ := valid k hk
    exact ⟨u,v,rfl,w⟩

theorem unmarked (ne : a.z i ≠ b.z j) : mark a b i j = 0 := by
  simp [mark, show ¬ Reach a b i j from fun r => ne (level r)]

theorem across (ip : Neighbor i p) (jq : Neighbor j q)
    (hi : i ≤ a.n) (hj : j ≤ b.n) (hp : p ≤ a.n) (hq : q ≤ b.n)
    (e : a.z i = b.z j) (f : a.z p = b.z q) : mark a b i j = mark a b p q := by
  have iff : Reach a b i j ↔ Reach a b p q :=
    ⟨fun r => extend r ip jq hp hq f, fun r => extend r (Or.symm ip) (Or.symm jq) hi hj e⟩
  by_cases ok : Reach a b i j
  · simp [mark,ok,iff.mp ok]
  · simp [mark,ok,mt iff.mpr ok]

/-- The two rows on opposite sides count exactly the same crossing edges. -/
theorem adjacent (ip : Neighbor i p) (hi : i ≤ a.n) (hp : p ≤ a.n)
    (up : a.z p = a.z i + 1) (j : Nat) (hj : j ≤ b.n) :
    flux a b i (a.z i) j = flux a b p (a.z i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    rw [flux, flux, ih hj']
    unfold tick
    split
    · rename_i e
      rw [unmarked (a := a) (b := b) (i := i) (j := j+1) (by omega),
          unmarked (a := a) (b := b) (i := p) (j := j) (by omega),
          across ip (.inl rfl) hi hj' hp hj e.1.symm (by omega)]
      omega
    · split
      · rename_i e
        rw [unmarked (a := a) (b := b) (i := i) (j := j) (by omega),
            unmarked (a := a) (b := b) (i := p) (j := j+1) (by omega),
            across ip (.inr rfl) hi hj hp hj' e.1.symm (by omega)]
        omega
      · rfl

private theorem balance (k x y u v : Int) (s : UnitStep x y)
    (hu : k ≠ x → u = 0) (hv : k ≠ y → v = 0) :
    tick k x y u v - tick (k-1) x y u v = u - v := by
  unfold tick UnitStep at *
  split <;> split <;> try split
  all_goals try split
  all_goals omega

/-- Changing the cut by one telescopes. Repeated visits in the interior
cancel even if they are visits to an extreme. -/
theorem telescope (a b : Trace h) (i j : Nat) (hj : j ≤ b.n) :
    flux a b i (a.z i) j - flux a b i (a.z i - 1) j = mark a b i 0 - mark a b i j := by
  induction j with
  | zero => simp [flux]
  | succ j ih =>
    have prev := ih (Nat.le_of_succ_le hj)
    have e := balance (a.z i) _ _ (mark a b i j) (mark a b i (j+1)) (b.step j hj)
      (fun ne => unmarked ne) (fun ne => unmarked ne)
    rw [flux, flux]
    omega

theorem outside (a b : Trace h) (i : Nat) (k : Int) (out : k < 0 ∨ h ≤ k)
    (j : Nat) (hj : j ≤ b.n) : flux a b i k j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have u := b.bounds j (Nat.le_of_succ_le hj)
    have v := b.bounds (j+1) hj
    rw [flux, ih (Nat.le_of_succ_le hj)]
    unfold tick
    split
    · omega
    · split <;> omega

theorem ends (pos : 0 < h) (a b : Trace h) (hb : Through b) (i : Nat) (_hi : i ≤ a.n)
    (e : a.z i = 0 ∨ a.z i = h) :
    flux a b i (cut h (a.z i)) b.n = mark a b i (if a.z i = 0 then 0 else b.n) := by
  have v := telescope a b i _ (Nat.le_refl _)
  obtain ⟨start,finish⟩ := hb
  unfold cut
  rcases e with e|e
  · rw [outside a b i (a.z i - 1) (.inl (by omega)) _ (Nat.le_refl _),
        unmarked (a := a) (b := b) (i := i) (j := b.n) (by omega)] at v
    rw [ite_eq_right (by omega), ite_eq_left e]
    omega
  · rw [outside a b i _ (.inr (by omega)) _ (Nat.le_refl _),
        unmarked (a := a) (b := b) (i := i) (j := 0) (by omega), e] at v
    rw [ite_eq_left e, ite_eq_right (by omega)]
    omega

theorem onGap (a b : Trace h) (hb : Through b) (i : Nat) (k : Int)
    (lo : 0 ≤ k) (hi : k < h) (touch : a.z i = k ∨ a.z i = k+1) :
    flux a b i (cut h (a.z i)) b.n = flux a b i k b.n := by
  by_cases ok : cut h (a.z i) = k
  · rw [ok]
  unfold cut at *
  have v := telescope a b i _ (Nat.le_refl _)
  obtain ⟨start,finish⟩ := hb
  split at ok
  · omega
  · rename_i notTop
    rw [unmarked (a := a) (b := b) (i := i) (j := 0) (by omega),
        unmarked (a := a) (b := b) (i := i) (j := b.n) (by omega),
        show a.z i - 1 = k by omega] at v
    rw [ite_eq_right notTop]
    omega

theorem along (_pos : 0 < h) (a b : Trace h) (hb : Through b) :
    flux a b 0 (cut h (a.z 0)) b.n = flux a b a.n (cut h (a.z a.n)) b.n := by
  have rise (u v : Nat) (uv : Neighbor u v) (hu : u ≤ a.n) (hv : v ≤ a.n)
      (up : a.z v = a.z u + 1) :
      flux a b u (cut h (a.z u)) b.n = flux a b v (cut h (a.z v)) b.n := by
    have lo := (a.bounds u hu).1
    have hi : a.z u < h := by have := a.bounds v hv; omega
    rw [onGap a b hb u _ lo hi (.inl rfl), onGap a b hb v _ lo hi (.inr up)]
    exact adjacent uv hu hv up _ (Nat.le_refl _)
  suffices ∀ i, i ≤ a.n → flux a b 0 (cut h (a.z 0)) b.n =
      flux a b i (cut h (a.z i)) b.n from this _ (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have h' := Nat.le_of_succ_le hi
    rw [ih h']
    rcases a.step i hi with up|down
    · exact rise _ _ (.inl rfl) h' hi up
    · exact (rise _ _ (.inr rfl) hi h' down).symm

theorem synchronize {h : Int} (pos : 0 < h) (a b : Trace h) (hb : Through b) :
    (Through a → Reach a b a.n b.n) ∧ (Returns a → Reach a b a.n 0) := by
  have get (ha : a.z 0 = 0) (e : a.z a.n = 0 ∨ a.z a.n = h) :
      Reach a b a.n (if a.z a.n = 0 then 0 else b.n) := by
    have eq := along pos a b hb
    rw [ends pos a b hb 0 (Nat.zero_le _) (.inl ha),
        ends pos a b hb a.n (Nat.le_refl _) e, ite_eq_left ha] at eq
    classical
    by_cases ok : Reach a b a.n (if a.z a.n = 0 then 0 else b.n)
    · exact ok
    · simp [mark, initial a b ha hb.1, ok] at eq
  constructor
  · intro ha
    simpa [ha.2, Int.ne_of_gt pos] using get ha.1 (.inr ha.2)
  · intro ha
    simpa [ha.2.1] using get ha.1 (.inl ha.2.1)

end Sync
end Toronto.Timing

/-! Synchronize walks by their level traces. When pointwise multiplication
is anchored at either end, the offset from the trace vanishes throughout. -/
namespace Toronto.Tree
open Timing

variable {V : Type} {T : Tree V} {l h : ℤ} {a b c d x y : V}

theorem paired_step (ab : T.Adj a b) (cd : T.Adj c d)
    (same : T.z a = T.z c) (same' : T.z b = T.z d) :
    T.Adj (T.f a c) (T.f b d) ∧
    T.z (T.f b d) - T.z b = T.z (T.f a c) - T.z a := by
  rcases ab with e|e <;> rcases cd with f|f
  · exact ⟨.inl (T.poly e f), by have := T.rise (T.poly e f); have := T.rise e; omega⟩
  · have := T.rise e; have := T.rise f; omega
  · have := T.rise e; have := T.rise f; omega
  · exact ⟨.inr (T.poly e f), by have := T.rise (T.poly e f); have := T.rise e; omega⟩

def Follows (T : Tree V) (l : ℤ) {r : ℤ} (t : Trace r) (u : ℕ → V) :=
  (∀ i, i ≤ t.n → T.z (u i) = l + t.z i) ∧
  (∀ i, i < t.n → T.Adj (u i) (u (i+1)))

theorem conn_trace {L H : ℤ} (p : T.Conn L H a b) (lo : l ≤ L) (hi : H ≤ h) :
    ∃ (t : Trace (h-l)) (u : ℕ → V), T.Follows l t u ∧ u 0 = a ∧ u t.n = b ∧
      ∀ i, i ≤ t.n → T.InBand L H (u i) := by
  suffices ∃ (n : ℕ) (u : ℕ → V), u 0 = a ∧ u n = b ∧ (∀ i, i ≤ n → T.InBand L H (u i)) ∧
      ∀ i, i < n → T.Adj (u i) (u (i+1)) by
    obtain ⟨n,u,start,finish,bounds,adj⟩ := this
    let t : Trace (h-l) := ⟨n,fun i => T.z (u i) - l, fun i hi' => by
      have e := bounds i hi'
      unfold InBand at e
      omega, fun i hi' => by
        unfold UnitStep
        rcases adj i hi' with e|e <;> have := T.rise e <;> omega⟩
    exact ⟨t,u,⟨fun i _ => by change T.z (u i) = l + (T.z (u i) - l); omega,adj⟩,
      start,finish,bounds⟩
  induction p with
  | refl ha => exact ⟨0,fun _ => a,rfl,rfl,fun _ _ => ha,by simp⟩
  | @step y z _ yz hz ih =>
    obtain ⟨n,u,start,finish,bounds,adj⟩ := ih
    refine ⟨n+1, fun i => if i ≤ n then u i else z, by simp [start],
      by simp, fun i _ => ?_, fun i hi' => ?_⟩
    · dsimp only; split
      · exact bounds i (by assumption)
      · exact hz
    · by_cases e : i = n
      · subst i; simpa [finish] using yz
      · simpa [show i ≤ n by omega,show i+1 ≤ n by omega] using adj i (by omega)

variable {r : ℤ} {t : Trace r} {u v : ℕ → V}

theorem Follows.retime (p : T.Follows l t u) {s : Trace r} (f : ℕ → ℕ)
    (valid : ∀ i, i ≤ s.n → f i ≤ t.n ∧ s.z i = t.z (f i))
    (step : ∀ i, i < s.n → Neighbor (f i) (f (i+1))) : T.Follows l s (u ∘ f) := by
  constructor
  · intro i hi
    rw [(valid _ hi).2]
    exact p.1 _ (valid i hi).1
  · intro i hi
    have a := (valid i (by omega)).1
    have b := (valid (i+1) hi).1
    simp only [Function.comp_apply]
    rcases step i hi with e|e
    · rw [e] at b ⊢
      exact p.2 _ b
    · rw [e] at a ⊢
      exact (p.2 _ a).symm

theorem Follows.mul (p : T.Follows l t u) (q : T.Follows l t v)
    (pin : T.z (T.f (u 0) (v 0)) = l + t.z 0 ∨
      T.z (T.f (u t.n) (v t.n)) = l + t.z t.n) :
    T.Follows l t (fun i => T.f (u i) (v i)) := by
  have edge (i) (hi : i < t.n) := paired_step (p.2 i hi) (q.2 i hi)
    ((p.1 i (by omega)).trans (q.1 i (by omega)).symm)
    ((p.1 _ hi).trans (q.1 _ hi).symm)
  have offset (i) (hi : i ≤ t.n) : T.z (T.f (u i) (v i)) - T.z (u i) =
      T.z (T.f (u 0) (v 0)) - T.z (u 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (edge i hi).2.trans (ih (by omega))
  refine ⟨fun i hi => ?_,fun i hi => (edge i hi).1⟩
  have := p.1 i hi
  have := p.1 0 (by omega)
  have := p.1 _ le_rfl
  have := offset i hi
  have := offset _ le_rfl
  dsimp only
  omega

theorem Follows.connect (p : T.Follows l t u) {L H : ℤ}
    (bounds : ∀ i, i ≤ t.n → T.InBand L H (u i)) (n) (hn : n ≤ t.n) :
    T.Conn L H (u 0) (u n) := by
  induction n with
  | zero => exact .refl (bounds _ hn)
  | succ n ih => exact .step (ih (by omega)) (p.2 n hn) (bounds _ hn)

theorem conn_through (p : T.Conn l h a b) (ha : T.z a = l) (hb : T.z b = h) :
    ∃ (t : Trace (h-l)) (u : ℕ → V), T.Follows l t u ∧ u 0 = a ∧ u t.n = b ∧ Through t := by
  obtain ⟨t,u,r,e,f,_⟩ := conn_trace p le_rfl le_rfl
  have i := r.1 0 (by omega)
  have j := r.1 _ le_rfl
  rw [e] at i
  rw [f] at j
  exact ⟨t,u,r,e,f,by unfold Through; omega⟩

private theorem product_walk {s : Trace r} {k : ℕ} {H : ℤ}
    (p : T.Follows l t u) (q : T.Follows l s v) (e : Schedule t s t.n k)
    (bounds : ∀ i, i ≤ t.n → T.InBand l H (u i))
    (pin : T.z (T.f (u 0) (v 0)) = T.z (u 0) ∨
      T.z (T.f (u t.n) (v k)) = T.z (u t.n)) :
    T.Conn l H (T.f (u 0) (v 0)) (T.f (u t.n) (v k)) ∧
    T.z (T.f (u 0) (v 0)) = T.z (u 0) ∧ T.z (T.f (u t.n) (v k)) = T.z (u t.n) := by
  have P := p.retime (s := e.clock) e.left (fun i hi => ⟨(e.valid i hi).1,
    (e.valid i hi).2.2.1⟩) fun i hi => (e.step i hi).1
  have Q := q.retime (s := e.clock) e.right (fun i hi => ⟨(e.valid i hi).2.1,
    (e.valid i hi).2.2.2⟩) fun i hi => (e.step i hi).2
  have R := P.mul Q (by
    rw [← P.1 0 (by omega),← P.1 _ le_rfl]
    simpa [e.start.1,e.start.2,e.finish.1,e.finish.2] using pin)
  have eq (i) (hi : i ≤ e.clock.n) := (R.1 i hi).trans (P.1 i hi).symm
  have c := R.connect (L := l) (H := H) (fun i hi => by
    unfold InBand
    rw [eq i hi]
    exact bounds _ (e.valid i hi).1) _ le_rfl
  simpa [e.start.1,e.start.2,e.finish.1,e.finish.2] using
    And.intro c (And.intro (eq 0 (by omega)) (eq _ le_rfl))

theorem conn_product (pos : l ≤ h)
    (ha : T.z a = l) (hb : T.z b = l) (hc : T.z c = h) (hd : T.z d = h)
    (ac : T.Conn l h a c) (bd : T.Conn l h b d)
    (pin : T.z (T.f a b) = l ∨ T.z (T.f c d) = h) :
    T.Conn l h (T.f a b) (T.f c d) ∧ T.z (T.f a b) = l ∧ T.z (T.f c d) = h := by
  rcases pos.eq_or_lt with e|e
  · have single {u v} (p : T.Conn l h u v) : u = v := by
      cases p with
      | refl => rfl
      | step p uv hv =>
        have := p.right
        unfold InBand at *
        rcases uv with f|f <;> have := T.rise f <;> omega
    subst h
    obtain rfl := single ac
    obtain rfl := single bd
    exact ⟨.refl (by unfold InBand; omega),by omega,by omega⟩
  obtain ⟨t,u,p,u0,un,ht⟩ := conn_through ac ha hc
  obtain ⟨s,v,q,v0,vn,hs⟩ := conn_through bd hb hd
  obtain ⟨sched⟩ := (Sync.synchronize (by omega) t s hs).1 ht
  have R := product_walk (H := h) p q sched
    (fun i hi => by unfold InBand; rw [p.1 i hi]; have := t.bounds i hi; omega)
    (by simpa [u0,v0,un,vn,ha,hc] using pin)
  simpa [u0,v0,un,vn,ha,hc] using R

theorem bottom_closed (T : Tree V) (l h : ℤ) (x y : V) (pos : l < h)
    (_hx : T.z x = l) (hy : T.z y = h) (xy : T.Conn l h x y) :
    T.Closed {z | T.Conn l h x z ∧ T.z z = l} := by
  intro a b ha hb
  have r := conn_product pos.le ha.2 hb.2 hy hy (ha.1.symm.trans xy) (hb.1.symm.trans xy)
    (.inr (by rw [T.idem, hy]))
  rw [T.idem] at r
  exact ⟨xy.trans r.1.symm,r.2.1⟩

theorem top_closed (T : Tree V) (l h : ℤ) (x y : V) (pos : l < h)
    (_hx : T.z x = h) (hy : T.z y = l) (xy : T.Conn l h x y) :
    T.Closed {z | T.Conn l h x z ∧ T.z z = h} := by
  intro a b ha hb
  have r := conn_product pos.le hy hy ha.2 hb.2 (xy.symm.trans ha.1) (xy.symm.trans hb.1)
    (.inl (by rw [T.idem, hy]))
  rw [T.idem] at r
  exact ⟨xy.trans r.1,r.2.2⟩

theorem jump_mul (T : Tree V) {l h : ℤ} {a b c d x y : V} (pos : l < h)
    (ha : T.z a = l) (hb : T.z b = l) (hc : T.z c = l) (hd : T.z d = l)
    (hx : T.z x = h) (hy : T.z y = h) (ax : T.Conn l h a x) (by' : T.Conn l h b y)
    (ac : T.Conn l h a c) (bd : T.Conn l h b d) (pin : T.z (T.f a b) = l) :
    T.Conn l h (T.f a b) (T.f c d) := by
  have p := conn_product pos.le ha hb hx hy ax by' (.inl pin)
  have q := conn_product pos.le hc hd hx hy (ac.symm.trans ax) (bd.symm.trans by') (.inr p.2.2)
  exact p.1.trans q.1.symm

private theorem compat_left (pos : l < h) (ha : T.z a = l) (hb : T.z b = l)
    (hc : T.z c = l) (hy : T.z y = h) (by' : T.Conn l h b y)
    (ac : T.Conn l (h-1) a c) (pin : T.z (T.f a b) = l) :
    T.Conn l (h-1) (T.f a b) (T.f c b) := by
  obtain ⟨t,u,p,u0,un,bounds⟩ := conn_trace (h := h) ac le_rfl (by omega)
  obtain ⟨s,v,q,v0,_,hs⟩ := conn_through by' hb hy
  have ht : Returns t := by
    have i := p.1 0 (by omega)
    have j := p.1 _ le_rfl
    rw [u0] at i
    rw [un] at j
    refine ⟨by omega,by omega,fun k hk => ?_⟩
    have := (bounds k hk).2
    have := p.1 k hk
    omega
  obtain ⟨sched⟩ := (Sync.synchronize (by omega) t s hs).2 ht
  have R := product_walk p q sched bounds (.inl (by rw [u0,v0,pin,ha]))
  simpa [u0,v0,un] using R.1

theorem bottom_compat (T : Tree V) {l h : ℤ} {x y a b c d : V}
    (pos : l < h) (hx : T.z x = l) (hy : T.z y = h) (xy : T.Conn l h x y)
    (ha : T.z a = l) (hb : T.z b = l) (hc : T.z c = l) (hd : T.z d = l)
    (xa : T.Conn l h x a) (xb : T.Conn l h x b)
    (ac : T.Conn l (h-1) a c) (bd : T.Conn l (h-1) b d) :
    T.Conn l (h-1) (T.f a b) (T.f c d) := by
  have cl := T.bottom_closed l h x y pos hx hy xy
  have xc := xa.trans (ac.mono le_rfl (by omega))
  have p := compat_left pos ha hb hc hy (xb.symm.trans xy) ac
    (cl ⟨xa,ha⟩ ⟨xb,hb⟩).2
  have q := compat_left pos hb hc hd hy (xc.symm.trans xy) bd
    (cl ⟨xb,hb⟩ ⟨xc,hc⟩).2
  rw [T.comm b c,T.comm d c] at q
  exact p.trans q

theorem top_compat (T : Tree V) {l h : ℤ} {x y a b c d : V}
    (pos : l < h) (hx : T.z x = h) (hy : T.z y = l) (xy : T.Conn l h x y)
    (ha : T.z a = h) (hb : T.z b = h) (hc : T.z c = h) (hd : T.z d = h)
    (xa : T.Conn l h x a) (xb : T.Conn l h x b)
    (ac : T.Conn (l+1) h a c) (bd : T.Conn (l+1) h b d) :
    T.Conn (l+1) h (T.f a b) (T.f c d) := by
  have e : -(-l-1) = l+1 := by omega
  have w := T.flip.bottom_compat (l := -h) (h := -l) (a := a) (b := b) (c := c) (d := d)
    (x := x) (y := y) (by omega) (by simp [flip,hx]) (by simp [flip,hy])
    (by simpa [conn_flip] using xy) (by simp [flip,ha]) (by simp [flip,hb])
    (by simp [flip,hc]) (by simp [flip,hd]) (by simpa [conn_flip] using xa)
    (by simpa [conn_flip] using xb) (by simpa [conn_flip,e] using ac)
    (by simpa [conn_flip,e] using bd)
  rw [conn_flip, e, neg_neg] at w
  exact w

private theorem adj_dist (p : T.Adj a b) : T.z b = T.z a + 1 ∨ T.z a = T.z b + 1 :=
  p.imp T.rise T.rise

private theorem cross_connect (pos : l < h) (p : T.Cross l h a c) : T.Conn l h a c := by
  obtain ⟨ha,hc,p⟩ := p
  have ca : T.Conn l h a a := .refl (by unfold InBand; omega)
  have c' : T.InBand l h c := by unfold InBand; omega
  rcases p with ac|⟨u,v,au,uv,vc⟩
  · exact ca.step ac c'
  have w := uv.mono (a := l) (b := h) (by omega) (by omega)
  exact ((ca.step au w.left).trans w).step vc c'

/-- For a nontrivial interior, synchronize just the parts of the two
crossings in that interior. Their first edges anchor the level there. -/
theorem cross_mul (T : Tree V) {l h : ℤ} {a b c d : V} (pos : l < h)
    (ha : T.z a = l) (hb : T.z b = l) (hc : T.z c = h) (hd : T.z d = h)
    (ab : T.Conn l h a b) (ac : T.Cross l h a c) (bd : T.Cross l h b d) :
    T.Cross l h (T.f a b) (T.f c d) := by
  have pac := cross_connect pos ac
  have pbd := cross_connect pos bd
  have lo := (T.bottom_closed l h a c pos ha hc pac ⟨.refl ab.left, ha⟩ ⟨ab,hb⟩).2
  have hi := (T.top_closed l h c a pos hc ha pac.symm ⟨.refl pac.right,hc⟩
    ⟨pac.symm.trans (ab.trans pbd),hd⟩).2
  refine ⟨lo,hi,?_⟩
  rcases ac.2.2 with e|⟨u,v,au,uv,vc⟩ <;> rcases bd.2.2 with f|⟨w,z,bw,wz,zd⟩
  · exact .inl (paired_step e f (by omega) (by omega)).1
  · have := adj_dist e
    have := wz.left
    unfold InBand at *
    omega
  · have := adj_dist f
    have := uv.left
    unfold InBand at *
    omega
  · have a₁ := uv.left
    have a₂ := uv.right
    have b₁ := wz.left
    have b₂ := wz.right
    unfold InBand at a₁ a₂ b₁ b₂
    have := adj_dist au
    have := adj_dist vc
    have := adj_dist bw
    have := adj_dist zd
    have p := paired_step au bw (by omega) (by omega)
    have q := paired_step vc zd (by omega) (by omega)
    exact .inr ⟨_,_, p.1, (conn_product (by omega) (by omega) (by omega) (by omega)
      (by omega) uv wz (.inl (by omega))).1,q.1⟩

end Toronto.Tree
