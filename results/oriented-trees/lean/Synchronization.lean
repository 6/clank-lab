import Std

/-! Synchronizing positions in a band. Only the levels of the two walks matter.
The second walk goes from 0 to h. The first may instead return to 0 while
avoiding h. In that case the second walk must finish back at position zero. -/

namespace Triad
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

/-- The two obligations shared by the two endpoint problems. -/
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

structure Inputs : Prop where
  along : ∀ {h : Int}, 0 < h → ∀ a b : Trace h, Through b →
    flux a b 0 (cut h (a.z 0)) b.n = flux a b a.n (cut h (a.z a.n)) b.n
  ends : ∀ {h : Int}, 0 < h → ∀ a b : Trace h, Through b → ∀ i, i ≤ a.n →
    (a.z i = 0 ∨ a.z i = h) →
    flux a b i (cut h (a.z i)) b.n = mark a b i (if a.z i = 0 then 0 else b.n)

def Claim := ∀ {h : Int}, 0 < h → ∀ a b : Trace h, Through b →
  (Through a → Reach a b a.n b.n) ∧ (Returns a → Reach a b a.n 0)

theorem initial (a b : Trace h) (ha : a.z 0 = 0) (hb : b.z 0 = 0) :
    Reach a b 0 0 := by
  refine ⟨⟨⟨0, fun _ => 0, ?_, by simp⟩, fun _ => 0, fun _ => 0,
    ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ?_, by simp⟩⟩
  · have := a.bounds 0 (Nat.zero_le _)
    simp [ha] at this
    simp [this]
  · simp [ha,hb]

theorem main_of_inputs (I : Inputs) : Claim := by
  intro h pos a b hb
  have get (ha : a.z 0 = 0) (e : a.z a.n = 0 ∨ a.z a.n = h) :
      Reach a b a.n (if a.z a.n = 0 then 0 else b.n) := by
    have eq := I.along pos a b hb
    rw [I.ends pos a b hb 0 (Nat.zero_le _) (.inl ha),
        I.ends pos a b hb a.n (Nat.le_refl _) e, ite_eq_left ha] at eq
    classical
    by_cases ok : Reach a b a.n (if a.z a.n = 0 then 0 else b.n)
    · exact ok
    · simp [mark, initial a b ha hb.1, ok] at eq
  constructor
  · intro ha
    simpa [ha.2, Int.ne_of_gt pos] using get ha.1 (.inr ha.2)
  · intro ha
    simpa [ha.2.1] using get ha.1 (.inl ha.2.1)

#print axioms main_of_inputs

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
    l,t,by simp [l,t,s.start.1,s.start.2],by simp [l,t,Nat.not_succ_le_self],?_,steps⟩⟩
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

theorem synchronize : Claim := main_of_inputs ⟨along, ends⟩

#print axioms synchronize
end Sync
end Triad
