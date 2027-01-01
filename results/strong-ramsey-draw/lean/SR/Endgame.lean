import SR.Game
namespace SR

structure WF (p : Pos) : Prop where
  sA : ∀ u v, p.A u v = p.A v u
  sB : ∀ u v, p.B u v = p.B v u
  iA : ∀ u, p.A u u = false
  iB : ∀ u, p.B u u = false
  dj : ∀ u v, p.A u v = true → p.B u v = false

theorem WF.p1 {p u v} (h : WF p) (f : Free p u v) : WF (play1 p u v) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  obtain ⟨f1,f2,f3⟩ := f
  constructor <;> simp only [play1, addE] <;> grind

theorem WF.p2 {p u v} (h : WF p) (f : Free p u v) : WF (play2 p u v) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  obtain ⟨f1,f2,f3⟩ := f
  constructor <;> simp only [play2, addE] <;> grind

theorem Free.symm {p u v} (h : WF p) (f : Free p u v) : Free p v u :=
  ⟨f.1.symm, by rw [h.sA]; exact f.2.1, by rw [h.sB]; exact f.2.2⟩

theorem addE_comm (A : Gr) (u v) : addE A u v = addE A v u := by
  funext a b; simp only [addE]; grind

/-- number of claimed edges of the copy with base `xy` and common neighbours `a b c d` -/
def cnt (A : Gr) (x y a b c d : Nat) : Nat :=
  (A x y).toNat + ((A x a).toNat + (A y a).toNat) + ((A x b).toNat + (A y b).toNat)
    + ((A x c).toNat + (A y c).toNat) + ((A x d).toNat + (A y d).toNat)

/-- the copy has no edge in `B` -/
def Open (B : Gr) (x y a b c d : Nat) : Prop :=
  B x y = false ∧ B x a = false ∧ B y a = false ∧ B x b = false ∧ B y b = false ∧
  B x c = false ∧ B y c = false ∧ B x d = false ∧ B y d = false

def hit (u v a b : Nat) : Nat := if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0

theorem addE_toNat (A : Gr) (u v a b) : (addE A u v a b).toNat ≤ (A a b).toNat + hit u v a b := by
  simp only [addE, hit]; cases A a b <;> grind

theorem hits {x y a b c d} (h : D6 x y a b c d) (u v) :
    hit u v x y + (hit u v x a + hit u v y a) + (hit u v x b + hit u v y b)
      + (hit u v x c + hit u v y c) + (hit u v x d + hit u v y d) ≤ 1 := by
  unfold D6 at h; unfold hit; grind (splits := 40)

theorem cnt_add {x y a b c d} (A : Gr) (h : D6 x y a b c d) (u v) :
    cnt (addE A u v) x y a b c d ≤ cnt A x y a b c d + 1 := by
  have := hits h u v
  have e := addE_toNat A u v
  have := e x y; have := e x a; have := e y a; have := e x b; have := e y b
  have := e x c; have := e y c; have := e x d; have := e y d
  unfold cnt; omega

theorem open_mono {B x y a b c d u v} (h : Open (addE B u v) x y a b c d) : Open B x y a b c d := by
  simp only [Open, addE, Bool.or_eq_false_iff] at *; grind

theorem noG_of {p} (h : WF p) (n : ∀ x y a b c d, D6 x y a b c d → Open p.B x y a b c d → cnt p.A x y a b c d ≤ 8) :
    ¬ HasG p.A := by
  rintro ⟨x,y,a,b,c,d,hd,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  have := n x y a b c d hd ⟨h.dj _ _ h1,h.dj _ _ h2,h.dj _ _ h3,h.dj _ _ h4,h.dj _ _ h5,h.dj _ _ h6,
    h.dj _ _ h7,h.dj _ _ h8,h.dj _ _ h9⟩
  simp [cnt, h1,h2,h3,h4,h5,h6,h7,h8,h9] at this

/-- Player 1 has no threat -/
def NoThreat (p : Pos) : Prop :=
  ∀ x y a b c d, D6 x y a b c d → Open p.B x y a b c d → cnt p.A x y a b c d ≤ 7

theorem NoThreat.safe {p u v} (h : WF p) (n : NoThreat p) (f : Free p u v) : ¬ HasG (addE p.A u v) := by
  refine noG_of (h.p1 f) ?_
  intro x y a b c d hd ho
  have := n x y a b c d hd ho
  have := cnt_add p.A hd u v
  simp only [play1]; omega

/-- Player 2 can complete a copy at once. -/
def Win2 (p : Pos) : Prop := ∃ u v, Free p u v ∧ HasG (addE p.B u v)

def iso1 (p : Pos) (z : Nat) : Prop := ∀ v, p.A z v = false ∧ p.B z v = false

/-- `S` is closed: at every position in `S` (Player 2 to move), for every unused vertex `z`,
Player 2 has a legal answer on used vertices and `z` that wins, or after which every legal move of
Player 1 completes nothing and leads back into `S`. -/
def Used (p : Pos) (z v : Nat) : Prop := v = z ∨ ∃ w, p.A v w = true ∨ p.B v w = true

def Good (S : Pos → Prop) (p : Pos) (s t : Nat) : Prop :=
  Free p s t ∧ (HasG (addE p.B s t) ∨
    ∀ u v, Free (play2 p s t) u v → ¬ HasG (addE p.A u v) ∧ S (play1 (play2 p s t) u v))

def Closed (S : Pos → Prop) : Prop :=
  ∀ p, S p → ∀ z, iso1 p z → ∃ s t, Used p z s ∧ Used p z t ∧ Good S p s t

/-! ### Claim D -/
def CodD (A : Gr) (x : Nat) : Prop :=
  ∀ w a b c, A x w = true → a ≠ b → a ≠ c → b ≠ c → A x a = true → A w a = true →
    A x b = true → A w b = true → A x c = true → A w c = true → False

def DS (p : Pos) : Prop :=
  WF p ∧ NoThreat p ∧ ∃ x y a b c, x ≠ y ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    p.B x y = true ∧ p.B x a = true ∧ p.B y a = true ∧ p.B x b = true ∧ p.B y b = true ∧
    p.B x c = true ∧ p.B y c = true ∧ CodD p.A x

/-- the threat `xz` when Player 2 owns `yz` and three more common neighbours -/
theorem fourth {p : Pos} (h : WF p) {x y a b c z : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : p.B x y = true) (h1 : p.B x a = true) (h2 : p.B y a = true) (h3 : p.B x b = true)
    (h4 : p.B y b = true) (h5 : p.B x c = true) (h6 : p.B y c = true) (h7 : p.B y z = true)
    (f : Free p x z) : HasG (addE p.B x z) := by
  have i := h.iB
  have ne : ∀ {u v}, p.B u v = true → u ≠ v := by intro u v e q; subst q; simp [i] at e
  have n1 := ne hxy; have n2 := ne h1; have n3 := ne h2; have n4 := ne h3; have n5 := ne h4
  have n6 := ne h5; have n7 := ne h6; have n8 := ne h7
  obtain ⟨f1,f2,f3⟩ := f
  have a1 : a ≠ z := by rintro rfl; simp_all
  have a2 : b ≠ z := by rintro rfl; simp_all
  have a3 : c ≠ z := by rintro rfl; simp_all
  exact ⟨x,y,a,b,c,z, ⟨n1,n2,n4,n6,f1,n3,n5,n7,n8,hab,hac,a1,hbc,a2,a3⟩, by simp [addE, *], by simp [addE, *], by simp [addE, *], by simp [addE, *], by simp [addE, *], by simp [addE, *], by simp [addE, *], by simp [addE, *], by simp [addE, *]⟩

theorem noThreat_mono {p u v} (n : NoThreat p) : NoThreat (play2 p u v) :=
  fun x y a b c d hd ho => n x y a b c d hd (open_mono ho)

theorem tl (b : Bool) : b.toNat ≤ 1 := Bool.toNat_le b

/-- a vertex whose only edge goes to `x` is a main vertex of no big copy -/
theorem main_leaf {A : Gr} {x m k a b c d} (hd : D6 m k a b c d) (hz : ∀ v, A m v = true → v = x) :
    (A m k).toNat + (A m a).toNat + (A m b).toNat + (A m c).toNat + (A m d).toNat ≤ 1 := by
  unfold D6 at hd
  have e : ∀ v, (A m v).toNat ≤ if v = x then 1 else 0 := by
    intro v; have := hz v; cases h : A m v <;> grind
  have := e k; have := e a; have := e b; have := e c; have := e d
  grind

theorem cnt_swap (A : Gr) (s : ∀ u v, A u v = A v u) (x y a b c d) : cnt A x y a b c d = cnt A y x a b c d := by
  unfold cnt; rw [s x y]; omega

theorem addE_ne {A : Gr} {u v a b} (h : a ≠ v) (h' : b ≠ v) : addE A u v a b = A a b := by
  simp only [addE]; grind

/-- adding `xz` for an isolated `z` makes no threat when `CodD` holds at `x` -/
theorem noThreat_leaf {p : Pos} {x z} (h : WF p) (n : NoThreat p) (hxz : x ≠ z) (hz : ∀ v, p.A z v = false)
    (hc : CodD p.A x) : NoThreat (play1 p x z) := by
  have hz' : ∀ v, p.A v z = false := fun v => by rw [h.sA]; exact hz v
  have sA := h.sA
  have hl : ∀ v, addE p.A x z z v = true → v = x := by intro v; simp only [addE, hz]; grind
  have sA' : ∀ u v, addE p.A x z u v = addE p.A x z v u := by intro u v; simp only [addE, sA u v]; grind
  have hl' : ∀ v, addE p.A x z v z = true → v = x := by intro v; rw [sA']; exact hl v
  -- z in the first shared place
  have page : ∀ m k b c d, D6 m k z b c d → cnt p.A m k z b c d ≤ 7 → cnt (addE p.A x z) m k z b c d ≤ 7 := by
    intro m k b c d hd h0
    have hd' := hd; unfold D6 at hd'
    have r : ∀ u v, u ≠ z → v ≠ z → addE p.A x z u v = p.A u v := fun u v => addE_ne
    unfold cnt at h0 ⊢
    rw [r m k (by grind) (by grind), r m b (by grind) (by grind), r k b (by grind) (by grind),
      r m c (by grind) (by grind), r k c (by grind) (by grind), r m d (by grind) (by grind),
      r k d (by grind) (by grind)]
    have b1 := tl (p.A m k); have b2 := tl (p.A m b); have b3 := tl (p.A k b); have b4 := tl (p.A m c)
    have b5 := tl (p.A k c); have b6 := tl (p.A m d); have b7 := tl (p.A k d)
    have c1 := tl (addE p.A x z m z); have c2 := tl (addE p.A x z k z)
    have one : (addE p.A x z m z).toNat + (addE p.A x z k z).toNat ≤ 1 := by
      have := hl' m; have := hl' k
      cases h1 : addE p.A x z m z <;> cases h2 : addE p.A x z k z <;> grind
    by_cases full : (p.A m k).toNat + (p.A m b).toNat + (p.A k b).toNat + (p.A m c).toNat + (p.A k c).toNat
        + (p.A m d).toNat + (p.A k d).toNat = 7
    · have t : ∀ q : Bool, q.toNat = 1 → q = true := by decide
      have e1 := t (p.A m k) (by omega); have e2 := t (p.A m b) (by omega); have e3 := t (p.A k b) (by omega)
      have e4 := t (p.A m c) (by omega); have e5 := t (p.A k c) (by omega); have e6 := t (p.A m d) (by omega)
      have e7 := t (p.A k d) (by omega)
      have nm : m ≠ x := by
        rintro rfl; exact hc k b c d e1 (by grind) (by grind) (by grind) e2 e3 e4 e5 e6 e7
      have nk : k ≠ x := by
        rintro rfl; exact hc m b c d (by rw [sA]; exact e1) (by grind) (by grind) (by grind) e3 e2 e5 e4 e7 e6
      have := hl' m; have := hl' k
      have q1 : addE p.A x z m z = false := by grind
      have q2 : addE p.A x z k z = false := by grind
      rw [q1, q2]; simp; omega
    · omega
  intro m k a b c d hd ho
  have h0 := n m k a b c d hd ho
  have hd' := hd; unfold D6 at hd'
  simp only [play1]
  by_cases hm : m = z
  · subst hm; have := main_leaf hd hl
    have := tl (addE p.A x m k a); have := tl (addE p.A x m k b)
    have := tl (addE p.A x m k c); have := tl (addE p.A x m k d)
    unfold cnt; omega
  by_cases hk : k = z
  · subst hk; rw [cnt_swap _ sA']
    have hd2 : D6 k m a b c d := by unfold D6; grind
    have := main_leaf hd2 hl
    have := tl (addE p.A x k m a); have := tl (addE p.A x k m b)
    have := tl (addE p.A x k m c); have := tl (addE p.A x k m d)
    unfold cnt; omega
  by_cases h1 : a = z
  · subst h1; exact page _ _ _ _ _ hd h0
  by_cases h2 : b = z
  · subst h2; have := page m k a c d (by unfold D6; grind) (by unfold cnt at *; omega); unfold cnt at *; omega
  by_cases h3 : c = z
  · subst h3; have := page m k a b d (by unfold D6; grind) (by unfold cnt at *; omega); unfold cnt at *; omega
  by_cases h4 : d = z
  · subst h4; have := page m k a b c (by unfold D6; grind) (by unfold cnt at *; omega); unfold cnt at *; omega
  unfold cnt at *
  simp only [addE_ne hm hk, addE_ne hm h1, addE_ne hk h1, addE_ne hm h2, addE_ne hk h2, addE_ne hm h3,
    addE_ne hk h3, addE_ne hm h4, addE_ne hk h4]
  exact h0

theorem addE_mono {A : Gr} {u v a b} (h : A a b = true) : addE A u v a b = true := by simp [addE, h]
theorem addE_self (A : Gr) (u v) : addE A u v u v = true := by simp [addE]

theorem D_step {p z} (hD : DS p) (hz : iso1 p z) :
    ∃ s t, Used p z s ∧ Used p z t ∧ Good (fun q => DS q ∨ (WF q ∧ Win2 q)) p s t := by
  obtain ⟨h, n, x, y, a, b, c, hxy, hab, hac, hbc, e1, e2, e3, e4, e5, e6, e7, hc⟩ := hD
  have zx : z ≠ x := by rintro rfl; have := (hz y).2; simp_all
  have zy : z ≠ y := by rintro rfl; have := (hz x).2; rw [h.sB] at this; simp_all
  have fyz : Free p y z := ⟨zy.symm, by rw [h.sA]; exact (hz y).1, by rw [h.sB]; exact (hz y).2⟩
  refine ⟨y, z, Or.inr ⟨x, Or.inr (by rw [h.sB]; exact e1)⟩, Or.inl rfl, fyz, Or.inr ?_⟩
  intro u v f
  have h2 := h.p2 fyz
  have n2 : NoThreat (play2 p y z) := noThreat_mono n
  refine ⟨NoThreat.safe (p := play2 p y z) h2 n2 f, ?_⟩
  have fxz : Free (play2 p y z) x z := by
    refine ⟨zx.symm, by rw [h2.sA]; exact (hz x).1, ?_⟩
    have := (hz x).2; rw [h.sB] at this; simp only [play2, addE, this]; grind
  by_cases hq : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
  · left
    have : play1 (play2 p y z) u v = play1 (play2 p y z) x z := by
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [play1]; rw [addE_comm]
    rw [this]
    refine ⟨h2.p1 fxz, noThreat_leaf h2 n2 zx.symm (fun v => (hz v).1) hc, x, y, a, b, c, hxy, hab, hac, hbc,
      addE_mono e1, addE_mono e2, addE_mono e3, addE_mono e4, addE_mono e5, addE_mono e6, addE_mono e7, ?_⟩
    intro w a' b' c' hw ab ac bc i1 i2 i3 i4 i5 i6
    have hl : ∀ v, v ≠ x → addE p.A x z v z = false := by
      intro v hv; have := (hz v).1; rw [h.sA] at this; simp only [addE, this]; grind
    have wx : w ≠ x := by
      rintro rfl; have := h.iA w; simp only [play1, play2, addE, this] at hw; grind
    have hzl : ∀ v, addE p.A x z z v = true → v = x := by
      intro v; have := (hz v).1; simp only [addE, this]; grind
    simp only [play1, play2] at hw i1 i2 i3 i4 i5 i6
    have az : a' ≠ z := by rintro rfl; rw [hl w wx] at i2; cases i2
    have bz : b' ≠ z := by rintro rfl; rw [hl w wx] at i4; cases i4
    have cz : c' ≠ z := by rintro rfl; rw [hl w wx] at i6; cases i6
    have wz : w ≠ z := by
      rintro rfl; have := hzl _ i2; have := hzl _ i4; grind
    rw [addE_ne zx.symm az] at i1; rw [addE_ne wz az] at i2; rw [addE_ne zx.symm bz] at i3
    rw [addE_ne wz bz] at i4; rw [addE_ne zx.symm cz] at i5; rw [addE_ne wz cz] at i6
    rw [addE_ne zx.symm wz] at hw
    exact hc w a' b' c' hw ab ac bc i1 i2 i3 i4 i5 i6
  · right
    refine ⟨h2.p1 f, x, z, ⟨fxz.1, ?_, fxz.2.2⟩, ?_⟩
    · have := fxz.2.1; simp only [play1, play2, addE] at *; grind
    · exact fourth (p := play1 (play2 p y z) u v) (h2.p1 f) hab hac hbc (addE_mono e1) (addE_mono e2)
        (addE_mono e3) (addE_mono e4) (addE_mono e5) (addE_mono e6) (addE_mono e7) (addE_self _ _ _)
        ⟨fxz.1, by have := fxz.2.1; simp only [play1, play2, addE] at *; grind, fxz.2.2⟩
end SR
