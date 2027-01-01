import SR.Endgame
namespace SR

/-- open copies whose base avoids `x` hold at most `5+i` of Player 1's edges -/
def Few (i x : Nat) (p : Pos) : Prop :=
  ∀ m k a b c d, D6 m k a b c d → Open p.B m k a b c d → m ≠ x → k ≠ x → cnt p.A m k a b c d ≤ 5 + i

def both (A : Gr) (x w a : Nat) : Nat := (A x a && A w a).toNat

/-- `[xw] +` common neighbours of `x` and `w` is at most `1+i`, unless `xw` is Player 2's -/
def Cod (i x : Nat) (p : Pos) : Prop :=
  ∀ w a b c d, D6 x w a b c d → p.B x w = false →
    (p.A x w).toNat + both p.A x w a + both p.A x w b + both p.A x w c + both p.A x w d ≤ 1 + i

theorem Few.mono {i x p u v} (h : Few i x p) : Few i x (play2 p u v) :=
  fun m k a b c d hd ho h1 h2 => h m k a b c d hd (open_mono ho) h1 h2

theorem Cod.mono {i x p u v} (h : Cod i x p) : Cod i x (play2 p u v) := by
  intro w a b c d hd ho
  refine h w a b c d hd ?_
  simp only [play2, addE, Bool.or_eq_false_iff] at ho; exact ho.1.1

theorem Few.add {i x p} (h : Few i x p) (u v) : Few (i+1) x (play1 p u v) := by
  intro m k a b c d hd ho h1 h2
  have := h m k a b c d hd ho h1 h2
  have := cnt_add p.A hd u v
  simp only [play1]; omega

theorem both_add {A : Gr} {u v x w a} (hxw : x ≠ w) :
    both (addE A u v) x w a ≤ both A x w a + hit u v x a + hit u v w a := by
  simp only [both, addE, hit]; cases A x a <;> cases A w a <;> grind

theorem Cod.add {i x p} (h : Cod i x p) (u v) : Cod (i+1) x (play1 p u v) := by
  intro w a b c d hd ho
  have := h w a b c d hd ho
  have := hits hd u v
  have := addE_toNat p.A u v x w
  have := both_add (A := p.A) (u := u) (v := v) (a := a) hd.1
  have := both_add (A := p.A) (u := u) (v := v) (a := b) hd.1
  have := both_add (A := p.A) (u := u) (v := v) (a := c) hd.1
  have := both_add (A := p.A) (u := u) (v := v) (a := d) hd.1
  simp only [play1]; omega

/-- a leaf `xz` at an isolated `z` costs nothing -/
theorem Few.leaf {i x p z} (hw : WF p) (h : Few i x p) (hxz : x ≠ z) (hz : ∀ v, p.A z v = false) :
    Few i x (play1 p x z) := by
  have hl : ∀ v, addE p.A x z z v = true → v = x := by intro v; simp only [addE, hz]; grind
  have sA' : ∀ u v, addE p.A x z u v = addE p.A x z v u := by
    intro u v; simp only [addE, hw.sA u v]; grind
  intro m k a b c d hd ho h1 h2
  have h0 := h m k a b c d hd ho h1 h2
  simp only [play1]
  by_cases hm : m = z
  · subst hm; have := main_leaf hd hl
    have := tl (addE p.A x m k a); have := tl (addE p.A x m k b)
    have := tl (addE p.A x m k c); have := tl (addE p.A x m k d)
    unfold cnt; omega
  by_cases hk : k = z
  · subst hk; rw [cnt_swap _ sA']
    have hd2 : D6 k m a b c d := by unfold D6 at *; grind
    have := main_leaf hd2 hl
    have := tl (addE p.A x k m a); have := tl (addE p.A x k m b)
    have := tl (addE p.A x k m c); have := tl (addE p.A x k m d)
    unfold cnt; omega
  have r : ∀ u v, u ≠ x → u ≠ z → addE p.A x z u v = p.A u v := by
    intro u v; simp only [addE]; grind
  unfold cnt at *
  simp only [r m _ h1 hm, r k _ h2 hk]; exact h0

theorem Cod.leaf {i x p z} (hw : WF p) (h : Cod i x p) (hxz : x ≠ z) (hz : ∀ v, p.A z v = false) :
    Cod i x (play1 p x z) := by
  intro w a b c d hd ho
  have h0 := h w a b c d hd ho
  have hl : ∀ v, addE p.A x z z v = true → v = x := by intro v; simp only [addE, hz]; grind
  have hz' : ∀ v, p.A v z = false := fun v => by rw [hw.sA]; exact hz v
  simp only [play1]
  have hd' := hd; unfold D6 at hd'
  by_cases hq : w = z
  · subst hq
    have e : ∀ v, v ≠ x → both (addE p.A x w) x w v = 0 := by
      intro v hv; have := hl v; simp only [both]; cases q : addE p.A x w w v <;> grind
    rw [e a (by grind), e b (by grind), e c (by grind), e d (by grind)]
    have := tl (addE p.A x w x w); omega
  · have e : ∀ v, both (addE p.A x z) x w v = both p.A x w v := by
      intro v
      by_cases hv : v = z
      · subst hv
        have : addE p.A x v w v = false := by simp only [addE, hz']; grind
        simp [both, this, hz']
      · simp only [both]; rw [addE_ne hxz hv, addE_ne hq hv]
    rw [e, e, e, e, addE_ne hxz hq]; exact h0

theorem cnt_le_cod (A : Gr) (x w a b c d) :
    cnt A x w a b c d ≤ 4 + ((A x w).toNat + both A x w a + both A x w b + both A x w c + both A x w d) := by
  have e : ∀ v, (A x v).toNat + (A w v).toNat ≤ 1 + both A x w v := by
    intro v; simp only [both]; cases A x v <;> cases A w v <;> decide
  have := e a; have := e b; have := e c; have := e d
  unfold cnt; omega

theorem noG_T {i x p u v} (hw : WF p) (h1 : Few i x p) (h2 : Cod i x p) (hi : i ≤ 2) (f : Free p u v) :
    ¬ HasG (addE p.A u v) := by
  refine NoThreat.safe hw ?_ f
  intro m k a b c d hd ho
  by_cases hm : m = x
  · subst hm; have := h2 k a b c d hd ho.1; have := cnt_le_cod p.A m k a b c d; omega
  by_cases hk : k = x
  · subst hk; rw [cnt_swap _ hw.sA]
    have := h2 m a b c d (by unfold D6 at *; grind) (by rw [hw.sB]; exact ho.1)
    have := cnt_le_cod p.A k m a b c d; omega
  have := h1 m k a b c d hd ho hm hk; omega

/-- Player 2 owns `xy` with common neighbours `a b` -/
def J (B : Gr) (x y a b : Nat) : Prop :=
  x ≠ y ∧ a ≠ b ∧ B x y = true ∧ B x a = true ∧ B y a = true ∧ B x b = true ∧ B y b = true

theorem J.mono {B : Gr} {x y a b u v} (h : J B x y a b) : J (addE B u v) x y a b :=
  ⟨h.1, h.2.1, addE_mono h.2.2.1, addE_mono h.2.2.2.1, addE_mono h.2.2.2.2.1, addE_mono h.2.2.2.2.2.1,
    addE_mono h.2.2.2.2.2.2⟩

def T0 (p : Pos) : Prop := WF p ∧ ∃ x y a b, J p.B x y a b ∧ Few 0 x p ∧ Cod 0 x p
def T1 (p : Pos) : Prop := WF p ∧ ∃ x y a b z, J p.B x y a b ∧ z ≠ a ∧ z ≠ b ∧ p.B y z = true ∧ Free p x z ∧
  Few 1 x p ∧ Cod 1 x p
def T2 (p : Pos) : Prop := WF p ∧ ∃ x y a b c, J p.B x y a b ∧ c ≠ a ∧ c ≠ b ∧ p.B x c = true ∧ p.B y c = true ∧
  Few 2 x p ∧ Cod 2 x p

/-- after Player 2 plays `yz` with `z` new, Player 1 either answers `xz` or doesn't -/
theorem fan {p x y a b z u v} (hw : WF p) (hj : J p.B x y a b) (hz : iso1 p z)
    (f : Free (play2 p y z) u v) :
    Free p y z ∧ z ≠ x ∧ z ≠ y ∧ z ≠ a ∧ z ≠ b ∧ Free (play2 p y z) x z ∧
    (play1 (play2 p y z) u v = play1 (play2 p y z) x z ∨ Free (play1 (play2 p y z) u v) x z) := by
  obtain ⟨hxy, hab, e1, e2, e3, e4, e5⟩ := hj
  have zz : ∀ v, p.B v z = false := fun v => by rw [hw.sB]; exact (hz v).2
  have zA : ∀ v, p.A v z = false := fun v => by rw [hw.sA]; exact (hz v).1
  have zx : z ≠ x := by rintro rfl; rw [(hz y).2] at e1; cases e1
  have zy : z ≠ y := by rintro rfl; rw [zz x] at e1; cases e1
  have za : z ≠ a := by rintro rfl; rw [zz x] at e2; cases e2
  have zb : z ≠ b := by rintro rfl; rw [zz x] at e4; cases e4
  have fxz : Free (play2 p y z) x z := by
    refine ⟨zx.symm, zA x, ?_⟩
    have := zz x; simp only [play2, addE, this]; grind
  refine ⟨⟨zy.symm, zA y, zz y⟩, zx, zy, za, zb, fxz, ?_⟩
  by_cases hq : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
  · left
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [play1]; rw [addE_comm]
  · right
    refine ⟨fxz.1, ?_, fxz.2.2⟩
    have := zA x; simp only [play1, play2, addE, this]; grind

def TS (p : Pos) : Prop := T0 p ∨ T1 p ∨ T2 p ∨ (WF p ∧ Win2 p)

theorem used_l {p u v z} (e : p.B u v = true) : Used p z u := Or.inr ⟨v, Or.inr e⟩

theorem T0_step {p z} (hT : T0 p) (hz : iso1 p z) :
    ∃ s t, Used p z s ∧ Used p z t ∧ Good TS p s t := by
  obtain ⟨h, x, y, a, b, hj, h1, h2⟩ := hT
  have uy : Used p z y := used_l hj.2.2.2.2.1
  have fyz : Free p y z := by
    have zz : ∀ v, p.B v z = false := fun v => by rw [h.sB]; exact (hz v).2
    refine ⟨?_, by rw [h.sA]; exact (hz y).1, zz y⟩
    rintro rfl; have := hj.2.2.1; rw [zz x] at this; cases this
  refine ⟨y, z, uy, Or.inl rfl, fyz, Or.inr ?_⟩
  intro u v f
  have w2 := h.p2 fyz
  refine ⟨noG_T (p := play2 p y z) w2 h1.mono h2.mono (by omega) f, ?_⟩
  obtain ⟨-, zx, zy, za, zb, fx, hq | hq⟩ := fan h hj hz f
  · rw [hq]; left
    exact ⟨w2.p1 fx, x, y, a, b, hj.mono, Few.leaf w2 h1.mono zx.symm (fun v => (hz v).1),
      Cod.leaf w2 h2.mono zx.symm (fun v => (hz v).1)⟩
  · right; left
    exact ⟨w2.p1 f, x, y, a, b, z, hj.mono, za, zb, addE_self _ _ _, hq, h1.mono.add _ _, h2.mono.add _ _⟩

theorem T1_step {p z} (hT : T1 p) : ∃ s t, Used p z s ∧ Used p z t ∧ Good TS p s t := by
  obtain ⟨h, x, y, a, b, c, hj, ca, cb, hyc, fx, h1, h2⟩ := hT
  refine ⟨x, c, used_l hj.2.2.1, used_l (v := y) (by rw [h.sB]; exact hyc), fx, Or.inr ?_⟩
  intro u v f
  have w2 := h.p2 fx
  refine ⟨noG_T (p := play2 p x c) w2 h1.mono h2.mono (by omega) f, ?_⟩
  right; right; left
  exact ⟨w2.p1 f, x, y, a, b, c, hj.mono, ca, cb, addE_self _ _ _, addE_mono hyc, h1.mono.add _ _, h2.mono.add _ _⟩

theorem T2_step {p z} (hT : T2 p) (hz : iso1 p z) :
    ∃ s t, Used p z s ∧ Used p z t ∧ Good TS p s t := by
  obtain ⟨h, x, y, a, b, c, hj, ca, cb, hxc, hyc, h1, h2⟩ := hT
  have zz : ∀ v, p.B v z = false := fun v => by rw [h.sB]; exact (hz v).2
  have fyz : Free p y z := by
    refine ⟨?_, by rw [h.sA]; exact (hz y).1, zz y⟩
    rintro rfl; have := hj.2.2.1; rw [zz x] at this; cases this
  refine ⟨y, z, used_l hyc, Or.inl rfl, fyz, Or.inr ?_⟩
  intro u v f
  have w2 := h.p2 fyz
  refine ⟨noG_T (p := play2 p y z) w2 h1.mono h2.mono (by omega) f, ?_⟩
  obtain ⟨-, zx, zy, za, zb, fx, hq | hq⟩ := fan h hj hz f
  · rw [hq]; right; right; left
    exact ⟨w2.p1 fx, x, y, a, b, c, hj.mono, ca, cb, addE_mono hxc, addE_mono hyc,
      Few.leaf w2 h1.mono zx.symm (fun v => (hz v).1), Cod.leaf w2 h2.mono zx.symm (fun v => (hz v).1)⟩
  · right; right; right
    obtain ⟨_, hab, e1, e2, e3, e4, e5⟩ := hj
    exact ⟨w2.p1 f, x, z, hq, fourth (p := play1 (play2 p y z) u v) (w2.p1 f) hab ca.symm cb.symm (addE_mono e1)
      (addE_mono e2) (addE_mono e3) (addE_mono e4) (addE_mono e5) (addE_mono hxc) (addE_mono hyc)
      (addE_self _ _ _) hq⟩
end SR
