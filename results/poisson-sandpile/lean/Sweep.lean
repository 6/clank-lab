import ProjectionFill

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

namespace Stage
variable (g : Stage d)

def enough (a : Nat) (y : Site d) (V : Site d → Prop) : Prop :=
  (a:Int) ≤ weight (served V y) ∧ ∀ i, g.doub y i → ∀ s, V (move y i s)

def source (x : Site d) (F U : Site d → Prop) (z : Site d) :=
  ¬g.blocked z ∧ (F (g.par z) ∨ (g.par z = x ∧ U z))

def eligible (x y : Site d) := g.par y = x ∧ ¬g.blocked y

def Valid (x : Site d) (F Seeds : Site d → Prop) (a : Nat) (U : Site d → Prop) : Prop :=
  ∀ y, g.eligible x y → (Seeds y ∨ g.enough a y (g.source x F U)) → U y

def Strong (x : Site d) (Q : Fin d → Prop) (z : Site d) (y : Site d) :=
  g.par y = x ∧ fixed Q z y ∧ g.clear Q y

def Connected (x : Site d) (Q : Fin d → Prop) (z : Site d) : Prop :=
  ∀ U : Site d → Prop, (∃ y, g.Strong x Q z y ∧ U y) →
    (∀ y, g.Strong x Q z y → ∀ i, ¬Q i → served U y i → U y) →
    ∀ y, g.Strong x Q z y → U y

def Seeded (x : Site d) (Seeds : Site d → Prop) (q : Int) : Prop :=
  ∀ Q : Fin d → Prop, weight Q = q →
    ∀ z, g.par z = x → ∃ y, g.Strong x Q z y ∧ Seeds y

variable (x : Site d) (F U : Site d → Prop)

theorem same_level {z y : Site d} (fix : fixed (served F x) z y) :
    g.level x F y = g.level x F z := by
  have he : g.val x F y = g.val x F z := by
    funext i; by_cases h : served F x i
    · simp [val,h,fix i h]
    · simp [val,h]
  simp only [level,he]

theorem two_loss {y : Site d} (free : ¬g.blocked y) :
    weight (fun i => LostOn g.S.B y i ∨ LostOn g.B.B y i) ≤ 2 := by
  have hs : ¬g.S.has y := fun h => free (.inl h)
  have hb : ¬g.B.has y := fun h => free (.inr h)
  have h := weight_or (LostOn g.S.B y) (LostOn g.B.B y)
  have := weight_once (P := LostOn g.S.B y)
    (fun _ _ => lost_axis_unique g.S.sep (Int.le_refl _) hs)
  have := weight_once (P := LostOn g.B.B y)
    (fun _ _ => lost_axis_unique g.B.sep (Int.le_refl _) hb)
  omega

theorem sweep_full {a : Nat} (room : a+7 ≤ d)
    (s : (g.S.D:Int)+1 < g.L) (b : (g.B.D:Int)+1 < g.L)
    (Seeds : Site d → Prop) (valid : g.Valid x F Seeds a U)
    (dbl : ∀ i, g.both x i → ∀ t, F (move x i t))
    (many : (a:Int) ≤ weight (served F x) + 1)
    (test : weight (served F x) < a → g.Seeded x Seeds (weight (served F x)))
    (conn : weight (served F x) + 6 ≤ d → ∀ z, g.par z = x →
      g.Connected x (served F x) z) :
    ∀ z, g.eligible x z → U z := by
  let Q := served F x
  let V := g.source x F U
  suffices ∀ n z, g.level x F z = n → g.eligible x z → U z from fun z => this _ z rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z eq ez
    have inSlice (y : Site d) (fy : fixed Q z y) (w : Site d) (pr : g.first x F y w)
        (hw : ¬g.blocked w) : V w := by
      refine ⟨hw,?_⟩
      rcases pr with h|⟨he,hl⟩
      · exact .inl h
      · rw [g.same_level x F fy,eq] at hl
        exact .inr ⟨he,ih _ hl w rfl ⟨he,hw⟩⟩
    have expand (y : Site d) (hy : g.par y = x) (fy : fixed Q z y)
        (ey : ¬g.blocked y) (en : (a:Int) ≤ weight (served V y)) : U y := by
      apply valid y ⟨hy,ey⟩
      right
      refine ⟨en,?_⟩
      intro i hi t
      obtain ⟨pr,good⟩ := g.doubled x F dbl hy i hi t ey
      exact inSlice y fy _ pr good
    have good (y : Site d) (hy : g.par y = x) (fy : fixed Q z y)
        (clear : g.clear Q y) (i : Fin d) (hi : Q i) : served V y i := by
      obtain ⟨t,pr⟩ := g.ordinary x F dbl hy i hi
      apply serves (s := t)
      apply inSlice y fy _ pr
      rintro (⟨k,hk⟩|⟨k,hk⟩)
      · exact clear.2 ⟨k,_,.inr ⟨i,hi,step y i t⟩,hk⟩
      · exact clear.1 ⟨k,_,.inr ⟨i,hi,step y i t⟩,hk⟩
    have part (y : Site d) (hy : g.par y = x) (fy : fixed Q z y) (i : Fin d)
        (hi : Q i) : served V y i ∨ (LostOn g.S.B y i ∨ LostOn g.B.B y i) := by
      obtain ⟨t,pr⟩ := g.ordinary x F dbl hy i hi
      by_cases h : g.blocked (move y i t)
      · right
        exact h.imp (fun a => ⟨_,step y i t,a⟩) (fun a => ⟨_,step y i t,a⟩)
      · exact .inl (serves (inSlice y fy _ pr h))
    have self : fixed Q z z := fun _ _ => rfl
    by_cases ample : (a:Int)+2 ≤ weight Q
    · apply expand z ez.1 self ez.2
      have h := weight_mono (part z ez.1 self)
      have := weight_or (served V z) (fun i => LostOn g.S.B z i ∨ LostOn g.B.B z i)
      have := g.two_loss ez.2
      omega
    let R := fun y => U y ∧ V y
    have put (y : Site d) (hy : g.par y = x) (ey : ¬g.blocked y) (u : U y) : R y :=
      ⟨u,ey,Or.inr ⟨hy,u⟩⟩
    have use (y : Site d) (i : Fin d) (h : served R y i) : served V y i :=
      h.imp And.right And.right
    have base : ∀ y, g.par y = x → fixed Q z y → g.clear Q y → R y := by
      by_cases ok : (a:Int) ≤ weight Q
      · exact fun y hy fy cy => put y hy (g.clear_free Q cy) <| expand y hy fy (g.clear_free Q cy)
          (Int.le_trans ok (weight_mono (good y hy fy cy)))
      have lt : weight Q < (a:Int) := by omega
      obtain ⟨w,hw,sw⟩ := test lt Q rfl z ez.1
      have uw := valid w ⟨hw.1,g.clear_free Q hw.2.2⟩ (.inl sw)
      have help : g.Connected x Q z := conn (by unfold Q at *; omega) z ez.1
      intro y hy fy cy
      apply help R ⟨w,hw,put w hw.1 (g.clear_free Q hw.2.2) uw⟩ _ y ⟨hy,fy,cy⟩
      rintro v ⟨hv,fv,cv⟩ i hi u
      apply put v hv (g.clear_free Q cv)
      apply expand v hv fv (g.clear_free Q cv)
      have h := weight_more (good v hv fv cv) hi (use v i u)
      change (a:Int) ≤ weight Q + 1 at many
      omega
    suffices R z from this.1
    apply g.fill x Q s b R z base _ z ez.1 self ez.2
    intro y hy fy ey bad transverse cost
    apply put y hy ey
    apply expand y hy fy ey
    let lost := fun i => LostOn g.S.B y i ∨ LostOn g.B.B y i
    have h : weight (fun _ : Fin d => True) ≤
        weight (fun i => (served V y i ∨ lost i) ∨ bad i) := by
      apply weight_mono
      intro i _
      by_cases chosen : Q i
      · exact .inl (part y hy fy i chosen)
      by_cases out : bad i
      · exact .inr out
      left; left
      exact use y i (transverse i chosen out)
    rw [weight_all] at h
    have := weight_or (fun i => served V y i ∨ lost i) bad
    have := weight_or (served V y) lost
    have h2 : weight lost ≤ 2 := g.two_loss ey
    omega

#print axioms sweep_full
end Stage
end
end Sandpile.Lattice
