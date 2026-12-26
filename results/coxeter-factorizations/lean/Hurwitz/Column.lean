import Hurwitz.RealLab

/-! How the label of a vertical line changes when the line passes roots of the discriminant. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {S : Inv V}

namespace Inv

/-- The point `x + i y`. -/
def P (x y : ℝ) : ℂ := ⟨x, y⟩

lemma P_add (x y : ℝ) : P x y = x + y * I := by apply Complex.ext <;> simp [P]
lemma P_sub (x y : ℝ) : P x (-y) = x - y * I := by apply Complex.ext <;> simp [P]

/-- A closed rectangle. -/
def Rect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ := {z | (x₀ ≤ z.re ∧ z.re ≤ x₁) ∧ y₀ ≤ z.im ∧ z.im ≤ y₁}

lemma convex_Rect (x₀ x₁ y₀ y₁ : ℝ) : Convex ℝ (Rect x₀ x₁ y₀ y₁) :=
  ((convex_halfSpace_re_ge x₀).inter (convex_halfSpace_re_le x₁)).inter
    ((convex_halfSpace_im_ge y₀).inter (convex_halfSpace_im_le y₁))

/-- All points of `C` on the line through `a` are regular. -/
def Clear (S : Inv V) (a : Fin S.n → ℂ) (C : Set ℂ) : Prop := ∀ z ∈ C, S.Reg (S.pt a z)

lemma Clear.mono {a : Fin S.n → ℂ} {C C' : Set ℂ} (h : S.Clear a C) (hs : C' ⊆ C) : S.Clear a C' :=
  fun z hz => h z (hs hz)

lemma Clear.free {a : Fin S.n → ℂ} {C : Set ℂ} (h : S.Clear a C) (hc : Convex ℝ C)
    {s : Set (Fin S.n → ℂ)} (hs : ∀ p ∈ s, ∃ z ∈ C, S.pt a z = p) : S.Free s := by
  refine free_of_convex (C := {a} ×ˢ C) ((convex_singleton a).prod hc) ?_ ?_
  · rintro ⟨a', z⟩ ⟨ha, hz⟩
    rw [mem_singleton_iff] at ha; subst ha; exact h z hz
  · intro p hp
    obtain ⟨z, hz, h⟩ := hs p hp
    exact ⟨(a, z), ⟨rfl, hz⟩, h⟩

/-- Composition of transports inside a clear convex set. -/
lemma Clear.tr_tr {a : Fin S.n → ℂ} {C : Set ℂ} (h : S.Clear a C) (hc : Convex ℝ C) {x : V}
    {z z' z'' : ℂ} (hx : S.f x = S.pt a z) (hz : z ∈ C) (hz' : z' ∈ C) (hz'' : z'' ∈ C) :
    S.tr (S.tr x (S.pt a z')) (S.pt a z'') = S.tr x (S.pt a z'') := by
  refine Inv.tr_tr (h.free hc ?_)
  rw [hx]
  rintro p (rfl | rfl | rfl)
  exacts [⟨z, hz, rfl⟩, ⟨z', hz', rfl⟩, ⟨z'', hz'', rfl⟩]

lemma Clear.pair {a : Fin S.n → ℂ} {C : Set ℂ} (h : S.Clear a C) (hc : Convex ℝ C) {x : V}
    {z z' : ℂ} (hx : S.f x = S.pt a z) (hz : z ∈ C) (hz' : z' ∈ C) :
    S.Free {S.f x, S.pt a z'} := by
  refine h.free hc ?_
  rw [hx]
  rintro p (rfl | rfl)
  exacts [⟨z, hz, rfl⟩, ⟨z', hz', rfl⟩]

lemma Clear.f_tr {a : Fin S.n → ℂ} {C : Set ℂ} (h : S.Clear a C) (hc : Convex ℝ C) {x : V}
    {z z' : ℂ} (hx : S.f x = S.pt a z) (hz : z ∈ C) (hz' : z' ∈ C) :
    S.f (S.tr x (S.pt a z')) = S.pt a z' := Inv.tr_f (h.pair hc hx hz hz')

lemma Clear.tr_smul {a : Fin S.n → ℂ} {C : Set ℂ} (h : S.Clear a C) (hc : Convex ℝ C) {x : V}
    {z z' : ℂ} (hx : S.f x = S.pt a z) (hz : z ∈ C) (hz' : z' ∈ C) {g : V ≃ₗᵢ[ℂ] V}
    (hg : g ∈ S.W) : S.tr (g x) (S.pt a z') = g (S.tr x (S.pt a z')) :=
  Inv.tr_smul (h.pair hc hx hz hz') hg

lemma tr_self {x : V} (h : S.Reg (S.f x)) : S.tr x (S.f x) = x := by
  have hfree : S.Free {S.f x, S.f x} := by
    intro p hp
    simp at hp; rw [hp]; exact h
  obtain ⟨L, h1, h2, h3⟩ := S.exists_lift (x := x) (K := convexHull ℝ {S.f x, S.f x})
    ((Set.toFinite _).isCompact_convexHull ℝ) (convex_convexHull ℝ _) hfree
    (subset_convexHull ℝ _ (by simp))
  have := S.tr_of_lift (convex_convexHull ℝ _) hfree h1 h3 (p := S.f x) (q := S.f x)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  rwa [h2] at this

/-- The heights and radii for which the asymptotic lift is valid near `a₀`. -/
def Valid (S : Inv V) (ρ R : ℝ) : Prop := 0 < R ∧ ∀ (a : Fin S.n → ℂ) (z : ℂ), ‖a‖ ≤ ρ → R < ‖z‖ →
    S.near (a, z) ∈ S.loc.target ∧ S.Reg (S.near (a, z))

lemma Valid.ne {ρ R : ℝ} (h : S.Valid ρ R) {z : ℂ} (hz : R < ‖z‖) : z ≠ 0 :=
  norm_pos_iff.1 (h.1.trans hz)

lemma Valid.reg {ρ R : ℝ} (h : S.Valid ρ R) {a : Fin S.n → ℂ} {z : ℂ} (ha : ‖a‖ ≤ ρ)
    (hz : R < ‖z‖) : S.Reg (S.pt a z) := S.reg_pt (h.ne hz) (h.2 a z ha hz).2

lemma Valid.f {ρ R : ℝ} (h : S.Valid ρ R) {a : Fin S.n → ℂ} {z : ℂ} (ha : ‖a‖ ≤ ρ)
    (hz : R < ‖z‖) : S.f (S.Lam (a, z)) = S.pt a z := S.f_Lam (h.ne hz) (h.2 a z ha hz).1

/-- Transport of the asymptotic lift inside its region. -/
lemma Valid.tr {ρ R : ℝ} (h : S.Valid ρ R) {C : Set ((Fin S.n → ℂ) × ℂ)} (hc : Convex ℝ C)
    (hC : ∀ u ∈ C, ‖u.1‖ ≤ ρ ∧ R < ‖u.2‖ ∧ u.2 ∈ slit) {a a' : Fin S.n → ℂ} {z z' : ℂ}
    (hz : (a, z) ∈ C) (hz' : (a', z') ∈ C) : S.tr (S.Lam (a, z)) (S.pt a' z') = S.Lam (a', z') := by
  refine S.tr_lift hc (φ := fun u : (Fin S.n → ℂ) × ℂ => S.pt u.1 u.2) (e := S.Lam)
    pt_affine pt_cont.continuousOn (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) hz hz'
  · obtain ⟨h1, h2, -⟩ := hC u hu; exact h.reg h1 h2
  · obtain ⟨h1, h2, h3⟩ := hC u hu
    exact (S.Lam_continuousAt h3 (h.2 u.1 u.2 h1 h2).1).continuousWithinAt
  · obtain ⟨h1, h2, -⟩ := hC u hu; exact h.f h1 h2

lemma lt_norm_of_im {R : ℝ} {z : ℂ} (h : R < z.im) : R < ‖z‖ :=
  h.trans_le ((le_abs_self _).trans (abs_im_le_norm z))
lemma lt_norm_of_im' {R : ℝ} {z : ℂ} (h : z.im < -R) : R < ‖z‖ :=
  (by linarith : R < -z.im).trans_le ((neg_le_abs _).trans (abs_im_le_norm z))
lemma lt_norm_of_re' {R : ℝ} {z : ℂ} (h : z.re < -R) : R < ‖z‖ :=
  (by linarith : R < -z.re).trans_le ((neg_le_abs _).trans (abs_re_le_norm z))

/-- Horizontal transport of the asymptotic lift at large height, upper side. -/
lemma Valid.tr_up {ρ R : ℝ} (h : S.Valid ρ R) {a a' : Fin S.n → ℂ} (ha : ‖a‖ ≤ ρ) (ha' : ‖a'‖ ≤ ρ)
    {z z' : ℂ} (hz : R < z.im) (hz' : R < z'.im) :
    S.tr (S.Lam (a, z)) (S.pt a' z') = S.Lam (a', z') := by
  refine h.tr (C := closedBall 0 ρ ×ˢ {z : ℂ | R < z.im})
    ((convex_closedBall _ _).prod (convex_halfSpace_im_gt R)) ?_ ⟨by simpa using ha, hz⟩
    ⟨by simpa using ha', hz'⟩
  rintro u ⟨h1, h2⟩
  have h2' : R < u.2.im := h2
  exact ⟨by simpa using h1, lt_norm_of_im h2', Or.inl (h.1.trans h2').ne'⟩

lemma Valid.tr_down {ρ R : ℝ} (h : S.Valid ρ R) {a a' : Fin S.n → ℂ} (ha : ‖a‖ ≤ ρ)
    (ha' : ‖a'‖ ≤ ρ) {z z' : ℂ} (hz : z.im < -R) (hz' : z'.im < -R) :
    S.tr (S.Lam (a, z)) (S.pt a' z') = S.Lam (a', z') := by
  refine h.tr (C := closedBall 0 ρ ×ˢ {z : ℂ | z.im < -R})
    ((convex_closedBall _ _).prod (convex_halfSpace_im_lt (-R))) ?_ ⟨by simpa using ha, hz⟩
    ⟨by simpa using ha', hz'⟩
  rintro u ⟨h1, h2⟩
  have h2' : u.2.im < -R := h2
  exact ⟨by simpa using h1, lt_norm_of_im' h2', Or.inl (by linarith [h.1] : u.2.im < 0).ne⟩

lemma Valid.tr_left {ρ R : ℝ} (h : S.Valid ρ R) {a a' : Fin S.n → ℂ} (ha : ‖a‖ ≤ ρ)
    (ha' : ‖a'‖ ≤ ρ) {z z' : ℂ} (hz : z.re < -R) (hz' : z'.re < -R) :
    S.tr (S.Lam (a, z)) (S.pt a' z') = S.Lam (a', z') := by
  refine h.tr (C := closedBall 0 ρ ×ˢ {z : ℂ | z.re < -R})
    ((convex_closedBall _ _).prod (convex_halfSpace_re_lt (-R))) ?_ ⟨by simpa using ha, hz⟩
    ⟨by simpa using ha', hz'⟩
  rintro u ⟨h1, h2⟩
  have h2' : u.2.re < -R := h2
  exact ⟨by simpa using h1, lt_norm_of_re' h2', Or.inr (by linarith [h.1])⟩

/-- The lift along the vertical line through `x`, started at height `Y`. -/
noncomputable def E (S : Inv V) (a : Fin S.n → ℂ) (Y x y : ℝ) : V :=
  S.tr (S.Lam (a, P x Y)) (S.pt a (P x y))

lemma lab_iff {a : Fin S.n → ℂ} {Y x : ℝ} {g : V ≃ₗᵢ[ℂ] V} :
    S.Lab a Y x g ↔ S.Lam (a, P x (-Y)) = g (S.E a Y x (-Y)) := by
  rw [Lab, E, ← P_add x Y, ← P_sub x Y]

section fixed

variable {ρ R Y : ℝ} {a : Fin S.n → ℂ}

lemma mem_vert {x y₀ y : ℝ} (h1 : y₀ ≤ y) (h2 : y ≤ Y) : P x y ∈ Rect x x y₀ Y :=
  ⟨⟨le_rfl, le_rfl⟩, h1, h2⟩

lemma E_f (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) {x y : ℝ} (hy : y ≤ Y)
    (h : S.Clear a (Rect x x y Y)) : S.f (S.E a Y x y) = S.pt a (P x y) :=
  h.f_tr (convex_Rect _ _ _ _) (hv.f ha (lt_norm_of_im (z := P x Y) hY)) (mem_vert hy le_rfl)
    (mem_vert le_rfl hy)

lemma E_down (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) {x y y' : ℝ} (hy : y ≤ Y) (hy' : y' ≤ y)
    (h : S.Clear a (Rect x x y' Y)) : S.tr (S.E a Y x y) (S.pt a (P x y')) = S.E a Y x y' :=
  h.tr_tr (convex_Rect _ _ _ _) (hv.f ha (lt_norm_of_im (z := P x Y) hY))
    (mem_vert (hy'.trans hy) le_rfl) (mem_vert hy' hy) (mem_vert le_rfl (hy'.trans hy))

/-- `w` compares the lifts along the lines `x₀` and `x₁` at height `y`. -/
def Cmp (S : Inv V) (a : Fin S.n → ℂ) (Y x₀ x₁ y : ℝ) (w : V ≃ₗᵢ[ℂ] V) : Prop :=
  S.tr (S.E a Y x₀ y) (S.pt a (P x₁ y)) = w (S.E a Y x₁ y)

/-- At the top the lifts agree. -/
lemma cmp_top (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) (x₀ x₁ : ℝ) :
    S.Cmp a Y x₀ x₁ Y 1 := by
  have h : ∀ x, S.E a Y x Y = S.Lam (a, P x Y) := fun x => hv.tr_up ha ha hY hY
  rw [Cmp, h, h]
  exact hv.tr_up ha ha hY hY

/-- Going down through a clear rectangle does not change the comparison. -/
lemma cmp_rect (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) {x₀ x₁ y y' : ℝ} (hx : x₀ ≤ x₁)
    (hy : y ≤ Y) (hy' : y' ≤ y) (h₀ : S.Clear a (Rect x₀ x₀ y' Y)) (h₁ : S.Clear a (Rect x₁ x₁ y' Y))
    (hr : S.Clear a (Rect x₀ x₁ y' y)) {w : V ≃ₗᵢ[ℂ] V} (hw : w ∈ S.W) (h : S.Cmp a Y x₀ x₁ y w) :
    S.Cmp a Y x₀ x₁ y' w := by
  have c00 : P x₀ y ∈ Rect x₀ x₁ y' y := ⟨⟨le_rfl, hx⟩, hy', le_rfl⟩
  have c01 : P x₀ y' ∈ Rect x₀ x₁ y' y := ⟨⟨le_rfl, hx⟩, le_rfl, hy'⟩
  have c10 : P x₁ y ∈ Rect x₀ x₁ y' y := ⟨⟨hx, le_rfl⟩, hy', le_rfl⟩
  have c11 : P x₁ y' ∈ Rect x₀ x₁ y' y := ⟨⟨hx, le_rfl⟩, le_rfl, hy'⟩
  have hc := convex_Rect x₀ x₁ y' y
  have f0 : S.f (S.E a Y x₀ y) = S.pt a (P x₀ y) :=
    E_f hv ha hY hy (h₀.mono fun z hz => ⟨hz.1, hy'.trans hz.2.1, hz.2.2⟩)
  have f1 : S.f (S.E a Y x₁ y) = S.pt a (P x₁ y) :=
    E_f hv ha hY hy (h₁.mono fun z hz => ⟨hz.1, hy'.trans hz.2.1, hz.2.2⟩)
  rw [Cmp] at h ⊢
  rw [← E_down hv ha hY hy hy' h₀, hr.tr_tr hc f0 c00 c01 c11, ← hr.tr_tr hc f0 c00 c10 c11, h,
    hr.tr_smul hc f1 c10 c11 hw, E_down hv ha hY hy hy' h₁]

/-- The comparison at the bottom gives the change of the label. -/
lemma lab_of_cmp (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) {x₀ x₁ : ℝ}
    (h₀ : S.Clear a (Rect x₀ x₀ (-Y) Y)) {g w : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W)
    (hw : S.Cmp a Y x₀ x₁ (-Y) w) (h : S.Lab a Y x₀ g) : S.Lab a Y x₁ (g * w) := by
  have hY0 : 0 < Y := hv.1.trans hY
  have hd : ∀ x, (P x (-Y)).im < -R := fun x => by simp only [P]; linarith
  rw [lab_iff] at h ⊢
  rw [← hv.tr_down ha ha (hd x₀) (hd x₁), h]
  have hC : S.Clear a {z | z.im < -R} := fun z hz => hv.reg ha (lt_norm_of_im' hz)
  rw [hC.tr_smul (convex_halfSpace_im_lt (-R)) (E_f hv ha hY (by linarith) h₀) (hd x₀) (hd x₁) hg,
    hw]
  rfl

/-- A line with no roots on its left has the trivial label. -/
lemma lab_left (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) {x : ℝ}
    (h : S.Clear a {z | z.re ≤ x}) : S.Lab a Y x 1 := by
  have hY0 : 0 < Y := hv.1.trans hY
  have hc := convex_halfSpace_re_le x
  set x' := min x (-Y) with hx'
  have m1 : x' ≤ x := min_le_left _ _
  have m2 : x' ≤ -Y := min_le_right _ _
  have hf := hv.f ha (lt_norm_of_im (z := P x Y) hY)
  have hl : ∀ y, (P x' y).re < -R := fun y => by simp only [P]; linarith
  have hd : ∀ x, (P x (-Y)).im < -R := fun x => by simp only [P]; linarith
  have i1 : P x Y ∈ {z : ℂ | z.re ≤ x} := le_refl x
  have i2 : P x (-Y) ∈ {z : ℂ | z.re ≤ x} := le_refl x
  have i3 : ∀ y, P x' y ∈ {z : ℂ | z.re ≤ x} := fun y => m1
  rw [lab_iff, E, ← h.tr_tr hc hf i1 (i3 Y) i2, hv.tr_up ha ha (z := P x Y) (z' := P x' Y) hY hY,
    ← h.tr_tr hc (hv.f ha (lt_norm_of_re' (hl Y))) (i3 Y) (i3 (-Y)) i2,
    hv.tr_left ha ha (hl Y) (hl (-Y)), hv.tr_down ha ha (hd x') (hd x)]
  rfl

/-- The label does not depend on the height. -/
lemma Lab.up {ρ R Y : ℝ} {a : Fin S.n → ℂ} (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) {x Y' : ℝ}
    (hY' : Y ≤ Y') (h : S.Clear a (Rect x x (-Y') Y')) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W)
    (hl : S.Lab a Y x g) : S.Lab a Y' x g := by
  have hY0 : 0 < Y := hv.1.trans hY
  have hc := convex_Rect x x (-Y') Y'
  have hm : ∀ y, -Y' ≤ y → y ≤ Y' → P x y ∈ Rect x x (-Y') Y' := fun y h1 h2 => mem_vert h1 h2
  have hf := hv.f ha (lt_norm_of_im (z := P x Y') (hY.trans_le hY'))
  have hf1 := hv.f ha (lt_norm_of_im (z := P x Y) hY)
  have hd : ∀ y, Y ≤ y → (P x (-y)).im < -R := fun y hy => by simp only [P]; linarith
  have n1 : (-Y' : ℝ) ≤ Y' := by linarith
  rw [lab_iff] at hl ⊢
  have e1 : S.E a Y' x (-Y') = S.tr (S.E a Y x (-Y)) (S.pt a (P x (-Y'))) := by
    rw [E, E, ← h.tr_tr hc hf (hm _ n1 le_rfl) (hm Y (by linarith) hY') (hm _ le_rfl n1),
      hv.tr_up ha ha (z := P x Y') (z' := P x Y) (hY.trans_le hY') hY,
      h.tr_tr hc hf1 (hm Y (by linarith) hY') (hm (-Y) (by linarith) (by linarith)) (hm _ le_rfl n1)]
  have hfE : S.f (S.E a Y x (-Y)) = S.pt a (P x (-Y)) :=
    h.f_tr hc hf1 (hm Y (by linarith) hY') (hm (-Y) (by linarith) (by linarith))
  rw [e1, ← h.tr_smul hc hfE (hm (-Y) (by linarith) (by linarith)) (hm _ le_rfl n1) hg, ← hl,
    hv.tr_down ha ha (hd Y le_rfl) (hd Y' hY')]

/-- Labels are unique. -/
lemma Lab.unique {ρ R Y : ℝ} {a : Fin S.n → ℂ} (hv : S.Valid ρ R) (ha : ‖a‖ ≤ ρ) (hY : R < Y) {x : ℝ}
    (h : S.Clear a (Rect x x (-Y) Y)) {g g' : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W) (hg' : g' ∈ S.W)
    (h1 : S.Lab a Y x g) (h2 : S.Lab a Y x g') : g = g' := by
  have hY0 : 0 < Y := hv.1.trans hY
  rw [lab_iff] at h1 h2
  refine S.free' hg hg' (x := S.E a Y x (-Y)) ?_ (h1.symm.trans h2)
  rw [E_f hv ha hY (by linarith) h]
  exact h _ (mem_vert le_rfl (by linarith))

end fixed

end Inv

end CaseFree
