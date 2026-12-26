import Scottish110.Comb

/-! The profile functions of one sector, the lens-shaped exchange inside a sector, and the full
entry-exit map of the plug on the strip `[0,6] × [-1/2,1/2]`. -/

set_option linter.unusedSimpArgs false

open scoped ContDiff
open Real Set

namespace Scottish110

/-- Smooth step from `0` (up to `a`) to `1` (from `b`). -/
noncomputable def tt (a b y : ℝ) : ℝ := smoothTransition ((y - a) / (b - a))

lemma tt_smooth (a b : ℝ) : ContDiff ℝ ∞ (tt a b) := by
  unfold tt; have := st_smooth; fun_prop
lemma tt_nonneg (a b y : ℝ) : 0 ≤ tt a b y := smoothTransition.nonneg _
lemma tt_le (a b y : ℝ) : tt a b y ≤ 1 := smoothTransition.le_one _
lemma tt0 {a b y : ℝ} (h : a < b) (hy : y ≤ a) : tt a b y = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
lemma tt1 {a b y : ℝ} (h : a < b) (hy : b ≤ y) : tt a b y = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma st_symm (x : ℝ) : smoothTransition (1 - x) = 1 - smoothTransition x := by
  have h := smoothTransition.pos_denom x
  rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
    add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, add_comm, div_self h.ne']

lemma tt_symm {a b a' b' : ℝ} (h : a < b) (ha : a' = 1 - b) (hb : b' = 1 - a) (y : ℝ) :
    tt a' b' (1 - y) = 1 - tt a b y := by
  rw [tt, tt, ← st_symm, ha, hb]
  congr 1
  have h2 : b - a ≠ 0 := (sub_pos.2 h).ne'
  rw [show (1 - a) - (1 - b) = b - a by ring, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq h2]
  ring

/-- Position of the cut between the two labels. -/
noncomputable def kap (y : ℝ) : ℝ := 1 / 2 - 1 / 4 * (tt (40 / 100) (42 / 100) y +
  tt (44 / 100) (46 / 100) y + tt (54 / 100) (56 / 100) y + tt (58 / 100) (60 / 100) y)
/-- Half-width of the third label at the plateau. -/
noncomputable def gap (y : ℝ) : ℝ :=
  3 / 100 * (tt (47 / 100) (48 / 100) y * (1 - tt (52 / 100) (53 / 100) y))
/-- Edge of the exchanged lens. -/
noncomputable def gam (y : ℝ) : ℝ := 1 / 2 - 1 / 4 * (tt (40 / 100) (42 / 100) y +
  tt (44 / 100) (46 / 100) y) + 1 / 4 * (tt (54 / 100) (56 / 100) y + tt (58 / 100) (60 / 100) y)
  + gap y

lemma gap_nonneg (y : ℝ) : 0 ≤ gap y := by
  have a := tt_nonneg (47 / 100) (48 / 100) y
  have b := tt_le (52 / 100) (53 / 100) y
  have := mul_nonneg a (sub_nonneg.2 b)
  unfold gap; linarith

lemma gap_le (y : ℝ) : gap y ≤ 3 / 100 := by
  have a := tt_nonneg (47 / 100) (48 / 100) y
  have a' := tt_le (47 / 100) (48 / 100) y
  have b := tt_le (52 / 100) (53 / 100) y
  have b' := tt_nonneg (52 / 100) (53 / 100) y
  have := mul_le_mul a' (by linarith : 1 - tt (52 / 100) (53 / 100) y ≤ 1) (sub_nonneg.2 b) zero_le_one
  unfold gap; linarith

lemma gap_lo {y : ℝ} (h : y ≤ 47 / 100) : gap y = 0 := by
  rw [gap, tt0 (by norm_num) h]; ring
lemma gap_hi {y : ℝ} (h : 53 / 100 ≤ y) : gap y = 0 := by
  rw [gap, tt1 (a := 52 / 100) (by norm_num) h]; ring
lemma gap_mid {y : ℝ} (h1 : 48 / 100 ≤ y) (h2 : y ≤ 52 / 100) : gap y = 3 / 100 := by
  rw [gap, tt1 (a := 47 / 100) (by norm_num) h1, tt0 (a := 52 / 100) (by norm_num) h2]; ring

lemma kap_smooth : ContDiff ℝ ∞ kap := by
  unfold kap
  have := tt_smooth (40 / 100) (42 / 100); have := tt_smooth (44 / 100) (46 / 100)
  have := tt_smooth (54 / 100) (56 / 100); have := tt_smooth (58 / 100) (60 / 100)
  fun_prop
lemma gap_smooth : ContDiff ℝ ∞ gap := by
  unfold gap
  have := tt_smooth (47 / 100) (48 / 100); have := tt_smooth (52 / 100) (53 / 100)
  fun_prop
lemma gam_smooth : ContDiff ℝ ∞ gam := by
  unfold gam
  have := tt_smooth (40 / 100) (42 / 100); have := tt_smooth (44 / 100) (46 / 100)
  have := tt_smooth (54 / 100) (56 / 100); have := tt_smooth (58 / 100) (60 / 100)
  have := gap_smooth
  fun_prop

lemma kap_left {y : ℝ} (h : y ≤ 1 / 2) : 0 ≤ kap y ∧ kap y ≤ 1 / 2 ∧ gam y = kap y + gap y := by
  have a := tt_le (40 / 100) (42 / 100) y; have a' := tt_nonneg (40 / 100) (42 / 100) y
  have b := tt_le (44 / 100) (46 / 100) y; have b' := tt_nonneg (44 / 100) (46 / 100) y
  rw [gam, kap, tt0 (a := 54 / 100) (by norm_num) (by linarith),
    tt0 (a := 58 / 100) (by norm_num) (by linarith)]
  refine ⟨by linarith, by linarith, by ring⟩

lemma kap_right {y : ℝ} (h : 1 / 2 ≤ y) :
    kap y ≤ 0 ∧ -(1 / 2) ≤ kap y ∧ gam y = -kap y + gap y := by
  have a := tt_le (54 / 100) (56 / 100) y; have a' := tt_nonneg (54 / 100) (56 / 100) y
  have b := tt_le (58 / 100) (60 / 100) y; have b' := tt_nonneg (58 / 100) (60 / 100) y
  rw [gam, kap, tt1 (a := 40 / 100) (by norm_num) (by linarith),
    tt1 (a := 44 / 100) (by norm_num) (by linarith)]
  refine ⟨by linarith, by linarith, by ring⟩

lemma kap_lo {y : ℝ} (h : y ≤ 40 / 100) : kap y = 1 / 2 := by
  rw [kap, tt0 (by norm_num) h, tt0 (by norm_num) (by linarith), tt0 (by norm_num) (by linarith),
    tt0 (by norm_num) (by linarith)]; ring
lemma kap_hi {y : ℝ} (h : 60 / 100 ≤ y) : kap y = -(1 / 2) := by
  rw [kap, tt1 (a := 40 / 100) (by norm_num) (by linarith),
    tt1 (a := 44 / 100) (by norm_num) (by linarith),
    tt1 (a := 54 / 100) (by norm_num) (by linarith), tt1 (a := 58 / 100) (by norm_num) h]; ring
lemma kap_plateau {y : ℝ} (h1 : 46 / 100 ≤ y) (h2 : y ≤ 54 / 100) : kap y = 0 := by
  rw [kap, tt1 (a := 40 / 100) (by norm_num) (by linarith), tt1 (a := 44 / 100) (by norm_num) h1,
    tt0 (by norm_num) h2, tt0 (by norm_num) (by linarith)]; ring

lemma kap_or_gap (y : ℝ) : kap y = 0 ∨ gap y = 0 := by
  rcases le_total y (47 / 100) with h | h
  · exact Or.inr (gap_lo h)
  · rcases le_total y (53 / 100) with h' | h'
    · exact Or.inl (kap_plateau (by linarith) (by linarith))
    · exact Or.inr (gap_hi h')

lemma gam_lo {y : ℝ} (h : y ≤ 40 / 100) : gam y = 1 / 2 := by
  rw [(kap_left (by linarith)).2.2, kap_lo h, gap_lo (by linarith)]; ring
lemma gam_hi {y : ℝ} (h : 60 / 100 ≤ y) : gam y = 1 / 2 := by
  rw [(kap_right (by linarith)).2.2, kap_hi h, gap_hi (by linarith)]; ring

/-- `gam` dominates both signs of the cut. -/
lemma gam_ge (y : ℝ) : kap y + gap y ≤ gam y ∧ -kap y + gap y ≤ gam y := by
  rcases le_total y (1 / 2) with h | h
  · obtain ⟨a, -, b⟩ := kap_left h; constructor <;> linarith
  · obtain ⟨a, -, b⟩ := kap_right h; constructor <;> linarith

lemma gam_range (y : ℝ) : 0 ≤ gam y ∧ gam y ≤ 1 / 2 := by
  have g0 := gap_nonneg y
  have g1 := gap_le y
  rcases le_total y (1 / 2) with h | h
  · obtain ⟨a, a', b⟩ := kap_left h
    refine ⟨by linarith, ?_⟩
    rcases kap_or_gap y with e | e <;> rw [b, e] <;> linarith
  · obtain ⟨a, a', b⟩ := kap_right h
    refine ⟨by linarith, ?_⟩
    rcases kap_or_gap y with e | e <;> rw [b, e] <;> linarith

lemma gam_symm (y : ℝ) : gam (1 - y) = gam y := by
  have e : gap (1 - y) = gap y := by
    rw [gap, gap, tt_symm (a := 52 / 100) (b := 53 / 100) (by norm_num) (by norm_num) (by norm_num),
      tt_symm (a := 47 / 100) (b := 48 / 100) (by norm_num) (by norm_num) (by norm_num)]
    ring
  rw [gam, gam, e, tt_symm (a := 58 / 100) (b := 60 / 100) (by norm_num) (by norm_num) (by norm_num),
    tt_symm (a := 54 / 100) (b := 56 / 100) (by norm_num) (by norm_num) (by norm_num),
    tt_symm (a := 44 / 100) (b := 46 / 100) (by norm_num) (by norm_num) (by norm_num),
    tt_symm (a := 40 / 100) (b := 42 / 100) (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- Entry `(y, s)` and exit `(y', s')` of one sector carry the same label, one of three. -/
def Lam (y s y' s' : ℝ) : Prop :=
  (-(kap y - gap y) < s ∧ s' < kap y' - gap y') ∨ (s < -(kap y + gap y) ∧ kap y' + gap y' < s') ∨
  (-(kap y + gap y) < s ∧ s < -(kap y - gap y) ∧ kap y' - gap y' < s' ∧ s' < kap y' + gap y')

/-- Half-width of the second band. -/
noncomputable def hh (y : ℝ) : ℝ :=
  1 / 400 + (1 / 2 - gam y) / 2 + (1 / 2 - gam (13 / 10 - y)) / 2
/-- Its middle line. -/
noncomputable def mi (y : ℝ) : ℝ := -(1 / 2) - 1 / 200 * (1 - tt (63 / 100) (67 / 100) y) + hh y

lemma hh_smooth : ContDiff ℝ ∞ hh := by unfold hh; have := gam_smooth; fun_prop
lemma mi_smooth : ContDiff ℝ ∞ mi := by
  unfold mi; have := hh_smooth; have := tt_smooth (63 / 100) (67 / 100); fun_prop

lemma band_lo {y : ℝ} (h : y ≤ 63 / 100) : mi y - hh y = -(1 / 2) - 1 / 200 ∧
    mi y + hh y = -gam y := by
  rw [mi, tt0 (by norm_num) h, hh, gam_hi (y := 13 / 10 - y) (by linarith)]
  constructor <;> ring

lemma band_hi {y : ℝ} (h : 67 / 100 ≤ y) : mi y - hh y = -(1 / 2) ∧
    mi y + hh y = 1 / 200 - gam (13 / 10 - y) := by
  rw [mi, tt1 (a := 63 / 100) (by norm_num) h, hh, gam_hi (y := y) (by linarith)]
  constructor <;> ring

lemma hh_symm (y : ℝ) : hh (13 / 10 - y) = hh y := by
  rw [hh, hh, sub_sub_cancel]; ring

/-- Effect of the lens exchange of sector `k`. -/
def LR (k : ℝ) (w w' : Pl) : Prop :=
  (k ≤ w.1 → w.1 ≤ k + 1 → |w.2| ≤ 1 / 2 → k ≤ w'.1 ∧ w'.1 ≤ k + 1 ∧ |w'.2| ≤ 1 / 2 ∧
    (|w'.2| < 1 / 2 → |w.2| < 1 / 2 ∧ Lam (w.1 - k) w.2 (w'.1 - k) w'.2)) ∧
  (¬(k < w.1 ∧ w.1 < k + 1 ∧ |w.2| < 1 / 2) → w' = w)

theorem real_lens {k : ℝ} (hk0 : 0 ≤ k) (hk5 : k ≤ 5) : Real Dom (LR k) := by
  obtain ⟨S₁, B₁, a1, a2, a3, a4, a5⟩ := band (c := k + 1 / 2) (l := 1 / 10) (d := 1 / 50)
    (g₀ := 1 / 2) (g := fun _ => 1 / 2) (m := fun _ => 0) (by norm_num) (by norm_num) (by norm_num)
    contDiff_const contDiff_const (fun _ => le_rfl) (fun _ => rfl)
  have hhk : ContDiff ℝ ∞ fun x => hh (x - k) := hh_smooth.comp (by fun_prop)
  have mik : ContDiff ℝ ∞ fun x => mi (x - k) := mi_smooth.comp (by fun_prop)
  obtain ⟨S₂, B₂, b1, b2, b3, b4, b5⟩ := band (c := k + 65 / 100) (l := 25 / 100) (d := 1 / 50)
    (g₀ := 1 / 400) (g := fun x => hh (x - k)) (m := fun x => mi (x - k)) (by norm_num)
    (by norm_num) (by norm_num) hhk mik
    (fun x => by
      have := (gam_range (x - k)).2; have := (gam_range (13 / 10 - (x - k))).2
      unfold hh; linarith)
    (fun x => by
      rw [show 2 * (k + 65 / 100) - x - k = 13 / 10 - (x - k) by ring, hh_symm])
  simp only [sub_zero, zero_sub] at a1 a2 a3 a4 a5
  -- the two regions lie in the allowed room
  have in1 : B₁ ⊆ Dom := fun w hw => by
    obtain ⟨p1, p2⟩ := a2 w hw
    rw [abs_lt] at p1
    exact ⟨by linarith [p1.1], by linarith [p1.2], by linarith⟩
  have in2 : B₂ ⊆ Dom := fun w hw => by
    obtain ⟨p1, p2⟩ := b2 w hw
    rw [abs_lt] at p1
    rw [abs_le] at p2
    have t0 := tt_nonneg (63 / 100) (67 / 100) (w.1 - k)
    have t1 := tt_le (63 / 100) (67 / 100) (w.1 - k)
    have g1 := (gam_range (w.1 - k)).1
    have g2 := (gam_range (13 / 10 - (w.1 - k))).1
    simp only [mi, hh] at p2
    refine ⟨by linarith [p1.1], by linarith [p1.2], ?_⟩
    rw [abs_lt]; constructor <;> linarith [p2.1, p2.2]
  have r1 := a5 Dom Dom_open Dom_bdd in1
  have r2 := b5 Dom Dom_open Dom_bdd in2
  -- the lens `P`
  have P : ∀ w ∈ S₁ ∩ S₂, 40 / 100 < w.1 - k ∧ w.1 - k < 60 / 100 ∧ -(1 / 2) < w.2 ∧
      w.2 < -gam (w.1 - k) := fun w hw => by
    obtain ⟨p1, p2⟩ := a3 w hw.1
    have p3 := (a2 w p1).1
    have p4 := (b3 w hw.2).2
    rw [abs_lt] at p2 p3 p4
    obtain ⟨q1, q2⟩ := band_lo (y := w.1 - k) (by linarith [p3.2])
    have q3 : w.2 < -gam (w.1 - k) := by linarith [p4.2]
    refine ⟨?_, ?_, p2.1, q3⟩
    · by_contra hc
      rw [gam_lo (by linarith)] at q3; linarith [p2.1]
    · by_contra hc
      rw [gam_hi (by linarith)] at q3; linarith [p2.1]
  have hy1 : ∀ x : ℝ, 2 * (k + 1 / 2) - x - k = 1 - (x - k) := fun x => by ring
  have hy2 : ∀ x : ℝ, 2 * (k + 65 / 100) - x - k = 13 / 10 - (x - k) := fun x => by ring
  have c := comm r1 r2 (fun w => by ext <;> simp)
    (fun w => by
      ext <;> simp only <;> ring_nf)
    a4 b4 (fun w h => (a3 w h).1) (fun w h => (b3 w h).1)
    (fun w hw h => by
      obtain ⟨p1, p2, p3, p4⟩ := P w hw
      have q := (b3 _ h).2
      simp only [hy1] at q
      rw [abs_lt] at q
      have := (band_lo (y := 1 - (w.1 - k)) (by linarith)).2
      have g0 := (gam_range (w.1 - k)).1
      have g1 := (gam_range (1 - (w.1 - k))).1
      linarith [q.2])
    (fun w hw h => by
      obtain ⟨p1, p2, p3, p4⟩ := P w hw
      have q := (a2 _ (a3 _ h).1).1
      rw [abs_lt] at q
      simp only at q
      linarith [q.1, q.2])
  refine c.mono subset_rfl Dom_bdd ?_
  rintro w w' (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨rfl, p⟩)
  · -- from the upper to the lower lens
    obtain ⟨p1, p2, p3, p4⟩ := P _ p
    simp only [hy1] at p1 p2 p3 p4
    rw [gam_symm] at p4
    have g := gam_range (w.1 - k)
    have g1 := gam_ge (w.1 - k)
    have g2 := gam_ge (1 - (w.1 - k))
    rw [gam_symm] at g2
    refine ⟨fun h1 h2 h3 => ⟨by simp only; linarith, by simp only; linarith,
      by simp only [abs_neg]; exact h3, fun _ => ⟨by rw [abs_lt]; constructor <;> linarith,
        Or.inl ⟨by linarith [g1.2], ?_⟩⟩⟩, fun h => absurd ⟨by linarith, by linarith,
        by rw [abs_lt]; constructor <;> linarith⟩ h⟩
    simp only [hy1]; linarith [g2.2]
  · -- from the lower lens to its copy in the next flat piece
    obtain ⟨p1, p2, p3, p4⟩ := P _ p
    have g := gam_range (w.1 - k)
    have g1 := gam_ge (w.1 - k)
    obtain ⟨q1, q2⟩ := band_lo (y := w.1 - k) (by linarith)
    obtain ⟨q3, q4⟩ := band_hi (y := 13 / 10 - (w.1 - k)) (by linarith)
    rw [sub_sub_cancel] at q4
    have q5 := hh_symm (w.1 - k)
    have e1 : kap (13 / 10 - (w.1 - k)) = -(1 / 2) := kap_hi (by linarith)
    have e2 : gap (13 / 10 - (w.1 - k)) = 0 := gap_hi (by linarith)
    refine ⟨fun h1 h2 h3 => ⟨by simp only; linarith, by simp only; linarith, ?_, fun _ =>
      ⟨by rw [abs_lt]; constructor <;> linarith, Or.inr (Or.inl ⟨by linarith [g1.1], ?_⟩)⟩⟩,
      fun h => absurd ⟨by linarith, by linarith, by rw [abs_lt]; constructor <;> linarith⟩ h⟩
    · simp only [hy2]; rw [abs_le]; constructor <;> linarith
    · simp only [hy2]; rw [e1, e2]; linarith
  · -- from the copy to the upper lens
    obtain ⟨p1, p2, p3, p4⟩ := P _ p
    simp only [hy2] at p1 p2 p3 p4
    set y := w.1 - k with hy
    have g := gam_range (13 / 10 - y)
    have g2 := gam_ge (1 - (13 / 10 - y))
    rw [gam_symm] at g2
    obtain ⟨q1, q2⟩ := band_lo (y := 13 / 10 - y) (by linarith)
    obtain ⟨q3, q4⟩ := band_hi (y := y) (by linarith)
    have q5 := hh_symm y
    have e1 : kap y = -(1 / 2) := kap_hi (by linarith)
    have e2 : gap y = 0 := gap_hi (by linarith)
    have e3 : 2 * (k + 1 / 2) - (2 * (k + 65 / 100) - w.1) - k = 1 - (13 / 10 - y) := by
      rw [hy]; ring
    have w2a : -(1 / 2) < w.2 := by linarith
    have w2b : w.2 < 1 / 2 := by linarith
    refine ⟨fun h1 h2 h3 => ⟨by simp only; linarith, by simp only; linarith, ?_, fun _ =>
      ⟨by rw [abs_lt]; constructor <;> linarith,
        Or.inr (Or.inl ⟨by rw [← hy, e1, e2]; linarith, ?_⟩)⟩⟩,
      fun h => absurd ⟨by linarith, by linarith, by rw [abs_lt]; constructor <;> linarith⟩ h⟩
    · simp only [hy2]; rw [abs_le]; constructor <;> linarith
    · simp only [hy2]; rw [e3]; linarith [g2.1]
  · -- unchanged points
    refine ⟨fun h1 h2 h3 => ⟨h1, h2, h3, fun h4 => ⟨h4, ?_⟩⟩, fun _ => rfl⟩
    set y := w'.1 - k with hy
    have h5 := abs_lt.1 h4
    rcases le_or_gt y (40 / 100) with hl | hl
    · left; rw [kap_lo hl, gap_lo (by linarith)]; constructor <;> linarith
    rcases le_or_gt (60 / 100) y with hr | hr
    · right; left; rw [kap_hi hr, gap_hi (by linarith)]; constructor <;> linarith
    have c1 : ∀ s : ℝ, |s| ≤ 1 / 2 → ((w'.1, s) : Pl) ∈ B₁ := fun s hs =>
      (a1 (w'.1, s) (by simp only; rw [abs_le]; constructor <;> linarith)).2.2 hs
    have m1 : w' ∈ B₁ := c1 w'.2 h3
    obtain ⟨p1, p2⟩ : ((2 * (k + 1 / 2) - w'.1, -w'.2) : Pl) ∉ B₂ ∧ w' ∉ B₂ := by
      rcases p with ⟨-, p1, p2⟩ | ⟨p1, -⟩ | ⟨p1, -⟩
      · exact ⟨p1, p2⟩
      · exact absurd m1 p1
      · exact absurd m1 p1
    have b6 := (b1 (2 * (k + 1 / 2) - w'.1, -w'.2)
      (by simp only; rw [abs_le]; constructor <;> linarith)).2
    simp only [hy1] at b6
    rw [b6, not_le, ← hy] at p1
    rw [(b1 w' (by rw [abs_le]; constructor <;> linarith)).2, not_le, ← hy] at p2
    obtain ⟨q1, q2⟩ := band_lo (y := y) (by linarith)
    obtain ⟨q3, q4⟩ := band_lo (y := 1 - y) (by linarith)
    rw [gam_symm] at q4
    have s1 : -gam y < w'.2 := by
      by_contra hc
      exact absurd p2 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
    have s2 : w'.2 < gam y := by
      by_contra hc
      exact absurd p1 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
    rcases le_total y (1 / 2) with hh | hh
    · obtain ⟨k1, -, k2⟩ := kap_left hh
      rcases kap_or_gap y with e | e
      · rw [k2, e] at s1 s2
        exact Or.inr (Or.inr (by rw [e]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))
      · rw [k2, e] at s1 s2
        exact Or.inl (by rw [e]; constructor <;> linarith)
    · obtain ⟨k1, -, k2⟩ := kap_right hh
      rcases kap_or_gap y with e | e
      · rw [k2, e] at s1 s2
        exact Or.inr (Or.inr (by rw [e]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))
      · rw [k2, e] at s1 s2
        exact Or.inr (Or.inl (by rw [e]; constructor <;> linarith))

/-- After the lens exchanges of the sectors `0, …, n-1`. -/
def Stage (n : ℕ) (w w' : Pl) : Prop :=
  (¬(0 ≤ w.1 ∧ w.1 ≤ 6 ∧ |w.2| ≤ 1 / 2) → w' = w) ∧
  (0 ≤ w.1 → w.1 ≤ 6 → |w.2| ≤ 1 / 2 → |w'.2| ≤ 1 / 2 ∧
    ((∃ j < n, (j : ℝ) ≤ w.1 ∧ w.1 ≤ j + 1 ∧ (j : ℝ) ≤ w'.1 ∧ w'.1 ≤ j + 1 ∧
      (|w'.2| < 1 / 2 → |w.2| < 1 / 2 ∧ Lam (w.1 - j) w.2 (w'.1 - j) w'.2)) ∨
    ((n : ℝ) ≤ w.1 ∧ w' = w)))

lemma real_stage (n : ℕ) (hn : n ≤ 5) : Real Dom (Stage (n + 1)) := by
  have step : ∀ n : ℕ, n ≤ 5 → ∀ w v w', Stage n w v → LR n v w' → Stage (n + 1) w w' := by
    intro n hn w v w' ⟨h1, h2⟩ ⟨h3, h4⟩
    have hn' : (n : ℝ) ≤ 5 := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨fun h => ?_, fun w0 w6 ws => ?_⟩
    · have e := h1 h; subst e
      exact h4 fun h5 => h ⟨by linarith [h5.1], by linarith [h5.2.1], h5.2.2.le⟩
    · obtain ⟨vs, h5⟩ := h2 w0 w6 ws
      rcases h5 with ⟨j, hj, j1, j2, j3, j4, j5⟩ | ⟨h5, rfl⟩
      · have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
        have e := h4 (by rintro ⟨q, -⟩; linarith)
        subst e
        exact ⟨vs, Or.inl ⟨j, by omega, j1, j2, j3, j4, j5⟩⟩
      · rcases le_or_gt v.1 (n + 1) with h6 | h6
        · obtain ⟨q1, q2, q3, q4⟩ := h3 h5 h6 vs
          exact ⟨q3, Or.inl ⟨n, by omega, h5, h6, q1, q2, q4⟩⟩
        · have e := h4 (by rintro ⟨-, q, -⟩; linarith)
          subst e
          exact ⟨vs, Or.inr ⟨by push_cast; linarith, rfl⟩⟩
  induction n with
  | zero =>
    refine (real_lens (k := ((0 : ℕ) : ℝ)) (by simp) (by simp)).mono subset_rfl Dom_bdd
      fun w w' h => step 0 (by norm_num) w w w' ⟨fun _ => rfl, fun h1 _ h3 =>
        ⟨h3, Or.inr ⟨by simpa using h1, rfl⟩⟩⟩ h
  | succ n ih =>
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hn
    refine ((ih (by omega)).comp (real_lens (k := ((n + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) hn')).mono
      subset_rfl Dom_bdd ?_
    rintro w w' ⟨v, h1, h2⟩
    exact step (n + 1) hn w v w' h1 h2

/-- The entry-exit map of the plug: points of the strip change half and keep their label. -/
def TR (w w' : Pl) : Prop :=
  (¬(0 ≤ w.1 ∧ w.1 ≤ 6 ∧ |w.2| ≤ 1 / 2) ∧ w' = w) ∨
  (|w.2| < 1 / 2 ∧ |w'.2| < 1 / 2 ∧ 0 < w'.1 ∧ w'.1 < 6 ∧
    ∃ j : ℕ, j ≤ 5 ∧ (j : ℝ) ≤ w.1 ∧ w.1 ≤ j + 1 ∧ ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧
      (w'.1 = j + y + 3 ∨ w'.1 = j + y - 3) ∧ Lam (w.1 - j) w.2 y w'.2)

theorem real_total : Real Dom TR := by
  refine ((real_stage 5 le_rfl).comp real_shift).mono subset_rfl Dom_bdd ?_
  rintro w w' ⟨v, ⟨h1, h2⟩, h3⟩
  by_cases hw : 0 ≤ w.1 ∧ w.1 ≤ 6 ∧ |w.2| ≤ 1 / 2
  · right
    obtain ⟨vs, h4⟩ := h2 hw.1 hw.2.1 hw.2.2
    have v0 : 0 ≤ v.1 ∧ v.1 ≤ 6 := by
      rcases h4 with ⟨j, hj, -, -, j3, j4, -⟩ | ⟨-, rfl⟩
      · have : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        constructor <;> linarith
      · exact ⟨hw.1, hw.2.1⟩
    rcases h3 with ⟨s, h5⟩ | ⟨-, h5⟩
    swap
    · exact absurd ⟨v0.1, v0.2, vs⟩ h5
    have w2 : w'.2 = v.2 := by rcases h5 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
    have w1 : (w'.1 = v.1 + 3 ∧ 0 < v.1 ∧ v.1 < 3) ∨ (w'.1 = v.1 - 3 ∧ 3 < v.1 ∧ v.1 < 6) := by
      rcases h5 with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · exact Or.inl ⟨rfl, a, b⟩
      · exact Or.inr ⟨rfl, a, b⟩
    rcases h4 with ⟨j, hj, j1, j2, j3, j4, j5⟩ | ⟨j1, rfl⟩
    · obtain ⟨j6, j7⟩ := j5 s
      refine ⟨j6, by rw [w2]; exact s, ?_, ?_, j, by omega, j1, j2, v.1 - j, by linarith,
        by linarith, ?_, by rw [w2]; exact j7⟩
      · rcases w1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> linarith
      · rcases w1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> linarith
      · rcases w1 with ⟨a, b, c⟩ | ⟨a, b, c⟩
        · left; linarith
        · right; linarith
    · push_cast at j1
      rcases w1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> linarith
  · left
    have e := h1 hw; subst e
    rcases h3 with ⟨s, h5⟩ | ⟨h5, -⟩
    · exfalso; apply hw
      rcases h5 with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> exact ⟨by linarith, by linarith, s.le⟩
    · exact ⟨hw, h5⟩

end Scottish110
