import Scottish110.Lens

/-! The turning direction `U` and the height covector `V` with `U·V = 1`, written in the lattice
`ℤ²`; the pairing of consecutive gates on a line; every line is soon stopped. -/

set_option linter.unusedSimpArgs false

open scoped ContDiff
open Real Set Filter Topology

namespace Scottish110

/-- Six lattice vectors with `e (k+1) + e (k-1) = e k`. -/
def ev (k : ℤ) : ℤ × ℤ :=
  if k % 6 = 0 then (1, 0) else if k % 6 = 1 then (0, 1) else if k % 6 = 2 then (-1, 1)
  else if k % 6 = 3 then (-1, 0) else if k % 6 = 4 then (0, -1) else (1, -1)

lemma ev_facts (k : ℤ) : ev (k + 6) = ev k ∧ ev (k + 3) = -ev k ∧ ev (k + 2) = ev (k + 1) - ev k ∧
    (ev k).1 * (ev (k + 1)).2 - (ev k).2 * (ev (k + 1)).1 = 1 := by
  rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with
    h | h | h | h | h | h <;>
  · have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
    have h2 : (k + 2) % 6 = (k % 6 + 2) % 6 := by omega
    have h3 : (k + 3) % 6 = (k % 6 + 3) % 6 := by omega
    have h6 : (k + 6) % 6 = k % 6 := by omega
    rw [h] at h1 h2 h3 h6
    norm_num at h1 h2 h3 h6
    simp [ev, h, h1, h2, h3, h6]

/-- Gluing smooth functions of the sectors. -/
noncomputable def glue (f : ℤ → ℝ → ℝ) (x : ℝ) : ℝ := f ⌊x⌋ (x - ⌊x⌋)

lemma glue_eq {f : ℤ → ℝ → ℝ} (h : ∀ k y, 60 / 100 ≤ y → y ≤ 140 / 100 → f k y = f (k + 1) (y - 1))
    {k : ℤ} {x : ℝ} (h1 : k - 40 / 100 ≤ x) (h2 : x ≤ k + 140 / 100) : glue f x = f k (x - k) := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  have c1 : (⌊x⌋ : ℝ) < k + 2 := by linarith
  have c2 : (k : ℝ) < ⌊x⌋ + 2 := by linarith
  have c1' : ⌊x⌋ < k + 2 := by exact_mod_cast c1
  have c2' : k < ⌊x⌋ + 2 := by exact_mod_cast c2
  rw [glue]
  rcases (by omega : ⌊x⌋ = k - 1 ∨ ⌊x⌋ = k ∨ ⌊x⌋ = k + 1) with e | e | e
  · rw [e] at a b ⊢
    push_cast at a b ⊢
    rw [h (k - 1) _ (by linarith) (by linarith), sub_add_cancel]
    congr 1; ring
  · rw [e]
  · rw [e] at a b ⊢
    push_cast at a b ⊢
    rw [h k (x - k) (by linarith) (by linarith)]
    congr 1; ring

lemma glue_smooth {f : ℤ → ℝ → ℝ} (hs : ∀ k, ContDiff ℝ ∞ (f k))
    (h : ∀ k y, 60 / 100 ≤ y → y ≤ 140 / 100 → f k y = f (k + 1) (y - 1)) :
    ContDiff ℝ ∞ (glue f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  have hc : ContDiff ℝ ∞ fun x' : ℝ => f ⌊x⌋ (x' - ⌊x⌋) :=
    (hs ⌊x⌋).comp (contDiff_id.sub contDiff_const)
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (⌊x⌋ : ℝ) - 40 / 100 < x by linarith),
    gt_mem_nhds (show x < ⌊x⌋ + 140 / 100 by linarith)] with x' h1 h2
  exact glue_eq h h1.le h2.le

/-- Offsets (up to sign) and heights of the two next lattice points. -/
noncomputable def r1 (y : ℝ) : ℝ := 1 / 2 - kap y + gap y
noncomputable def r2 (y : ℝ) : ℝ := 1 / 2 + kap y + gap y
noncomputable def dd (y : ℝ) : ℝ := -(1 / 2) + tt (48 / 100) (52 / 100) y
noncomputable def v1 (y : ℝ) : ℝ := (1 - r1 y * dd y) / (1 + 2 * gap y)
noncomputable def v2 (y : ℝ) : ℝ := v1 y + dd y

lemma g1_pos (y : ℝ) : 0 < 1 + 2 * gap y := by linarith [gap_nonneg y]

lemma r1_smooth : ContDiff ℝ ∞ r1 := by
  unfold r1; have := kap_smooth; have := gap_smooth; fun_prop
lemma r2_smooth : ContDiff ℝ ∞ r2 := by
  unfold r2; have := kap_smooth; have := gap_smooth; fun_prop
lemma dd_smooth : ContDiff ℝ ∞ dd := by
  unfold dd; have := tt_smooth (48 / 100) (52 / 100); fun_prop
lemma v1_smooth : ContDiff ℝ ∞ v1 := by
  unfold v1; have := r1_smooth; have := dd_smooth; have := gap_smooth
  exact ContDiff.div (by fun_prop) (by fun_prop) fun y => (g1_pos y).ne'
lemma v2_smooth : ContDiff ℝ ∞ v2 := by
  unfold v2; have := v1_smooth; have := dd_smooth; fun_prop

lemma rv (y : ℝ) : r2 y * v1 y + r1 y * v2 y = 1 := by
  have h := (g1_pos y).ne'
  have e : v1 y * (1 + 2 * gap y) = 1 - r1 y * dd y := by rw [v1, div_mul_cancel₀ _ h]
  rw [v2]
  have : r1 y + r2 y = 1 + 2 * gap y := by unfold r1 r2; ring
  linear_combination e + v1 y * this

lemma r_range (y : ℝ) : 0 ≤ r1 y ∧ r1 y ≤ 1 ∧ 0 ≤ r2 y ∧ r2 y ≤ 1 ∧ r1 y + r2 y = 1 + 2 * gap y := by
  have g0 := gap_nonneg y
  have g1 := gap_le y
  have k : -(1 / 2) ≤ kap y ∧ kap y ≤ 1 / 2 := by
    rcases le_total y (1 / 2) with h | h
    · obtain ⟨a, b, -⟩ := kap_left h; constructor <;> linarith
    · obtain ⟨a, b, -⟩ := kap_right h; constructor <;> linarith
  unfold r1 r2
  rcases kap_or_gap y with e | e <;> rw [e] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma dd_range (y : ℝ) : -(1 / 2) ≤ dd y ∧ dd y ≤ 1 / 2 := by
  have a := tt_nonneg (48 / 100) (52 / 100) y
  have b := tt_le (48 / 100) (52 / 100) y
  unfold dd; constructor <;> linarith

lemma v_range (y : ℝ) : 45 / 100 ≤ v1 y ∧ v1 y ≤ 3 / 2 ∧ 45 / 100 ≤ v2 y ∧ v2 y ≤ 3 / 2 := by
  obtain ⟨a1, a2, b1, b2, c⟩ := r_range y
  obtain ⟨d1, d2⟩ := dd_range y
  have g0 := gap_nonneg y
  have g1 := gap_le y
  have gp := g1_pos y
  have e2 : v2 y = (1 + r2 y * dd y) / (1 + 2 * gap y) := by
    rw [v2, v1, eq_div_iff gp.ne', add_mul, div_mul_cancel₀ _ gp.ne']
    linear_combination -dd y * c
  have m1 : |r1 y * dd y| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg a1]
    have : |dd y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, d2⟩
    nlinarith [abs_nonneg (dd y)]
  have m2 : |r2 y * dd y| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg b1]
    have : |dd y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, d2⟩
    nlinarith [abs_nonneg (dd y)]
  rw [abs_le] at m1 m2
  rw [e2, v1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rw [le_div_iff₀ gp] | rw [div_le_iff₀ gp]
  all_goals linarith

lemma ends_lo {y : ℝ} (h : y ≤ 40 / 100) : r1 y = 0 ∧ r2 y = 1 ∧ v1 y = 1 ∧ v2 y = 1 / 2 := by
  have a : r1 y = 0 := by rw [r1, kap_lo h, gap_lo (by linarith)]; ring
  have b : v1 y = 1 := by rw [v1, a, gap_lo (by linarith)]; norm_num
  refine ⟨a, by rw [r2, kap_lo h, gap_lo (by linarith)]; ring, b, ?_⟩
  rw [v2, b, dd, tt0 (by norm_num) (by linarith)]; norm_num

lemma ends_hi {y : ℝ} (h : 60 / 100 ≤ y) : r1 y = 1 ∧ r2 y = 0 ∧ v1 y = 1 / 2 ∧ v2 y = 1 := by
  have a : r1 y = 1 := by rw [r1, kap_hi h, gap_hi (by linarith)]; ring
  have d : dd y = 1 / 2 := by rw [dd, tt1 (by norm_num) (by linarith)]; ring
  have b : v1 y = 1 / 2 := by rw [v1, a, d, gap_hi (by linarith)]; norm_num
  refine ⟨a, by rw [r2, kap_hi h, gap_hi (by linarith)]; ring, b, ?_⟩
  rw [v2, b, d]; norm_num

/-- In lattice coordinates `(m, n)`: small offset and small height force the zero vector. -/
lemma frame_sep {y : ℝ} {m n : ℤ} (h1 : |r2 y * n - r1 y * m| ≤ 103 / 100)
    (h2 : |m * v1 y + n * v2 y| ≤ 6 / 100) : m = 0 ∧ n = 0 := by
  obtain ⟨a1, a2, b1, b2, c⟩ := r_range y
  obtain ⟨p1, p2, q1, q2⟩ := v_range y
  have g0 := gap_nonneg y
  have key : ∀ m n : ℤ, |r2 y * n - r1 y * m| ≤ 103 / 100 → |m * v1 y + n * v2 y| ≤ 6 / 100 →
      0 < m → n < 0 → False := by
    intro m n h1 h2 hm hn
    rw [abs_le] at h1 h2
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have s1 : r1 y ≤ r1 y * m := by nlinarith
    have s2 : r2 y ≤ r2 y * -n := by nlinarith
    -- the plateau is excluded by the offset
    have hg : gap y ≤ 15 / 1000 := by linarith [h1.1]
    have hd : y ≤ 48 / 100 ∨ 52 / 100 ≤ y := by
      by_contra hc; push Not at hc
      rw [gap_mid hc.1.le hc.2.le] at hg; norm_num at hg
    have hv : v2 y = v1 y + dd y := rfl
    rcases hd with hd | hd
    · have d : dd y = -(1 / 2) := by rw [dd, tt0 (by norm_num) hd]; ring
      rw [d] at hv
      have hr : 0 ≤ kap y := (kap_left (by linarith)).1
      have hr2 : 1 / 2 ≤ r2 y := by unfold r2; linarith
      have : (n : ℝ) = -1 := by
        have h3 : (-2 : ℝ) < n := by
          by_contra hc; push Not at hc
          nlinarith [h1.1]
        have : -2 < n := by exact_mod_cast h3
        exact_mod_cast (by omega : n = -1)
      rw [this] at h2
      nlinarith [h2.2]
    · have d : dd y = 1 / 2 := by rw [dd, tt1 (by norm_num) hd]; ring
      rw [d] at hv
      have hr : kap y ≤ 0 := (kap_right (by linarith)).1
      have hr1 : 1 / 2 ≤ r1 y := by unfold r1; linarith
      have : (m : ℝ) = 1 := by
        have h3 : (m : ℝ) < 2 := by
          by_contra hc; push Not at hc
          nlinarith [h1.1]
        have : m < 2 := by exact_mod_cast h3
        exact_mod_cast (by omega : m = 1)
      rw [this] at h2
      nlinarith [h2.1]
  rcases lt_trichotomy m 0 with hm | hm | hm <;> rcases lt_trichotomy n 0 with hn | hn | hn
  · exfalso
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    rw [abs_le] at h2; nlinarith [h2.1]
  · exfalso
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [hn, Int.cast_zero, zero_mul, add_zero, abs_le] at h2; nlinarith [h2.1]
  · exfalso
    refine key (-m) (-n) ?_ ?_ (by omega) (by omega)
    · rw [← abs_neg]; push_cast; rw [show -(r2 y * -(n : ℝ) - r1 y * -(m : ℝ)) =
        r2 y * n - r1 y * m by ring]; exact h1
    · rw [← abs_neg]; push_cast; rw [show -(-(m : ℝ) * v1 y + -(n : ℝ) * v2 y) =
        m * v1 y + n * v2 y by ring]; exact h2
  · exfalso
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    rw [hm, Int.cast_zero, zero_mul, zero_add, abs_le] at h2; nlinarith [h2.1]
  · exact ⟨hm, hn⟩
  · exfalso
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hm, Int.cast_zero, zero_mul, zero_add, abs_le] at h2; nlinarith [h2.2]
  · exact (key m n h1 h2 hm hn).elim
  · exfalso
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hn, Int.cast_zero, zero_mul, add_zero, abs_le] at h2; nlinarith [h2.2]
  · exfalso
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_le] at h2; nlinarith [h2.2]

/-! ### The global frame -/

noncomputable def fU1 (k : ℤ) (y : ℝ) : ℝ := r2 y * (ev k).1 + r1 y * (ev (k + 1)).1
noncomputable def fU2 (k : ℤ) (y : ℝ) : ℝ := r2 y * (ev k).2 + r1 y * (ev (k + 1)).2
noncomputable def fV1 (k : ℤ) (y : ℝ) : ℝ := v1 y * (ev (k + 1)).2 - v2 y * (ev k).2
noncomputable def fV2 (k : ℤ) (y : ℝ) : ℝ := -(v1 y * (ev (k + 1)).1) + v2 y * (ev k).1

/-- The direction of the base field. -/
noncomputable def U1 : ℝ → ℝ := glue fU1
noncomputable def U2 : ℝ → ℝ := glue fU2
/-- The height covector. -/
noncomputable def V1 : ℝ → ℝ := glue fV1
noncomputable def V2 : ℝ → ℝ := glue fV2

lemma ev_two (k : ℤ) : ((ev (k + 1 + 1)).1 : ℝ) = (ev (k + 1)).1 - (ev k).1 ∧
    ((ev (k + 1 + 1)).2 : ℝ) = (ev (k + 1)).2 - (ev k).2 := by
  have h := (ev_facts k).2.2.1
  rw [show k + 1 + 1 = k + 2 by ring, h]; push_cast; simp

lemma fU1_glue (k : ℤ) (y : ℝ) (h1 : 60 / 100 ≤ y) (h2 : y ≤ 140 / 100) :
    fU1 k y = fU1 (k + 1) (y - 1) := by
  obtain ⟨a, b, -, -⟩ := ends_hi h1
  obtain ⟨c, d, -, -⟩ := ends_lo (y := y - 1) (by linarith)
  rw [fU1, fU1, a, b, c, d]; ring
lemma fU2_glue (k : ℤ) (y : ℝ) (h1 : 60 / 100 ≤ y) (h2 : y ≤ 140 / 100) :
    fU2 k y = fU2 (k + 1) (y - 1) := by
  obtain ⟨a, b, -, -⟩ := ends_hi h1
  obtain ⟨c, d, -, -⟩ := ends_lo (y := y - 1) (by linarith)
  rw [fU2, fU2, a, b, c, d]; ring
lemma fV1_glue (k : ℤ) (y : ℝ) (h1 : 60 / 100 ≤ y) (h2 : y ≤ 140 / 100) :
    fV1 k y = fV1 (k + 1) (y - 1) := by
  obtain ⟨-, -, a, b⟩ := ends_hi h1
  obtain ⟨-, -, c, d⟩ := ends_lo (y := y - 1) (by linarith)
  rw [fV1, fV1, a, b, c, d, (ev_two k).2]; ring
lemma fV2_glue (k : ℤ) (y : ℝ) (h1 : 60 / 100 ≤ y) (h2 : y ≤ 140 / 100) :
    fV2 k y = fV2 (k + 1) (y - 1) := by
  obtain ⟨-, -, a, b⟩ := ends_hi h1
  obtain ⟨-, -, c, d⟩ := ends_lo (y := y - 1) (by linarith)
  rw [fV2, fV2, a, b, c, d, (ev_two k).1]; ring

lemma U1_smooth : ContDiff ℝ ∞ U1 := glue_smooth (fun k => by
  unfold fU1; have := r1_smooth; have := r2_smooth; fun_prop) fU1_glue
lemma U2_smooth : ContDiff ℝ ∞ U2 := glue_smooth (fun k => by
  unfold fU2; have := r1_smooth; have := r2_smooth; fun_prop) fU2_glue
lemma V1_smooth : ContDiff ℝ ∞ V1 := glue_smooth (fun k => by
  unfold fV1; have := v1_smooth; have := v2_smooth; fun_prop) fV1_glue
lemma V2_smooth : ContDiff ℝ ∞ V2 := glue_smooth (fun k => by
  unfold fV2; have := v1_smooth; have := v2_smooth; fun_prop) fV2_glue

lemma glue_periodic {f : ℤ → ℝ → ℝ} (h : ∀ k y, f (k + 6) y = f k y) (x : ℝ) (j : ℤ) :
    glue f (x - 6 * j) = glue f x := by
  have hn : ∀ (j : ℤ) k y, f (k - 6 * j) y = f k y := by
    intro j
    induction j using Int.induction_on with
    | zero => intro k y; simp
    | succ i ih =>
      intro k y
      rw [← h, show k - 6 * ((i : ℤ) + 1) + 6 = k - 6 * i by ring]; exact ih k y
    | pred i ih =>
      intro k y
      rw [show k - 6 * (-(i : ℤ) - 1) = k - 6 * -(i : ℤ) + 6 by ring, h]; exact ih k y
  have e : ⌊x - 6 * (j : ℝ)⌋ = ⌊x⌋ - 6 * j := by
    rw [show x - 6 * (j : ℝ) = x - ((6 * j : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast]
  rw [glue, glue, e, hn]; congr 1; push_cast; ring

lemma ev_six (k : ℤ) : ev (k + 6) = ev k ∧ ev (k + 6 + 1) = ev (k + 1) :=
  ⟨(ev_facts k).1, by rw [show k + 6 + 1 = k + 1 + 6 by ring, (ev_facts (k + 1)).1]⟩

lemma U1_per (x : ℝ) (j : ℤ) : U1 (x - 6 * j) = U1 x := glue_periodic (fun k y => by
  rw [fU1, fU1, (ev_six k).1, (ev_six k).2]) x j
lemma U2_per (x : ℝ) (j : ℤ) : U2 (x - 6 * j) = U2 x := glue_periodic (fun k y => by
  rw [fU2, fU2, (ev_six k).1, (ev_six k).2]) x j
lemma V1_per (x : ℝ) (j : ℤ) : V1 (x - 6 * j) = V1 x := glue_periodic (fun k y => by
  rw [fV1, fV1, (ev_six k).1, (ev_six k).2]) x j
lemma V2_per (x : ℝ) (j : ℤ) : V2 (x - 6 * j) = V2 x := glue_periodic (fun k y => by
  rw [fV2, fV2, (ev_six k).1, (ev_six k).2]) x j

/-- The frame at a point of the closed sector `k`. -/
lemma frame {k : ℤ} {x : ℝ} (h1 : k ≤ x) (h2 : x ≤ k + 1) :
    U1 x = fU1 k (x - k) ∧ U2 x = fU2 k (x - k) ∧ V1 x = fV1 k (x - k) ∧ V2 x = fV2 k (x - k) :=
  ⟨glue_eq fU1_glue (by linarith) (by linarith), glue_eq fU2_glue (by linarith) (by linarith),
    glue_eq fV1_glue (by linarith) (by linarith), glue_eq fV2_glue (by linarith) (by linarith)⟩

lemma ev_det (k : ℤ) : ((ev k).1 : ℝ) * (ev (k + 1)).2 - (ev k).2 * (ev (k + 1)).1 = 1 := by
  exact_mod_cast (ev_facts k).2.2.2

lemma UV (x : ℝ) : U1 x * V1 x + U2 x * V2 x = 1 := by
  obtain ⟨a, b, c, d⟩ := frame (Int.floor_le x) (Int.lt_floor_add_one x).le
  have e := ev_det ⌊x⌋
  rw [a, b, c, d, fU1, fU2, fV1, fV2]
  linear_combination rv (x - ⌊x⌋) + (r2 (x - ⌊x⌋) * v1 (x - ⌊x⌋) + r1 (x - ⌊x⌋) * v2 (x - ⌊x⌋)) * e

lemma ev_abs (k : ℤ) : |((ev k).1 : ℝ)| ≤ 1 ∧ |((ev k).2 : ℝ)| ≤ 1 := by
  unfold ev; split_ifs <;> norm_num

lemma UV_bound (x : ℝ) : |U1 x| ≤ 2 ∧ |U2 x| ≤ 2 ∧ |V1 x| ≤ 3 ∧ |V2 x| ≤ 3 := by
  obtain ⟨a, b, c, d⟩ := frame (Int.floor_le x) (Int.lt_floor_add_one x).le
  obtain ⟨a1, a2, b1, b2, -⟩ := r_range (x - ⌊x⌋)
  obtain ⟨p1, p2, q1, q2⟩ := v_range (x - ⌊x⌋)
  have e1 := ev_abs ⌊x⌋
  have e2 := ev_abs (⌊x⌋ + 1)
  have k : ∀ {p e c : ℝ}, 0 ≤ p → p ≤ c → |e| ≤ 1 → |p * e| ≤ c := fun {p e c} h1 h2 h3 => by
    rw [abs_mul, abs_of_nonneg h1]; nlinarith [abs_nonneg e]
  rw [a, b, c, d, fU1, fU2, fV1, fV2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (abs_add_le _ _).trans (by linarith [k b1 b2 e1.1, k a1 a2 e2.1])
  · exact (abs_add_le _ _).trans (by linarith [k b1 b2 e1.2, k a1 a2 e2.2])
  · exact (abs_sub _ _).trans (by
      linarith [k (by linarith) p2 e2.2, k (by linarith) q2 e1.2])
  · refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith [k (by linarith) p2 e2.1, k (by linarith) q2 e1.1]

/-- Offset of a plane vector from the line in direction `U`. -/
noncomputable def off (x a b : ℝ) : ℝ := U1 x * b - U2 x * a
/-- Height of a plane vector. -/
noncomputable def prog (x a b : ℝ) : ℝ := V1 x * a + V2 x * b
noncomputable def loff (x : ℝ) (d : ℤ × ℤ) : ℝ := off x d.1 d.2
noncomputable def lprog (x : ℝ) (d : ℤ × ℤ) : ℝ := prog x d.1 d.2

lemma loff_add (x) (d e : ℤ × ℤ) : loff x (d + e) = loff x d + loff x e := by
  simp only [loff, off, Prod.fst_add, Prod.snd_add]; push_cast; ring
lemma lprog_add (x) (d e : ℤ × ℤ) : lprog x (d + e) = lprog x d + lprog x e := by
  simp only [lprog, prog, Prod.fst_add, Prod.snd_add]; push_cast; ring
lemma loff_neg (x) (d : ℤ × ℤ) : loff x (-d) = -loff x d := by
  simp only [loff, off, Prod.fst_neg, Prod.snd_neg]; push_cast; ring
lemma lprog_neg (x) (d : ℤ × ℤ) : lprog x (-d) = -lprog x d := by
  simp only [lprog, prog, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

/-- Real plane vectors in the basis of the sector. -/
lemma coords {k : ℤ} {x : ℝ} (h1 : k ≤ x) (h2 : x ≤ k + 1) (a b : ℝ) :
    off x a b = r2 (x - k) * ((ev k).1 * b - (ev k).2 * a) -
      r1 (x - k) * (a * (ev (k + 1)).2 - b * (ev (k + 1)).1) ∧
    prog x a b = (a * (ev (k + 1)).2 - b * (ev (k + 1)).1) * v1 (x - k) +
      ((ev k).1 * b - (ev k).2 * a) * v2 (x - k) := by
  obtain ⟨p, q, r, s⟩ := frame h1 h2
  rw [off, prog, p, q, r, s, fU1, fU2, fV1, fV2]
  constructor <;> ring

lemma lcoords {k : ℤ} {x : ℝ} (h1 : k ≤ x) (h2 : x ≤ k + 1) (d : ℤ × ℤ) : ∃ m n : ℤ,
    loff x d = r2 (x - k) * n - r1 (x - k) * m ∧ lprog x d = m * v1 (x - k) + n * v2 (x - k) ∧
    (m = 0 → n = 0 → d = 0) ∧ (n = 0 → m = 1 → d = ev k) ∧ (m = 0 → n = 1 → d = ev (k + 1)) := by
  have e := (ev_facts k).2.2.2
  refine ⟨d.1 * (ev (k + 1)).2 - d.2 * (ev (k + 1)).1, (ev k).1 * d.2 - (ev k).2 * d.1, ?_, ?_, ?_⟩
  · rw [loff, (coords h1 h2 _ _).1]; push_cast; ring
  · rw [lprog, (coords h1 h2 _ _).2]; push_cast; ring
  · set m := d.1 * (ev (k + 1)).2 - d.2 * (ev (k + 1)).1 with hm
    set n := (ev k).1 * d.2 - (ev k).2 * d.1 with hn
    have d1 : d.1 = m * (ev k).1 + n * (ev (k + 1)).1 := by
      rw [hm, hn]; linear_combination -d.1 * e
    have d2 : d.2 = m * (ev k).2 + n * (ev (k + 1)).2 := by
      rw [hm, hn]; linear_combination -d.2 * e
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
      refine Prod.ext (d1.trans ?_) (d2.trans ?_) <;> rw [a, b] <;> simp

lemma lvals {k : ℤ} {x : ℝ} (h1 : k ≤ x) (h2 : x ≤ k + 1) :
    loff x (ev k) = -r1 (x - k) ∧ lprog x (ev k) = v1 (x - k) ∧
    loff x (ev (k + 1)) = r2 (x - k) ∧ lprog x (ev (k + 1)) = v2 (x - k) := by
  have e := ev_det k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loff, (coords h1 h2 _ _).1]; linear_combination -r1 (x - k) * e
  · rw [lprog, (coords h1 h2 _ _).2]; linear_combination v1 (x - k) * e
  · rw [loff, (coords h1 h2 _ _).1]; linear_combination r2 (x - k) * e
  · rw [lprog, (coords h1 h2 _ _).2]; linear_combination v2 (x - k) * e

/-- Two gates whose windows and heights nearly agree are the same. -/
lemma gate_sep {x : ℝ} {d : ℤ × ℤ} (h1 : |loff x d| ≤ 103 / 100) (h2 : |lprog x d| ≤ 6 / 100) :
    d = 0 := by
  obtain ⟨m, n, a, b, c, -⟩ := lcoords (Int.floor_le x) (Int.lt_floor_add_one x).le d
  rw [a] at h1; rw [b] at h2
  obtain ⟨hm, hn⟩ := frame_sep h1 h2
  exact c hm hn

/-- From the gate at `0`, the line with offset `s` next meets, forwards, the open gate at `d`. -/
def Fwd (x s : ℝ) (d : ℤ × ℤ) : Prop :=
  |s - loff x d| < 1 / 2 ∧ 0 < lprog x d ∧
    ∀ e, 0 < lprog x e → lprog x e < lprog x d → 1 / 2 < |s - loff x e|

/-- The same backwards. -/
def Bwd (x s : ℝ) (d : ℤ × ℤ) : Prop :=
  |s - loff x d| < 1 / 2 ∧ lprog x d < 0 ∧
    ∀ e, lprog x e < 0 → lprog x d < lprog x e → 1 / 2 < |s - loff x e|

/-- The pairing: whatever leaves `0` for `d` arrives at `d` from `0`. -/
theorem Fwd.pair {x s : ℝ} {d : ℤ × ℤ} (hs : |s| < 1 / 2) (h : Fwd x s d) :
    Bwd x (s - loff x d) (-d) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by rw [lprog_neg]; linarith, fun e he hd => ?_⟩
  · simpa [loff_neg] using hs
  · have := h3 (d + e) (by rw [lprog_add]; rw [lprog_neg] at hd; linarith)
      (by rw [lprog_add]; linarith)
    rwa [loff_add, ← sub_sub] at this

/-- Two different gates met by one line are not met at the same height. -/
lemma no_tie {x s : ℝ} {d e : ℤ × ℤ} (h : lprog x e = lprog x d)
    (hd : |s - loff x d| ≤ 1 / 2) (he : |s - loff x e| ≤ 1 / 2) : e = d := by
  rw [← sub_eq_zero, sub_eq_add_neg]
  rw [abs_le] at hd he
  refine gate_sep (x := x) ?_ ?_
  · rw [loff_add, loff_neg, abs_le]; constructor <;> linarith [hd.1, hd.2, he.1, he.2]
  · rw [lprog_add, lprog_neg, h]; norm_num

lemma Bwd.unique {x s : ℝ} {d e : ℤ × ℤ} (hd : Bwd x s d) (he : Bwd x s e) : e = d := by
  rcases lt_trichotomy (lprog x e) (lprog x d) with h | h | h
  · exact absurd (he.2.2 d hd.2.1 h) (not_lt.2 hd.1.le)
  · exact no_tie h hd.1.le he.1.le
  · exact absurd (hd.2.2 e he.2.1 h) (not_lt.2 he.1.le)

lemma Fwd.reflect {x s : ℝ} {d : ℤ × ℤ} (h : Fwd x (-s) d) : Bwd x s (-d) := by
  obtain ⟨h1, h2, h3⟩ := h
  have n : ∀ t : ℝ, |s - -t| = |-s - t| := fun t => by rw [← abs_neg]; congr 1; ring
  refine ⟨by rw [loff_neg, n]; exact h1, by rw [lprog_neg]; linarith, fun e he hd => ?_⟩
  have := h3 (-e) (by rw [lprog_neg]; linarith) (by rw [lprog_neg] at hd ⊢; linarith)
  rwa [loff_neg, ← n, neg_neg] at this

lemma front_aux {r q a b s : ℝ} {m n : ℤ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : 1 ≤ r + q)
    (hs : s < 1 / 2) (hw : -(1 / 2) ≤ s - (q * n - r * m)) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < m * a + n * b) : 0 ≤ m := by
  by_contra hm; push Not at hm
  have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
  have t1 : r * m ≤ r * (-1) := mul_le_mul_of_nonneg_left hm' hr
  rcases lt_or_ge 0 n with hn | hn
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have t2 : q * 1 ≤ q * n := mul_le_mul_of_nonneg_left hn' hq
    linarith
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    have t2 : (n : ℝ) * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn' hb.le
    have t3 : (m : ℝ) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    linarith

/-- Lattice points in front whose window contains `s` lie in the closed sector. -/
lemma in_front {k : ℤ} {x s : ℝ} (h1 : k ≤ x) (h2 : x ≤ k + 1) (hs : |s| < 1 / 2) {e : ℤ × ℤ}
    (he : 0 < lprog x e) (hw : |s - loff x e| ≤ 1 / 2) : ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧
      loff x e = r2 (x - k) * n - r1 (x - k) * m ∧
      lprog x e = m * v1 (x - k) + n * v2 (x - k) := by
  obtain ⟨m, n, l1, l2, -⟩ := lcoords h1 h2 e
  obtain ⟨a1, -, b1, -, hc⟩ := r_range (x - k)
  obtain ⟨p1, -, q1, -⟩ := v_range (x - k)
  have g0 := gap_nonneg (x - k)
  have hs' := abs_lt.1 hs
  rw [l1, abs_le] at hw
  rw [l2] at he
  refine ⟨m, n, ?_, ?_, l1, l2⟩
  · exact front_aux (n := n) a1 b1 (by linarith) hs'.2 hw.1 (by linarith) (by linarith) he
  · refine front_aux (n := m) (s := -s) b1 a1 (by linarith) (by linarith) ?_ (a := v2 (x - k))
      (b := v1 (x - k)) (by linarith) (by linarith) (by linarith)
    linarith [hw.2]

set_option maxHeartbeats 1000000 in
/-- The first gate met from offset `s` in the sector `k`. -/
lemma fwd_label {k : ℤ} {x s : ℝ} (h1 : k ≤ x) (h2 : x ≤ k + 1) (hs : |s| < 1 / 2) :
    (s < kap (x - k) - gap (x - k) → Fwd x s (ev k)) ∧
    (kap (x - k) + gap (x - k) < s → Fwd x s (ev (k + 1))) ∧
    (kap (x - k) - gap (x - k) < s → s < kap (x - k) + gap (x - k) →
      Fwd x s (ev k + ev (k + 1))) := by
  obtain ⟨a, b, c, d⟩ := lvals h1 h2
  set y := x - k with hy
  obtain ⟨a1, a2, b1, b2, hc⟩ := r_range y
  obtain ⟨p1, p2, q1, q2⟩ := v_range y
  have e1 : kap y - gap y = 1 / 2 - r1 y := by unfold r1; ring
  have e2 : kap y + gap y = r2 y - 1 / 2 := by unfold r2; ring
  have g0 := gap_nonneg y
  rw [e1, e2]
  have hs' := abs_lt.1 hs
  have front : ∀ e, 0 < lprog x e → |s - loff x e| ≤ 1 / 2 → ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧
      loff x e = r2 y * n - r1 y * m ∧ lprog x e = m * v1 y + n * v2 y :=
    fun e he hw => in_front h1 h2 hs he hw
  have cases : ∀ m n : ℤ, 0 ≤ m → 0 ≤ n → (m = 0 ∧ n = 0) ∨ (1 ≤ m ∧ n = 0) ∨ (m = 0 ∧ 1 ≤ n) ∨
      (1 ≤ m ∧ 1 ≤ n) := fun m n _ _ => by omega
  refine ⟨fun h => ⟨?_, ?_, fun e he hlt => ?_⟩, fun h => ⟨?_, ?_, fun e he hlt => ?_⟩,
    fun h h' => ⟨?_, ?_, fun e he hlt => ?_⟩⟩
  · rw [a, abs_lt]; constructor <;> linarith
  · rw [b]; linarith
  · by_contra hw; push Not at hw
    obtain ⟨m, n, hm, hn, l1, l2⟩ := front e he hw
    rw [l2, b] at hlt; rw [l2] at he; rw [l1, abs_le] at hw
    rcases cases m n hm hn with ⟨rfl, rfl⟩ | ⟨i, rfl⟩ | ⟨rfl, i⟩ | ⟨i, j⟩
    · simp at he
    · have i' : (1 : ℝ) ≤ m := by exact_mod_cast i
      push_cast at hlt; nlinarith
    · have i' : (1 : ℝ) ≤ n := by exact_mod_cast i
      push_cast at hw; nlinarith [hw.1]
    · have i' : (1 : ℝ) ≤ m := by exact_mod_cast i
      have j' : (1 : ℝ) ≤ n := by exact_mod_cast j
      nlinarith
  · rw [c, abs_lt]; constructor <;> linarith
  · rw [d]; linarith
  · by_contra hw; push Not at hw
    obtain ⟨m, n, hm, hn, l1, l2⟩ := front e he hw
    rw [l2, d] at hlt; rw [l2] at he; rw [l1, abs_le] at hw
    rcases cases m n hm hn with ⟨rfl, rfl⟩ | ⟨i, rfl⟩ | ⟨rfl, i⟩ | ⟨i, j⟩
    · simp at he
    · have i' : (1 : ℝ) ≤ m := by exact_mod_cast i
      push_cast at hw; nlinarith [hw.2]
    · have i' : (1 : ℝ) ≤ n := by exact_mod_cast i
      push_cast at hlt; nlinarith
    · have i' : (1 : ℝ) ≤ m := by exact_mod_cast i
      have j' : (1 : ℝ) ≤ n := by exact_mod_cast j
      nlinarith
  · rw [loff_add, a, c, abs_lt]; constructor <;> linarith
  · rw [lprog_add, b, d]; linarith
  · by_contra hw; push Not at hw
    obtain ⟨m, n, hm, hn, l1, l2⟩ := front e he hw
    rw [l2, lprog_add, b, d] at hlt; rw [l2] at he; rw [l1, abs_le] at hw
    rcases cases m n hm hn with ⟨rfl, rfl⟩ | ⟨i, rfl⟩ | ⟨rfl, i⟩ | ⟨i, j⟩
    · simp at he
    · have i' : (1 : ℝ) ≤ m := by exact_mod_cast i
      push_cast at hw; nlinarith [hw.2]
    · have i' : (1 : ℝ) ≤ n := by exact_mod_cast i
      push_cast at hw; nlinarith [hw.1]
    · have i' : (1 : ℝ) ≤ m := by exact_mod_cast i
      have j' : (1 : ℝ) ≤ n := by exact_mod_cast j
      nlinarith

lemma ev_opp {j k : ℤ} (h : k = j + 3 ∨ k = j - 3) :
    ev k = -ev j ∧ ev (k + 1) = -ev (j + 1) := by
  rcases h with rfl | rfl
  · exact ⟨(ev_facts j).2.1, by rw [show j + 3 + 1 = j + 1 + 3 by ring, (ev_facts (j + 1)).2.1]⟩
  · have a := (ev_facts (j - 3)).2.1
    have b := (ev_facts (j - 3 + 1)).2.1
    rw [show j - 3 + 3 = j by ring] at a
    rw [show j - 3 + 1 + 3 = j + 1 by ring] at b
    rw [a, b]; simp

/-- What came from `d` leaves for `d`. -/
theorem label {w w' : Pl} (h : TR w w') (hw : 0 ≤ w.1 ∧ w.1 ≤ 6 ∧ |w.2| ≤ 1 / 2) :
    0 < w'.1 ∧ w'.1 < 6 ∧ |w'.2| < 1 / 2 ∧ ∃ d, Bwd w.1 w.2 d ∧ Fwd w'.1 w'.2 d := by
  rcases h with ⟨h, -⟩ | ⟨s, s', x0, x6, j, -, j1, j2, y, y0, y1, hy, hL⟩
  · exact absurd hw h
  refine ⟨x0, x6, s', ?_⟩
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (k = (j : ℤ) + 3 ∨ k = (j : ℤ) - 3) ∧ w'.1 = k + y := by
    rcases hy with hy | hy
    · exact ⟨j + 3, Or.inl rfl, by push_cast; linarith⟩
    · exact ⟨j - 3, Or.inr rfl, by push_cast; linarith⟩
  obtain ⟨o1, o2⟩ := ev_opp hk
  have F := fwd_label (k := (j : ℤ)) (x := w.1) (s := -w.2) (by exact_mod_cast j1)
    (by exact_mod_cast j2) (by rwa [abs_neg])
  have G := fwd_label (k := k) (x := w'.1) (s := w'.2) (by linarith) (by linarith) s'
  rw [show w'.1 - (k : ℝ) = y by linarith, o1, o2] at G
  simp only [Int.cast_natCast] at F
  rcases hL with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d⟩
  · exact ⟨_, (F.1 (by linarith)).reflect, G.1 b⟩
  · exact ⟨_, (F.2.1 (by linarith)).reflect, G.2.1 b⟩
  · refine ⟨_, (F.2.2 (by linarith) (by linarith)).reflect, ?_⟩
    rw [neg_add]; exact G.2.2 c d

lemma half_mul {p e : ℝ} (hp : 0 ≤ p) (h1 : -(1 / 2) ≤ e) (h2 : e ≤ 1 / 2) :
    -(p / 2) ≤ p * e ∧ p * e ≤ p / 2 := by
  have a := mul_le_mul_of_nonneg_left h1 hp
  have b := mul_le_mul_of_nonneg_left h2 hp
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- Every line is stopped within bounded height. -/
theorem exists_target (x a b : ℝ) : ∃ d : ℤ × ℤ, |off x a b - loff x d| ≤ 1 / 2 ∧
    1 ≤ lprog x d - prog x a b ∧ lprog x d - prog x a b ≤ 12 := by
  set k := ⌊x⌋ with hk
  have h1 : (k : ℝ) ≤ x := Int.floor_le x
  have h2 : x ≤ k + 1 := (Int.lt_floor_add_one x).le
  obtain ⟨a', b', c', d'⟩ := lvals h1 h2
  obtain ⟨o, p⟩ := coords h1 h2 a b
  set y := x - k with hy
  obtain ⟨a1, a2, b1, b2, hc⟩ := r_range y
  obtain ⟨p1, p2, q1, q2⟩ := v_range y
  have g0 := gap_nonneg y
  have g1 := gap_le y
  -- real coordinates of the point seven units ahead
  set M : ℝ := a * (ev (k + 1)).2 - b * (ev (k + 1)).1 + 7 * r2 y with hM
  set N : ℝ := (ev k).1 * b - (ev k).2 * a + 7 * r1 y with hN
  have eo : off x a b = r2 y * N - r1 y * M := by rw [o, hM, hN]; ring
  have ep : prog x a b + 7 = M * v1 y + N * v2 y := by
    rw [p, hM, hN]; linear_combination -7 * rv y
  have rm := abs_le.1 (abs_sub_round M)
  have rn := abs_le.1 (abs_sub_round N)
  set m := round M
  set n := round N
  have lat : ∀ m n : ℤ, loff x (m • ev k + n • ev (k + 1)) = r2 y * n - r1 y * m ∧
      lprog x (m • ev k + n • ev (k + 1)) = m * v1 y + n * v2 y := by
    intro m n
    have s1 : ∀ (m : ℤ) e, loff x (m • e) = m * loff x e := fun m e => by
      simp only [loff, off, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring
    have s2 : ∀ (m : ℤ) e, lprog x (m • e) = m * lprog x e := fun m e => by
      simp only [lprog, prog, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring
    rw [loff_add, lprog_add, s1, s1, s2, s2, a', b', c', d']
    constructor <;> ring
  set s := r2 y * (N - n) - r1 y * (M - m) with hs
  have w1 := half_mul b1 rn.1 rn.2
  have w2 := half_mul a1 rm.1 rm.2
  have s1 : |s| ≤ 53 / 100 := by rw [hs, abs_le]; constructor <;> linarith
  set t := (M - m) * v1 y + (N - n) * v2 y with ht
  have w3 := half_mul (show 0 ≤ v1 y by linarith) rm.1 rm.2
  have w4 := half_mul (show 0 ≤ v2 y by linarith) rn.1 rn.2
  have t1 : -(3 / 2) ≤ t ∧ t ≤ 3 / 2 := by rw [ht]; constructor <;> linarith
  -- one more step along the longer of the two offsets
  have fin : ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 1 → ∃ i : ℤ, |s - r * i| ≤ 1 / 2 ∧ -1 ≤ (i : ℝ) ∧ (i : ℝ) ≤ 1 := by
    intro r hr hr'
    have s2 := abs_le.1 s1
    rcases le_total |s| (1 / 2) with h | h
    · exact ⟨0, by simpa using h, by norm_num, by norm_num⟩
    · rcases le_total 0 s with h3 | h3
      · rw [abs_of_nonneg h3] at h
        exact ⟨1, by push_cast; rw [abs_le]; constructor <;> linarith, by norm_num, by norm_num⟩
      · rw [abs_of_nonpos h3] at h
        exact ⟨-1, by push_cast; rw [abs_le]; constructor <;> linarith, by norm_num, by norm_num⟩
  rcases le_total (1 / 2) (r2 y) with h | h
  · obtain ⟨i, i1, i2, i3⟩ := fin _ h b2
    refine ⟨m • ev k + (n + i) • ev (k + 1), ?_, ?_⟩
    · rw [(lat _ _).1, eo]
      convert i1 using 2; rw [hs]; push_cast; ring
    · have e : lprog x (m • ev k + (n + i) • ev (k + 1)) - prog x a b = 7 - t + i * v2 y := by
        rw [(lat _ _).2, ht]; push_cast; linarith
      rw [e]; constructor <;> nlinarith [t1.1, t1.2]
  · obtain ⟨i, i1, i2, i3⟩ := fin (r1 y) (by linarith) a2
    refine ⟨(m - i) • ev k + n • ev (k + 1), ?_, ?_⟩
    · rw [(lat _ _).1, eo]
      convert i1 using 2; rw [hs]; push_cast; ring
    · have e : lprog x ((m - i) • ev k + n • ev (k + 1)) - prog x a b = 7 - t - i * v1 y := by
        rw [(lat _ _).2, ht]; push_cast; linarith
      rw [e]; constructor <;> nlinarith [t1.1, t1.2]

end Scottish110
