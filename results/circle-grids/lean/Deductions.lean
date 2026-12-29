import Stable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Lean formalization of the four Section 3 deductions in `paper.tex` (plus general-`r` scaling
of the explicit constructions from `paper.tex:32`):
1. Coverage interpretation (2D Lebesgue measure of disjoint-interior disks and rectangle,
   giving covered fraction `n * π * r^2 / (W * H) ≤ π / 4` for `n = 9, 10`).
2. Single-row attainment (`((2i + 1) * r, r)` in a `2nr × 2r` rectangle).
3. Normalization and axis-swapping reduction from `Packing` to stability (`stableNine`, `stableTen`).
4. Equality classification at `W * H = 4 * n * r^2` (and at coverage `π / 4`), where `δ = 0`.
5. General-`r` scaling (`packing_scale`) applied to the `3 × 3`, `2 × 5`, and staggered `4-3-4`
   constructions (`attains_grid_nine`, `attains_grid_ten`, `eleven_general_r`).
-/

namespace Rectangle.Deductions

open MeasureTheory
open Rectangle Rectangle.Stability

/-! ### Deduction 1: Coverage interpretation (disk area and additivity) -/

/-- Closed Euclidean disk of radius `r` centered at `(cx, cy)` in `ℝ × ℝ`. -/
def disk (r cx cy : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 ≤ r ^ 2}

/-- Open Euclidean disk of radius `r` centered at `(cx, cy)` in `ℝ × ℝ`. -/
def openDisk (r cx cy : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 < r ^ 2}

/-- Closed axis-aligned rectangle `[0, W] × [0, H]` in `ℝ × ℝ`. -/
def rect (W H : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H}

/-- Fraction of `[0, W] × [0, H]` covered by the union of the `n` closed disks,
using 2D Lebesgue measure (`volume`). -/
noncomputable def coveredFraction {n : ℕ} (r W H : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (volume (⋃ i : Fin n, disk r (x i) (y i))).toReal / (volume (rect W H)).toReal

private lemma preimage_disk_complex {r : ℝ} (hr : 0 ≤ r) (cx cy : ℝ) :
    Complex.measurableEquivRealProd ⁻¹' disk r cx cy =
      Metric.closedBall ({ re := cx, im := cy } : ℂ) r := by
  ext z
  simp only [Set.mem_preimage, disk, Set.mem_ofPred_eq, Complex.measurableEquivRealProd_apply,
    Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖z - ({ re := cx, im := cy } : ℂ)‖ ^ 2 = (z.re - cx) ^ 2 + (z.im - cy) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [← hnorm, sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr]

private lemma preimage_openDisk_complex {r : ℝ} (hr : 0 ≤ r) (cx cy : ℝ) :
    Complex.measurableEquivRealProd ⁻¹' openDisk r cx cy =
      Metric.ball ({ re := cx, im := cy } : ℂ) r := by
  ext z
  simp only [Set.mem_preimage, openDisk, Set.mem_ofPred_eq, Complex.measurableEquivRealProd_apply,
    Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖z - ({ re := cx, im := cy } : ℂ)‖ ^ 2 = (z.re - cx) ^ 2 + (z.im - cy) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [← hnorm, sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr]

lemma volume_disk {r : ℝ} (hr : 0 ≤ r) (cx cy : ℝ) :
    volume (disk r cx cy) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hm : MeasurableSet (disk r cx cy) := by
    refine IsClosed.measurableSet ?_
    exact isClosed_le
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2))
      continuous_const
  rw [← hmp.measure_preimage hm.nullMeasurableSet, preimage_disk_complex hr,
    Complex.volume_closedBall]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

lemma volume_openDisk {r : ℝ} (hr : 0 ≤ r) (cx cy : ℝ) :
    volume (openDisk r cx cy) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hm : MeasurableSet (openDisk r cx cy) := by
    refine IsOpen.measurableSet ?_
    exact isOpen_lt
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2))
      continuous_const
  rw [← hmp.measure_preimage hm.nullMeasurableSet, preimage_openDisk_complex hr,
    Complex.volume_ball]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

lemma volume_rect {W H : ℝ} (hW : 0 ≤ W) :
    volume (rect W H) = ENNReal.ofReal (W * H) := by
  have hEq : rect W H = Set.Icc (0 : ℝ) W ×ˢ Set.Icc (0 : ℝ) H := by
    ext ⟨u, v⟩
    simp [rect, Set.mem_Icc]
    tauto
  rw [hEq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    sub_zero, sub_zero, ENNReal.ofReal_mul hW]

theorem packing_disks_subset_rect {n : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}
    (p : Packing r W H x y) :
    (⋃ i : Fin n, disk r (x i) (y i)) ⊆ rect W H := by
  intro ⟨u, v⟩ hp
  rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
  exact p.inside i u v hi

theorem volume_iUnion_disk {n : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}
    (p : Packing r W H x y) :
    volume (⋃ i : Fin n, disk r (x i) (y i)) = ENNReal.ofReal ((n : ℝ) * Real.pi * r ^ 2) := by
  have hr : 0 ≤ r := p.radius.le
  have hopen_meas : ∀ i : Fin n, MeasurableSet (openDisk r (x i) (y i)) := fun i =>
    (isOpen_lt
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2))
      continuous_const).measurableSet
  have hdisj : Pairwise (fun i j : Fin n => Disjoint (openDisk r (x i) (y i)) (openDisk r (x j) (y j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ⟨u, v⟩ hi hj
    exact p.disjoint i j hij u v hi hj
  have hsub : (⋃ i : Fin n, openDisk r (x i) (y i)) ⊆ ⋃ i : Fin n, disk r (x i) (y i) :=
    Set.iUnion_mono fun i _ h => by exact le_of_lt (show (_ - x i) ^ 2 + (_ - y i) ^ 2 < r ^ 2 from h)
  have hlo : (n : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) ≤
      volume (⋃ i : Fin n, disk r (x i) (y i)) := by
    calc (n : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2)
        = ∑ _i : Fin n, ENNReal.ofReal (Real.pi * r ^ 2) := by simp
      _ = ∑ i : Fin n, volume (openDisk r (x i) (y i)) := by
          simp [volume_openDisk hr]
      _ = volume (⋃ i : Fin n, openDisk r (x i) (y i)) := by
          rw [measure_iUnion hdisj hopen_meas, tsum_fintype]
      _ ≤ volume (⋃ i : Fin n, disk r (x i) (y i)) := measure_mono hsub
  have hhi : volume (⋃ i : Fin n, disk r (x i) (y i)) ≤
      (n : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) := by
    calc volume (⋃ i : Fin n, disk r (x i) (y i))
        ≤ ∑' i : Fin n, volume (disk r (x i) (y i)) := measure_iUnion_le _
      _ = ∑ i : Fin n, ENNReal.ofReal (Real.pi * r ^ 2) := by
          rw [tsum_fintype]; simp [volume_disk hr]
      _ = (n : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) := by simp
  have heq : volume (⋃ i : Fin n, disk r (x i) (y i)) =
      (n : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) := le_antisymm hhi hlo
  rw [heq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]

theorem coverage_eq {n : ℕ} (hn : 0 < n) {r W H : ℝ} {x y : Fin n → ℝ}
    (p : Packing r W H x y) :
    coveredFraction r W H x y = (n : ℝ) * Real.pi * r ^ 2 / (W * H) := by
  obtain ⟨hr, hx, hy, _⟩ := packing_iff.mp p
  have hW : 0 ≤ W := by linarith [hx ⟨0, hn⟩]
  have hH : 0 ≤ H := by linarith [hy ⟨0, hn⟩]
  unfold coveredFraction
  rw [volume_iUnion_disk p, volume_rect hW,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (mul_nonneg hW hH)]

theorem coverage_le_nine {r W H : ℝ} {x y : Fin 9 → ℝ} (p : Packing r W H x y) :
    coveredFraction r W H x y ≤ Real.pi / 4 := by
  rw [coverage_eq (by decide) p]
  have hb := optimalNine.1 r W H x y p
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have hmul := mul_le_mul_of_nonneg_left hb hpi
  linarith [show Real.pi * ((9 : ℝ) * r ^ 2 / (W * H)) = (9 : ℝ) * Real.pi * r ^ 2 / (W * H) by ring,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]

theorem coverage_le_ten {r W H : ℝ} {x y : Fin 10 → ℝ} (p : Packing r W H x y) :
    coveredFraction r W H x y ≤ Real.pi / 4 := by
  rw [coverage_eq (by decide) p]
  have hb := optimalTen.1 r W H x y p
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have hmul := mul_le_mul_of_nonneg_left hb hpi
  linarith [show Real.pi * ((10 : ℝ) * r ^ 2 / (W * H)) = (10 : ℝ) * Real.pi * r ^ 2 / (W * H) by ring,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]

/-! ### Deduction 2: Single-row attainment -/

/-- Horizontal centers `(2i + 1) * r` of a single row of `n` disks of radius `r`. -/
def rowX {n : ℕ} (r : ℝ) (i : Fin n) : ℝ := (2 * (i.val : ℝ) + 1) * r

/-- Constant vertical center `r` of a single row of `n` disks of radius `r`. -/
def rowY {n : ℕ} (r : ℝ) (_ : Fin n) : ℝ := r

theorem packing_row {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Packing r (2 * (n : ℝ) * r) (2 * r) (rowX (n := n) r) (rowY r) := by
  rw [packing_iff]
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro i
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
    have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    unfold rowX
    constructor <;> nlinarith
  · intro i
    unfold rowY
    constructor <;> linarith
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hdiff : (1 : ℝ) ≤ ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
        nlinarith
    unfold rowX rowY
    have hfac : ((2 * (i.val : ℝ) + 1) * r - (2 * (j.val : ℝ) + 1) * r) ^ 2 + (r - r) ^ 2 =
        (2 * r) ^ 2 * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by ring
    rw [hfac]
    nlinarith [sq_nonneg (2 * r)]

theorem row_ratio_eq {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (n : ℝ) * r ^ 2 / ((2 * (n : ℝ) * r) * (2 * r)) = 1 / 4 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr' : r ≠ 0 := hr.ne'
  field_simp
  ring

theorem row_coverage_eq {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    coveredFraction r (2 * (n : ℝ) * r) (2 * r) (rowX (n := n) r) (rowY r) = Real.pi / 4 := by
  rw [coverage_eq hn (packing_row hr)]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr' : r ≠ 0 := hr.ne'
  field_simp
  ring

theorem attains_by_row {n : ℕ} (hn : 0 < n) : Attains n :=
  ⟨1, 2 * (n : ℝ) * 1, 2 * 1, rowX 1, rowY 1, packing_row one_pos, row_ratio_eq hn one_pos⟩

theorem attains_row_nine {r : ℝ} (hr : 0 < r) :
    Packing r (18 * r) (2 * r) (rowX (n := 9) r) (rowY r) ∧
      (9 : ℝ) * r ^ 2 / ((18 * r) * (2 * r)) = 1 / 4 ∧
      coveredFraction r (18 * r) (2 * r) (rowX (n := 9) r) (rowY r) = Real.pi / 4 := by
  have h18 : (18 : ℝ) * r = 2 * ((9 : ℕ) : ℝ) * r := by norm_num
  rw [h18]
  exact ⟨packing_row hr, row_ratio_eq (by decide) hr, row_coverage_eq (by decide) hr⟩

theorem attains_row_ten {r : ℝ} (hr : 0 < r) :
    Packing r (20 * r) (2 * r) (rowX (n := 10) r) (rowY r) ∧
      (10 : ℝ) * r ^ 2 / ((20 * r) * (2 * r)) = 1 / 4 ∧
      coveredFraction r (20 * r) (2 * r) (rowX (n := 10) r) (rowY r) = Real.pi / 4 := by
  have h20 : (20 : ℝ) * r = 2 * ((10 : ℕ) : ℝ) * r := by norm_num
  rw [h20]
  exact ⟨packing_row hr, row_ratio_eq (by decide) hr, row_coverage_eq (by decide) hr⟩

/-! ### Deduction 3: Normalization and axis-swapping reduction to stability (Theorem 2) -/

/-- Swapping the `x` and `y` axes preserves `Packing`. -/
theorem packing_swap {n : ℕ} {r W H : ℝ} {x y : Fin n → ℝ} (p : Packing r W H x y) :
    Packing r H W y x := by
  refine ⟨p.radius, ?_, ?_⟩
  · intro i u v h
    have h' := p.inside i v u (by linarith)
    exact ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩
  · intro i j hij u v hi hj
    exact p.disjoint i j hij v u (by linarith) (by linarith)

/-- Normalize a disk packing to diameter units in `[0, W/(2r) - 1] × [0, H/(2r) - 1]`. -/
noncomputable def normBox {n : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}
    (p : Packing r W H x y) : Box n (W / (2 * r) - 1) (H / (2 * r) - 1) := by
  have h := packing_iff.mp p
  have hr : 0 < r := h.1
  have hd : 0 < 2 * r := by positivity
  refine
    { x := fun i => (x i - r) / (2 * r)
      y := fun i => (y i - r) / (2 * r)
      hx := fun i => ?_
      hy := fun i => ?_
      sep := fun i j hij => ?_ }
  · constructor
    · exact div_nonneg (sub_nonneg.mpr (h.2.1 i).1) hd.le
    · rw [le_sub_iff_add_le, div_add_one hd.ne', div_le_div_iff_of_pos_right hd]
      linarith [(h.2.1 i).2]
  · constructor
    · exact div_nonneg (sub_nonneg.mpr (h.2.2.1 i).1) hd.le
    · rw [le_sub_iff_add_le, div_add_one hd.ne', div_le_div_iff_of_pos_right hd]
      linarith [(h.2.2.1 i).2]
  · rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity), one_mul]
    exact h.2.2.2 i j hij

lemma norm_side_nonneg {n : ℕ} (hn : 0 < n) {r W H : ℝ} {x y : Fin n → ℝ}
    (p : Packing r W H x y) :
    0 ≤ W / (2 * r) - 1 ∧ 0 ≤ H / (2 * r) - 1 := by
  let b := normBox p
  exact ⟨(b.hx ⟨0, hn⟩).1.trans (b.hx ⟨0, hn⟩).2,
         (b.hy ⟨0, hn⟩).1.trans (b.hy ⟨0, hn⟩).2⟩

lemma norm_excess_eq {n : ℕ} {r W H : ℝ} (hr : 0 < r) :
    (1 + (W / (2 * r) - 1)) * (1 + (H / (2 * r) - 1)) - (n : ℝ) =
      W * H / (4 * r ^ 2) - (n : ℝ) := by
  have hr' : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- In diameter units, the sides `(W/(2r) - 1, H/(2r) - 1)` and translated-scaled centers
`((x i - r)/(2r), (y i - r)/(2r))` match `{0, …, m} × {0, …, k}` within `δ = WH/(4r^2) - n`. -/
def CloseDisks {n : ℕ} (r W H : ℝ) (x y : Fin n → ℝ) (m k : ℕ) : Prop :=
  let δ := W * H / (4 * r ^ 2) - (n : ℝ)
  |W / (2 * r) - 1 - (m : ℝ)| ≤ δ ∧ |H / (2 * r) - 1 - (k : ℝ)| ≤ δ ∧
    ∃ f : Fin n ≃ Fin (m + 1) × Fin (k + 1),
      ∀ i, |(x i - r) / (2 * r) - ((f i).1.val : ℝ)| ≤ δ ∧
           |(y i - r) / (2 * r) - ((f i).2.val : ℝ)| ≤ δ

/-- Matching an `(m+1) × (k+1)` grid within `δ` in diameter units, up to swapping axes. -/
def CloseUpToSwap {n : ℕ} (r W H : ℝ) (x y : Fin n → ℝ) (m k : ℕ) : Prop :=
  CloseDisks r W H x y m k ∨ CloseDisks r H W y x m k

private lemma closeDisks_of_close_normBox {n m k : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}
    (p : Packing r W H x y)
    (hc : Close (normBox p) m k ((1 + (W / (2 * r) - 1)) * (1 + (H / (2 * r) - 1)) - (n : ℝ))) :
    CloseDisks r W H x y m k := by
  have hδ := norm_excess_eq (n := n) (W := W) (H := H) p.radius
  rw [hδ] at hc
  exact hc

theorem packing_stable_nine {r W H : ℝ} {x y : Fin 9 → ℝ}
    (p : Packing r W H x y) (hδ : W * H / (4 * r ^ 2) - 9 < 1 / 20000) :
    CloseUpToSwap r W H x y 0 8 ∨ CloseUpToSwap r W H x y 2 2 := by
  have hd : 0 < 2 * r := by linarith [p.radius]
  have ⟨ha, hb⟩ := norm_side_nonneg (by decide) p
  rcases le_total W H with hWH | hHW
  · have hab : W / (2 * r) - 1 ≤ H / (2 * r) - 1 :=
      sub_le_sub_right (div_le_div_of_nonneg_right hWH hd.le) 1
    have he : (1 + (W / (2 * r) - 1)) * (1 + (H / (2 * r) - 1)) < 9.00005 := by
      have h := norm_excess_eq (n := 9) (W := W) (H := H) p.radius
      norm_num at h ⊢
      linarith
    rcases stableNine (normBox p) ha hab he with h08 | h22
    · exact .inl (.inl (closeDisks_of_close_normBox p (by simpa using h08)))
    · exact .inr (.inl (closeDisks_of_close_normBox p (by simpa using h22)))
  · have hba : H / (2 * r) - 1 ≤ W / (2 * r) - 1 :=
      sub_le_sub_right (div_le_div_of_nonneg_right hHW hd.le) 1
    have he : (1 + (H / (2 * r) - 1)) * (1 + (W / (2 * r) - 1)) < 9.00005 := by
      have h := norm_excess_eq (n := 9) (W := H) (H := W) p.radius
      rw [mul_comm H W] at h
      norm_num at h ⊢
      linarith
    rcases stableNine (normBox (packing_swap p)) hb hba he with h08 | h22
    · exact .inl (.inr (closeDisks_of_close_normBox (packing_swap p) (by simpa using h08)))
    · exact .inr (.inr (closeDisks_of_close_normBox (packing_swap p) (by simpa using h22)))

theorem packing_stable_ten {r W H : ℝ} {x y : Fin 10 → ℝ}
    (p : Packing r W H x y) (hδ : W * H / (4 * r ^ 2) - 10 < 1 / 20000) :
    CloseUpToSwap r W H x y 0 9 ∨ CloseUpToSwap r W H x y 1 4 := by
  have hd : 0 < 2 * r := by linarith [p.radius]
  have ⟨ha, hb⟩ := norm_side_nonneg (by decide) p
  rcases le_total W H with hWH | hHW
  · have hab : W / (2 * r) - 1 ≤ H / (2 * r) - 1 :=
      sub_le_sub_right (div_le_div_of_nonneg_right hWH hd.le) 1
    have he : (1 + (W / (2 * r) - 1)) * (1 + (H / (2 * r) - 1)) < 10.00005 := by
      have h := norm_excess_eq (n := 10) (W := W) (H := H) p.radius
      norm_num at h ⊢
      linarith
    rcases stableTen (normBox p) ha hab he with h09 | h14
    · exact .inl (.inl (closeDisks_of_close_normBox p (by simpa using h09)))
    · exact .inr (.inl (closeDisks_of_close_normBox p (by simpa using h14)))
  · have hba : H / (2 * r) - 1 ≤ W / (2 * r) - 1 :=
      sub_le_sub_right (div_le_div_of_nonneg_right hHW hd.le) 1
    have he : (1 + (H / (2 * r) - 1)) * (1 + (W / (2 * r) - 1)) < 10.00005 := by
      have h := norm_excess_eq (n := 10) (W := H) (H := W) p.radius
      rw [mul_comm H W] at h
      norm_num at h ⊢
      linarith
    rcases stableTen (normBox (packing_swap p)) hb hba he with h09 | h14
    · exact .inl (.inr (closeDisks_of_close_normBox (packing_swap p) (by simpa using h09)))
    · exact .inr (.inr (closeDisks_of_close_normBox (packing_swap p) (by simpa using h14)))

/-! ### Deduction 4: Equality classification at `W * H = 4 * n * r^2` (`δ = 0`) -/

/-- Exact `(m+1) × (k+1)` grid of disks of radius `r` in a `W × H` rectangle, up to labeling. -/
def ExactGrid {n : ℕ} (r W H : ℝ) (x y : Fin n → ℝ) (m k : ℕ) : Prop :=
  W = 2 * ((m : ℝ) + 1) * r ∧ H = 2 * ((k : ℝ) + 1) * r ∧
    ∃ f : Fin n ≃ Fin (m + 1) × Fin (k + 1),
      ∀ i, x i = (2 * ((f i).1.val : ℝ) + 1) * r ∧
           y i = (2 * ((f i).2.val : ℝ) + 1) * r

/-- Exact `(m+1) × (k+1)` grid up to labeling and swapping axes. -/
def ExactGridUpToSwap {n : ℕ} (r W H : ℝ) (x y : Fin n → ℝ) (m k : ℕ) : Prop :=
  ExactGrid r W H x y m k ∨ ExactGrid r H W y x m k

private lemma exactGrid_of_closeDisks {n m k : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}
    (hr : 0 < r) (heq : W * H = 4 * (n : ℝ) * r ^ 2)
    (hc : CloseDisks r W H x y m k) : ExactGrid r W H x y m k := by
  have hr' : r ≠ 0 := hr.ne'
  have hδ0 : W * H / (4 * r ^ 2) - (n : ℝ) = 0 := by
    rw [heq]
    field_simp
    ring
  rcases hc with ⟨hW, hH, f, hf⟩
  rw [hδ0] at hW hH
  have hW' : W / (2 * r) - 1 - (m : ℝ) = 0 := abs_nonpos_iff.mp hW
  have hH' : H / (2 * r) - 1 - (k : ℝ) = 0 := abs_nonpos_iff.mp hH
  refine ⟨?_, ?_, f, fun i => ?_⟩
  · have : W / (2 * r) = (m : ℝ) + 1 := by linarith
    calc W = W / (2 * r) * (2 * r) := by field_simp
      _ = 2 * ((m : ℝ) + 1) * r := by rw [this]; ring
  · have : H / (2 * r) = (k : ℝ) + 1 := by linarith
    calc H = H / (2 * r) * (2 * r) := by field_simp
      _ = 2 * ((k : ℝ) + 1) * r := by rw [this]; ring
  · have ⟨hxi, hyi⟩ := hf i
    rw [hδ0] at hxi hyi
    have hxi' : (x i - r) / (2 * r) - ((f i).1.val : ℝ) = 0 := abs_nonpos_iff.mp hxi
    have hyi' : (y i - r) / (2 * r) - ((f i).2.val : ℝ) = 0 := abs_nonpos_iff.mp hyi
    constructor
    · have : (x i - r) / (2 * r) = ((f i).1.val : ℝ) := by linarith
      have : x i - r = ((f i).1.val : ℝ) * (2 * r) := by
        calc x i - r = (x i - r) / (2 * r) * (2 * r) := by field_simp
          _ = ((f i).1.val : ℝ) * (2 * r) := by rw [this]
      linarith
    · have : (y i - r) / (2 * r) = ((f i).2.val : ℝ) := by linarith
      have : y i - r = ((f i).2.val : ℝ) * (2 * r) := by
        calc y i - r = (y i - r) / (2 * r) * (2 * r) := by field_simp
          _ = ((f i).2.val : ℝ) * (2 * r) := by rw [this]
      linarith

private lemma exactGridUpToSwap_of_closeUpToSwap {n m k : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}
    (hr : 0 < r) (heq : W * H = 4 * (n : ℝ) * r ^ 2)
    (hc : CloseUpToSwap r W H x y m k) : ExactGridUpToSwap r W H x y m k := by
  rcases hc with h | h
  · exact .inl (exactGrid_of_closeDisks hr heq h)
  · exact .inr (exactGrid_of_closeDisks hr (by rw [mul_comm]; exact heq) h)

private lemma exactGrid_square_symm {n m : ℕ} {r W H : ℝ} {x y : Fin n → ℝ}
    (h : ExactGrid r H W y x m m) : ExactGrid r W H x y m m := by
  rcases h with ⟨hH, hW, f, hf⟩
  refine ⟨hW, hH, f.trans (Equiv.prodComm _ _), fun i => ?_⟩
  exact ⟨(hf i).2, (hf i).1⟩

theorem equality_nine {r W H : ℝ} {x y : Fin 9 → ℝ}
    (p : Packing r W H x y) (heq : W * H = 36 * r ^ 2) :
    ExactGridUpToSwap r W H x y 0 8 ∨ ExactGrid r W H x y 2 2 := by
  have hr' : r ≠ 0 := p.radius.ne'
  have hδ : W * H / (4 * r ^ 2) - 9 < 1 / 20000 := by
    rw [heq]
    have : 36 * r ^ 2 / (4 * r ^ 2) = 9 := by field_simp; ring
    linarith
  have heq' : W * H = 4 * ((9 : ℕ) : ℝ) * r ^ 2 := by norm_num; exact heq
  rcases packing_stable_nine p hδ with h08 | h22
  · exact .inl (exactGridUpToSwap_of_closeUpToSwap p.radius heq' h08)
  · rcases exactGridUpToSwap_of_closeUpToSwap p.radius heq' h22 with h | h
    · exact .inr h
    · exact .inr (exactGrid_square_symm h)

theorem equality_ten {r W H : ℝ} {x y : Fin 10 → ℝ}
    (p : Packing r W H x y) (heq : W * H = 40 * r ^ 2) :
    ExactGridUpToSwap r W H x y 0 9 ∨ ExactGridUpToSwap r W H x y 1 4 := by
  have hr' : r ≠ 0 := p.radius.ne'
  have hδ : W * H / (4 * r ^ 2) - 10 < 1 / 20000 := by
    rw [heq]
    have : 40 * r ^ 2 / (4 * r ^ 2) = 10 := by field_simp; ring
    linarith
  have heq' : W * H = 4 * ((10 : ℕ) : ℝ) * r ^ 2 := by norm_num; exact heq
  rcases packing_stable_ten p hδ with h09 | h14
  · exact .inl (exactGridUpToSwap_of_closeUpToSwap p.radius heq' h09)
  · exact .inr (exactGridUpToSwap_of_closeUpToSwap p.radius heq' h14)

private lemma area_eq_of_coverage_eq {n : ℕ} (hn : 0 < n) {r W H : ℝ} {x y : Fin n → ℝ}
    (p : Packing r W H x y) (hcov : coveredFraction r W H x y = Real.pi / 4) :
    W * H = 4 * (n : ℝ) * r ^ 2 := by
  rw [coverage_eq hn p] at hcov
  obtain ⟨hr, hx, hy, _⟩ := packing_iff.mp p
  have hW : 0 < W := by linarith [hx ⟨0, hn⟩]
  have hH : 0 < H := by linarith [hy ⟨0, hn⟩]
  have hWH : W * H ≠ 0 := (mul_pos hW hH).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (n : ℝ) * Real.pi * r ^ 2 * 4 = Real.pi * (W * H) := by
    have := (div_eq_div_iff hWH (by norm_num : (4 : ℝ) ≠ 0)).mp hcov
    linarith
  have h2 : Real.pi * (W * H - 4 * (n : ℝ) * r ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hpi
  · linarith

theorem equality_of_coverage_nine {r W H : ℝ} {x y : Fin 9 → ℝ}
    (p : Packing r W H x y) (hcov : coveredFraction r W H x y = Real.pi / 4) :
    ExactGridUpToSwap r W H x y 0 8 ∨ ExactGrid r W H x y 2 2 :=
  equality_nine p (by have h := area_eq_of_coverage_eq (by decide) p hcov; norm_num at h; exact h)

theorem equality_of_coverage_ten {r W H : ℝ} {x y : Fin 10 → ℝ}
    (p : Packing r W H x y) (hcov : coveredFraction r W H x y = Real.pi / 4) :
    ExactGridUpToSwap r W H x y 0 9 ∨ ExactGridUpToSwap r W H x y 1 4 :=
  equality_ten p (by have h := area_eq_of_coverage_eq (by decide) p hcov; norm_num at h; exact h)

/-! ### Bonus (paper.tex:32): General-`r` scaling of all explicit constructions -/

/-- Positive uniform scaling preserves `Packing`. -/
theorem packing_scale {n : ℕ} {r W H s : ℝ} {x y : Fin n → ℝ}
    (hs : 0 < s) (p : Packing r W H x y) :
    Packing (s * r) (s * W) (s * H) (fun i => s * x i) (fun i => s * y i) := by
  obtain ⟨hr, hx, hy, hsep⟩ := packing_iff.mp p
  rw [packing_iff]
  refine ⟨mul_pos hs hr, ?_, ?_, ?_⟩
  · intro i
    have ⟨h1, h2⟩ := hx i
    constructor <;> nlinarith
  · intro i
    have ⟨h1, h2⟩ := hy i
    constructor <;> nlinarith
  · intro i j hij
    have h := hsep i j hij
    have hL : (2 * (s * r)) ^ 2 = s ^ 2 * (2 * r) ^ 2 := by ring
    have hR : (s * x i - s * x j) ^ 2 + (s * y i - s * y j) ^ 2 =
        s ^ 2 * ((x i - x j) ^ 2 + (y i - y j) ^ 2) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg s)

/-- General-`r` `3 × 3` square-grid packing of 9 disks in a `6r × 6r` rectangle (paper.tex:32). -/
theorem attains_grid_nine {r : ℝ} (hr : 0 < r) :
    Packing r (6 * r) (6 * r)
        (fun i => r * (gridX (n := 9) 3 i : ℝ)) (fun i => r * (gridY (n := 9) 3 i : ℝ)) ∧
      (6 * r) * (6 * r) = 36 * r ^ 2 ∧
      (9 : ℝ) * r ^ 2 / ((6 * r) * (6 * r)) = 1 / 4 ∧
      coveredFraction r (6 * r) (6 * r)
        (fun i => r * (gridX (n := 9) 3 i : ℝ)) (fun i => r * (gridY (n := 9) 3 i : ℝ)) =
        Real.pi / 4 := by
  have htest : Test 9 1 6 6 (gridX 3) (gridY 3) := by unfold Test; decide
  have hbase : Packing (n := 9) (1 : ℝ) (6 : ℝ) (6 : ℝ)
      (fun i => (gridX (n := 9) 3 i : ℝ)) (fun i => (gridY (n := 9) 3 i : ℝ)) := by
    simpa using realize 1 6 6 (gridX (n := 9) 3) (gridY (n := 9) 3) htest
  have hp : Packing r (6 * r) (6 * r)
      (fun i => r * (gridX (n := 9) 3 i : ℝ)) (fun i => r * (gridY (n := 9) 3 i : ℝ)) := by
    simpa [mul_comm r 6] using packing_scale hr hbase
  have hr' : r ≠ 0 := hr.ne'
  refine ⟨hp, by ring, by field_simp; ring, ?_⟩
  rw [coverage_eq (by decide) hp]
  field_simp
  ring

/-- General-`r` `2 × 5` grid packing of 10 disks in a `4r × 10r` rectangle (paper.tex:32). -/
theorem attains_grid_ten {r : ℝ} (hr : 0 < r) :
    Packing r (4 * r) (10 * r)
        (fun i => r * (gridX (n := 10) 2 i : ℝ)) (fun i => r * (gridY (n := 10) 2 i : ℝ)) ∧
      (4 * r) * (10 * r) = 40 * r ^ 2 ∧
      (10 : ℝ) * r ^ 2 / ((4 * r) * (10 * r)) = 1 / 4 ∧
      coveredFraction r (4 * r) (10 * r)
        (fun i => r * (gridX (n := 10) 2 i : ℝ)) (fun i => r * (gridY (n := 10) 2 i : ℝ)) =
        Real.pi / 4 := by
  have htest : Test 10 1 4 10 (gridX 2) (gridY 2) := by unfold Test; decide
  have hbase : Packing (n := 10) (1 : ℝ) (4 : ℝ) (10 : ℝ)
      (fun i => (gridX (n := 10) 2 i : ℝ)) (fun i => (gridY (n := 10) 2 i : ℝ)) := by
    simpa using realize 1 4 10 (gridX (n := 10) 2) (gridY (n := 10) 2) htest
  have hp : Packing r (4 * r) (10 * r)
      (fun i => r * (gridX (n := 10) 2 i : ℝ)) (fun i => r * (gridY (n := 10) 2 i : ℝ)) := by
    simpa [mul_comm r 4, mul_comm r 10] using packing_scale hr hbase
  have hr' : r ≠ 0 := hr.ne'
  refine ⟨hp, by ring, by field_simp, ?_⟩
  rw [coverage_eq (by decide) hp]
  field_simp
  ring

/-- General-`r` staggered `4-3-4` packing of 11 disks in an `8r × 5.48r` rectangle of area
`43.84 r^2 < 44 r^2` and covered fraction strictly exceeding `π / 4` (paper.tex:32). -/
theorem eleven_general_r {r : ℝ} (hr : 0 < r) :
    Packing r (8 * r) (5.48 * r)
        (fun i => (r / 100) * (staggerX i : ℝ)) (fun i => (r / 100) * (staggerY i : ℝ)) ∧
      (8 * r) * (5.48 * r) = 43.84 * r ^ 2 ∧
      (8 * r) * (5.48 * r) < 44 * r ^ 2 ∧
      Real.pi / 4 < coveredFraction r (8 * r) (5.48 * r)
        (fun i => (r / 100) * (staggerX i : ℝ)) (fun i => (r / 100) * (staggerY i : ℝ)) := by
  have htest : Test 11 100 800 548 staggerX staggerY := by unfold Test; decide
  have hbase : Packing (n := 11) (100 : ℝ) (800 : ℝ) (548 : ℝ)
      (fun i => (staggerX i : ℝ)) (fun i => (staggerY i : ℝ)) := by
    simpa using realize 100 800 548 staggerX staggerY htest
  have hs : 0 < r / 100 := by positivity
  have hsc := packing_scale hs hbase
  have h1 : r / 100 * 100 = r := by ring
  have h2 : r / 100 * 800 = 8 * r := by ring
  have h3 : r / 100 * 548 = 5.48 * r := by ring
  rw [h1, h2, h3] at hsc
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr' : r ≠ 0 := hr.ne'
  refine ⟨hsc, by ring, by nlinarith, ?_⟩
  rw [coverage_eq (by decide) hsc]
  have hval : ((11 : ℕ) : ℝ) * Real.pi * r ^ 2 / ((8 * r) * (5.48 * r)) = (11 / 43.84) * Real.pi := by
    push_cast
    field_simp
    ring
  rw [hval]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-! ### Axiom checks -/

/-- info: 'Rectangle.Deductions.volume_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.volume_disk

/-- info: 'Rectangle.Deductions.volume_openDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.volume_openDisk

/-- info: 'Rectangle.Deductions.volume_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.volume_rect

/-- info: 'Rectangle.Deductions.packing_disks_subset_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.packing_disks_subset_rect

/-- info: 'Rectangle.Deductions.volume_iUnion_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.volume_iUnion_disk

/-- info: 'Rectangle.Deductions.coverage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.coverage_eq

/-- info: 'Rectangle.Deductions.coverage_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.coverage_le_nine

/-- info: 'Rectangle.Deductions.coverage_le_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.coverage_le_ten

/-- info: 'Rectangle.Deductions.packing_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.packing_row

/-- info: 'Rectangle.Deductions.row_ratio_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.row_ratio_eq

/-- info: 'Rectangle.Deductions.row_coverage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.row_coverage_eq

/-- info: 'Rectangle.Deductions.attains_by_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.attains_by_row

/-- info: 'Rectangle.Deductions.attains_row_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.attains_row_nine

/-- info: 'Rectangle.Deductions.attains_row_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.attains_row_ten

/-- info: 'Rectangle.Deductions.packing_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.packing_swap

/-- info: 'Rectangle.Deductions.norm_side_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.norm_side_nonneg

/-- info: 'Rectangle.Deductions.norm_excess_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.norm_excess_eq

/-- info: 'Rectangle.Deductions.packing_stable_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.packing_stable_nine

/-- info: 'Rectangle.Deductions.packing_stable_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.packing_stable_ten

/-- info: 'Rectangle.Deductions.equality_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.equality_nine

/-- info: 'Rectangle.Deductions.equality_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.equality_ten

/-- info: 'Rectangle.Deductions.equality_of_coverage_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.equality_of_coverage_nine

/-- info: 'Rectangle.Deductions.equality_of_coverage_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.equality_of_coverage_ten

/-- info: 'Rectangle.Deductions.packing_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.packing_scale

/-- info: 'Rectangle.Deductions.attains_grid_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.attains_grid_nine

/-- info: 'Rectangle.Deductions.attains_grid_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.attains_grid_ten

/-- info: 'Rectangle.Deductions.eleven_general_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.eleven_general_r

/-- info: 'Rectangle.Deductions.normBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rectangle.Deductions.normBox

end Rectangle.Deductions
