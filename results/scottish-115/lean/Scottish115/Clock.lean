import Scottish115.Period
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The continuous piecewise linear delay and its comparison speed. -/

noncomputable section
open Set
namespace Scottish115

def slope (P c : ℝ) := 1 - 8*c/P
def speed (P c : ℝ) := (slope P c)⁻¹
def clamp (a s : ℝ) := max (-1) (min 1 (s/a))
def clock (P c a s : ℝ) := slope P c * s + 4*c*clamp a s

variable {P c a s t : ℝ}

theorem slope_period (hP : 32 < P) (c : ℝ) : slope P c * P = P - 8*c := by
  have hp : P ≠ 0 := by linarith
  unfold slope
  field_simp

theorem slope_bounds (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1) :
    3/4 ≤ slope P c ∧ slope P c ≤ 1 := by
  have hp : 0 < P := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith [slope_period hP c, hc.2]
  · apply le_of_mul_le_mul_right _ hp
    linarith [slope_period hP c, hc.1]

theorem slope_pos (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1) : 0 < slope P c := by
  linarith [(slope_bounds hP hc).1]

theorem slope_speed (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1) : slope P c * speed P c = 1 :=
  mul_inv_cancel₀ (slope_pos hP hc).ne'

theorem speed_bounds (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1) :
    1 ≤ speed P c ∧ speed P c ≤ 4/3 := by
  have he := slope_speed hP hc
  obtain ⟨hl, hu⟩ := slope_bounds hP hc
  constructor <;> apply le_of_mul_le_mul_left _ (slope_pos hP hc) <;> linarith

theorem speed_slip (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1) :
    |speed P c - 1| ≤ 8/(P-8) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (speed_bounds hP hc).1), le_div_iff₀ (by linarith : 0 < P-8)]
  have h := congrArg (fun x => x * speed P c) (slope_period hP c)
  rw [mul_right_comm, slope_speed hP hc] at h
  have hu := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ speed P c by
    linarith [(speed_bounds hP hc).1])
  linarith

theorem clamp_hi (ha : 0 < a) (hs : a ≤ s) : clamp a s = 1 := by
  rw [clamp, min_eq_left ((one_le_div ha).mpr hs), max_eq_right (by norm_num)]

theorem clamp_lo (ha : 0 < a) (hs : s ≤ -a) : clamp a s = -1 := by
  unfold clamp
  exact max_eq_left (min_le_of_right_le ((div_le_iff₀ ha).mpr (by linarith)))

theorem clock_increasing (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    StrictMono (clock P c a) := by
  intro s t h
  refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (slope_pos hP hc)) ?_
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right h.le ha.le)))
    (by linarith [hc.1])

theorem clock_neg (P c a s : ℝ) : clock P c a (-s) = -clock P c a s := by
  have h : clamp a (-s) = -clamp a s := by
    simp only [clamp, neg_div, max_def, min_def]
    split_ifs <;> linarith
  rw [clock, h, clock]
  ring

theorem clock_zero (P c a : ℝ) : clock P c a 0 = 0 := by simp [clock, clamp]

theorem clock_end (hP : 32 < P) (c : ℝ) (ha : 0 < a) (ha' : a < 1/4) :
    clock P c a (P/2) = clock P c a (-(P/2)) + P := by
  rw [clock_neg, clock, clamp_hi ha (by linarith : a ≤ P/2)]
  linarith [slope_period hP c]

theorem clock_continuous (P c a : ℝ) : Continuous (clock P c a) := by
  unfold clock clamp
  fun_prop

/-- On the core, time two still falls inside the chosen narrow interval. -/
theorem clock_core (hP : 32 < P) (ha : 0 < a) {t : ℝ} (ht : |t| ≤ 2) :
    ∃ u ∈ Icc (-a) a, clock P 1 a u = t := by
  have h : 4 ≤ clock P 1 a a := by
    rw [clock, clamp_hi ha le_rfl]
    linarith [mul_pos (slope_pos hP (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)) ha]
  apply intermediate_value_Icc (neg_le_self ha.le) (clock_continuous P 1 a).continuousOn
  rw [clock_neg]
  exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩

/-- A unit step after conjugation agrees with the fast step modulo the period,
or else the start and both destinations have representatives in [-2,2]. -/
private theorem forward (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (ha' : a < 1/4) (hs : Window P s) :
    ∃ t, Window P t ∧ Modulo P (clock P c a t) (clock P c a s + 1) ∧
      (Modulo P t (s + speed P c) ∨
        (|s| ≤ 2 ∧ |t| ≤ 2 ∧ |s + speed P c| ≤ 2)) := by
  obtain ⟨hl, hu⟩ := speed_bounds hP hc
  have h₁ := hs.1
  have h₂ := hs.2
  have he := slope_speed hP hc
  by_cases wrap : P/2 < s + speed P c
  · have ht : s + speed P c - P ≤ -a := by linarith
    refine ⟨s + speed P c - P, ⟨by linarith, by linarith⟩, ⟨-1, ?_⟩,
      Or.inl ⟨-1, by push_cast; linarith⟩⟩
    rw [clock, clock, clamp_lo ha ht, clamp_hi ha (by linarith : a ≤ s)]
    push_cast
    linarith [slope_period hP c]
  have hw : Window P (s + speed P c) := ⟨by linarith, le_of_not_gt wrap⟩
  by_cases right : a ≤ s
  · refine ⟨_, hw, ?_, Or.inl (Modulo.refl _ _)⟩
    rw [clock, clock, clamp_hi ha right, clamp_hi ha (by linarith : a ≤ s + speed P c),
      show slope P c * (s + speed P c) = slope P c * s + 1 by rw [mul_add, he]]
    exact ⟨0, by simp; ring⟩
  by_cases left : s + speed P c ≤ -a
  · refine ⟨_, hw, ?_, Or.inl (Modulo.refl _ _)⟩
    rw [clock, clock, clamp_lo ha left, clamp_lo ha (by linarith : s ≤ -a),
      show slope P c * (s + speed P c) = slope P c * s + 1 by rw [mul_add, he]]
    exact ⟨0, by simp; ring⟩
  have hmono : clamp a s ≤ clamp a (s + speed P c) :=
    max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) ha.le))
  have ht : clock P c a s + 1 ≤ clock P c a (s + speed P c) := by
    rw [clock, clock, mul_add, he]
    linarith [mul_le_mul_of_nonneg_left hmono (show 0 ≤ 4*c by linarith [hc.1])]
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht₃⟩ := intermediate_value_Icc
    (show s ≤ s + speed P c by linarith) (clock_continuous P c a).continuousOn
    (show clock P c a s + 1 ∈ Icc _ _ from ⟨by linarith, ht⟩)
  refine ⟨t, ⟨by linarith, by linarith⟩, ⟨0, by simpa using ht₃⟩, Or.inr ?_⟩
  simp only [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem clock_step (hP : 32 < P) (hc : c ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (ha' : a < 1/4) (hs : Window P s) (b : Bool) :
    ∃ t, Window P t ∧ Modulo P (clock P c a t) (clock P c a s + sign b) ∧
      (Modulo P t (s + sign b * speed P c) ∨
        (|s| ≤ 2 ∧ |t| ≤ 2 ∧ |s + sign b * speed P c| ≤ 2)) := by
  cases b with
  | true => simpa [sign] using forward hP hc ha ha' hs
  | false =>
    obtain ⟨t, ht, hm, h⟩ := forward hP hc ha ha' hs.neg
    refine ⟨-t, ht.neg, ?_, ?_⟩
    · rw [clock_neg, show clock P c a s + sign false = -(clock P c a (-s) + 1) by
        rw [clock_neg]; simp [sign, add_comm]]
      exact hm.neg
    · rw [show s + sign false * speed P c = -(-s + speed P c) by simp [sign, add_comm]]
      rcases h with he | hc'
      · exact Or.inl he.neg
      · exact Or.inr (by simpa only [abs_neg] using hc')

end Scottish115
