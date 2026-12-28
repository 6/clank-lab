import Reduction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rounding the two-sided exponential down to a finite mesh.
The mode is m, the decay rates to the right and left are γ and κ. -/
namespace Traffic.V2.Offsets
noncomputable section
open Finset Real

variable {γ κ m x y ν δ : ℝ} {K i n : ℕ}

/-- Continuous CDF before rounding or clipping. -/
def cdf (γ κ m x : ℝ) : ℝ :=
  if x < m then γ / (γ + κ) * exp (κ * (x - m))
  else 1 - κ / (γ + κ) * exp (γ * (m - x))

theorem cdf_right (h : m ≤ x) :
    cdf γ κ m x = 1 - κ / (γ + κ) * exp (γ * (m - x)) :=
  ite_eq_right h.not_gt

theorem cdf_mode (hγ : 0 < γ) (hκ : 0 < κ) :
    cdf γ κ m m = γ / (γ + κ) := by
  rw [cdf_right le_rfl, sub_self, mul_zero, exp_zero, mul_one]
  have : 0 < γ + κ := by positivity
  field_simp
  ring

theorem cdf_left (hγ : 0 < γ) (hκ : 0 < κ) (h : x ≤ m) :
    cdf γ κ m x = γ / (γ + κ) * exp (κ * (x - m)) := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [cdf_mode hγ hκ, sub_self, mul_zero, exp_zero, mul_one]
  · exact ite_eq_left hlt

private theorem exp_diff {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    0 ≤ exp b - exp a ∧ exp b - exp a ≤ b - a := by
  refine ⟨sub_nonneg.mpr (exp_le_exp.mpr hab), ?_⟩
  calc
    _ = exp b * (1 - exp (a - b)) := by
      rw [mul_sub, mul_one, ← exp_add, show b + (a - b) = a by ring]
    _ ≤ exp b * (b - a) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos b).le
      linarith [add_one_le_exp (a - b)]
    _ ≤ b - a := mul_le_of_le_one_left (sub_nonneg.mpr hab) (exp_le_one_iff.mpr hb)

private theorem cdf_diff_left (hγ : 0 < γ) (hκ : 0 < κ) (h : x ≤ y) (hy : y ≤ m) :
    0 ≤ cdf γ κ m y - cdf γ κ m x ∧
    cdf γ κ m y - cdf γ κ m x ≤ γ * (y - x) := by
  rw [cdf_left hγ hκ hy, cdf_left hγ hκ (h.trans hy), ← mul_sub]
  obtain ⟨hl, hu⟩ := exp_diff (mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl m)) hκ.le)
    (mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr hy))
  have hp : 0 < γ + κ := by positivity
  refine ⟨mul_nonneg (by positivity) hl, ?_⟩
  calc
    _ ≤ γ / (γ + κ) * (κ * (y - m) - κ * (x - m)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = κ / (γ + κ) * (γ * (y - x)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hγ.le (sub_nonneg.mpr h))
      ((div_le_one hp).mpr (by linarith))

private theorem cdf_diff_right (hγ : 0 < γ) (hκ : 0 < κ) (h : x ≤ y) (hx : m ≤ x) :
    0 ≤ cdf γ κ m y - cdf γ κ m x ∧
    cdf γ κ m y - cdf γ κ m x ≤ γ * (y - x) := by
  rw [cdf_right (hx.trans h), cdf_right hx, sub_sub_sub_cancel_left, ← mul_sub]
  obtain ⟨hl, hu⟩ := exp_diff (mul_le_mul_of_nonneg_left (sub_le_sub (le_refl m) h) hγ.le)
    (mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr hx))
  have hp : 0 < γ + κ := by positivity
  refine ⟨mul_nonneg (by positivity) hl, ?_⟩
  calc
    _ ≤ κ / (γ + κ) * (γ * (m - x) - γ * (m - y)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = κ / (γ + κ) * (γ * (y - x)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hγ.le (sub_nonneg.mpr h))
      ((div_le_one hp).mpr (by linarith))

theorem cdf_diff (hγ : 0 < γ) (hκ : 0 < κ) (h : x ≤ y) :
    0 ≤ cdf γ κ m y - cdf γ κ m x ∧
    cdf γ κ m y - cdf γ κ m x ≤ γ * (y - x) := by
  rcases le_total y m with hy | hy
  · exact cdf_diff_left hγ hκ h hy
  rcases le_total m x with hx | hx
  · exact cdf_diff_right hγ hκ h hx
  obtain ⟨hl, hu⟩ := cdf_diff_left hγ hκ hx le_rfl
  obtain ⟨hr, hv⟩ := cdf_diff_right hγ hκ hy le_rfl
  constructor <;> linarith

theorem cdf_mono (hγ : 0 < γ) (hκ : 0 < κ) : Monotone (cdf γ κ m) :=
  fun _ _ h => sub_nonneg.mp (cdf_diff hγ hκ h).1

theorem cdf_nonneg (hγ : 0 < γ) (hκ : 0 < κ) : 0 ≤ cdf γ κ m x := by
  rcases le_total x m with h | h
  · rw [cdf_left hγ hκ h]
    positivity
  · refine le_trans ?_ (cdf_mono hγ hκ (m := m) h)
    rw [cdf_mode hγ hκ]
    positivity

theorem cdf_le_one (hγ : 0 < γ) (hκ : 0 < κ) : cdf γ κ m x ≤ 1 := by
  rcases le_total m x with h | h
  · rw [cdf_right h]
    exact sub_le_self _ (by positivity)
  · refine le_trans (cdf_mono hγ hκ (m := m) h) ?_
    rw [cdf_mode hγ hκ]
    exact (div_le_one (by positivity : 0 < γ + κ)).mpr (by linarith)

/-! The point at index i is (i-K)ν. Each interior bin starts at its point
and ends at the next point. The extreme bins extend to infinity. -/

def S (K : ℕ) : Finset ℕ := range (2 * K + 1)

def point (ν : ℝ) (K i : ℕ) : ℝ := ((i : ℝ) - K) * ν

theorem point_lattice (ν : ℝ) (K i : ℕ) :
    point ν K i = ((i : ℤ) - K : ℤ) * ν := by
  simp [point]

theorem point_zero : point ν K 0 = -(K * ν) := by simp [point]

theorem point_last : point ν K (2 * K) = K * ν := by
  simp only [point, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem point_succ : point ν K (i + 1) = point ν K i + ν := by
  simp only [point, Nat.cast_add, Nat.cast_one]
  ring

theorem point_strictMono (hν : 0 < ν) : StrictMono (point ν K) := by
  intro i j hij
  have h : (i : ℝ) < j := Nat.cast_lt.mpr hij
  unfold point
  apply mul_lt_mul_of_pos_right _ hν
  linarith

theorem point_mem (hν : 0 < ν) (hi : i ∈ S K) :
    -(K * ν) ≤ point ν K i ∧ point ν K i ≤ K * ν := by
  have h : i < 2 * K + 1 := mem_range.mp hi
  rw [← point_zero, ← point_last]
  exact ⟨(point_strictMono hν).monotone (Nat.zero_le _),
    (point_strictMono hν).monotone (Nat.le_of_lt_succ h)⟩

def cut (γ κ m ν : ℝ) (K i : ℕ) : ℝ :=
  if i = 0 then 0 else if 2 * K < i then 1 else cdf γ κ m (point ν K i)

def mass (γ κ m ν : ℝ) (K i : ℕ) : ℝ :=
  cut γ κ m ν K (i + 1) - cut γ κ m ν K i

theorem cut_zero : cut γ κ m ν K 0 = 0 := by simp [cut]

theorem cut_end (h : 2 * K < i) : cut γ κ m ν K i = 1 := by
  simp [cut, show i ≠ 0 by omega, h]

theorem cut_eq (hi : 0 < i) (hi' : i ≤ 2 * K) :
    cut γ κ m ν K i = cdf γ κ m (point ν K i) := by
  simp [cut, hi.ne', hi'.not_gt]

theorem mass_nonneg (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hi : i ∈ S K) :
    0 ≤ mass γ κ m ν K i := by
  have hi' : i < 2 * K + 1 := mem_range.mp hi
  unfold mass
  apply sub_nonneg.mpr
  by_cases hl : i = 0
  · rw [hl, cut_zero]
    by_cases hr : 2 * K < 0 + 1
    · rw [cut_end hr]
      exact zero_le_one
    · rw [cut_eq (by omega) (by omega)]
      exact cdf_nonneg hγ hκ
  rw [cut_eq (by omega : 0 < i) (by omega)]
  by_cases hr : 2 * K < i + 1
  · rw [cut_end hr]
    exact cdf_le_one hγ hκ
  rw [cut_eq (by omega) (by omega)]
  exact cdf_mono hγ hκ (point_strictMono hν (Nat.lt_succ_self _)).le

/-- The first bin also takes everything rounded below the lower endpoint. -/
theorem mass_first (hK : 0 < K) :
    mass γ κ m ν K 0 = cdf γ κ m (-(K * ν) + ν) := by
  rw [mass, cut_zero, sub_zero, cut_eq (by omega) (by omega), point_succ, point_zero]

/-- The last bin takes the entire tail starting at the upper endpoint. -/
theorem mass_last (hK : 0 < K) :
    mass γ κ m ν K (2 * K) = 1 - cdf γ κ m (K * ν) := by
  rw [mass, cut_end (by omega), cut_eq (by omega) le_rfl, point_last]

theorem mass_eq (hi : 0 < i) (hi' : i < 2 * K) :
    mass γ κ m ν K i =
      cdf γ κ m (point ν K i + ν) - cdf γ κ m (point ν K i) := by
  rw [mass, cut_eq (Nat.succ_pos _) (by omega), cut_eq hi hi'.le, point_succ]

theorem mass_le (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hi : 0 < i) (hi' : i < 2 * K) :
    mass γ κ m ν K i ≤ γ * ν := by
  rw [mass_eq hi hi']
  have h := (cdf_diff (m := m) hγ hκ (le_add_of_nonneg_right (a := point ν K i) hν.le)).2
  rwa [add_sub_cancel_left] at h


theorem sum_range_mass :
    ∑ j ∈ range n, mass γ κ m ν K j = cut γ κ m ν K n := by
  unfold mass
  rw [sum_range_sub, cut_zero, sub_zero]

theorem sum_mass : ∑ j ∈ S K, mass γ κ m ν K j = 1 := by
  rw [S, sum_range_mass, cut_end (by omega)]

theorem sum_lt_index (hn : n ≤ 2 * K + 1) :
    ∑ j ∈ (S K).filter (fun j => j < n), mass γ κ m ν K j = cut γ κ m ν K n := by
  have e : (S K).filter (fun j => j < n) = range n := by
    ext j
    simp only [mem_filter, S, mem_range]
    omega
  rw [e, sum_range_mass]

theorem sum_ge_index (hn : n ≤ 2 * K + 1) :
    ∑ j ∈ (S K).filter (fun j => n ≤ j), mass γ κ m ν K j = 1 - cut γ κ m ν K n := by
  have h := sum_filter_add_sum_filter_not (S K) (fun j => j < n) (mass γ κ m ν K)
  simp only [not_lt, sum_lt_index hn, sum_mass] at h
  exact eq_sub_of_add_eq' h

theorem sum_interval (hij : i ≤ n) :
    ∑ j ∈ Ico i n, mass γ κ m ν K j = cut γ κ m ν K n - cut γ κ m ν K i := by
  rw [sum_Ico_eq_sub _ hij, sum_range_mass, sum_range_mass]


/-- At an interior mesh cut the strict left tail is exactly the original CDF. -/
theorem sum_lt_point (hν : 0 < ν) (hi : 0 < i) (hi' : i ≤ 2 * K) :
    ∑ j ∈ (S K).filter (fun j => point ν K j < point ν K i), mass γ κ m ν K j =
      cdf γ κ m (point ν K i) := by
  simp only [(point_strictMono hν).lt_iff_lt]
  exact (sum_lt_index (by omega)).trans (cut_eq hi hi')

theorem sum_ge_point (hν : 0 < ν) (hi : 0 < i) (hi' : i ≤ 2 * K) :
    ∑ j ∈ (S K).filter (fun j => point ν K i ≤ point ν K j), mass γ κ m ν K j =
      1 - cdf γ κ m (point ν K i) := by
  simp only [(point_strictMono hν).le_iff_le]
  rw [sum_ge_index (by omega), cut_eq hi hi']

/-- Rounding down moves a strict left threshold by at most one mesh width.
Only the upper clipping point could add mass to this event. -/
theorem sum_lt_le (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hx : x ≤ K * ν) :
    ∑ j ∈ (S K).filter (fun j => point ν K j < x), mass γ κ m ν K j ≤
      cdf γ κ m (x + ν) := by
  let s := (S K).filter (fun j => point ν K j < x)
  by_cases hs : s.Nonempty
  · let a := s.max' hs
    obtain ⟨_, ha⟩ := mem_filter.mp (show a ∈ s from max'_mem s hs)
    have ha' : a < 2 * K := (point_strictMono hν (K := K)).lt_iff_lt.mp
      (ha.trans_le (by rw [point_last]; exact hx))
    have e : s = (S K).filter (fun j => j < a + 1) := by
      ext j
      constructor
      · intro hj
        exact mem_filter.mpr ⟨(mem_filter.mp hj).1, Nat.lt_succ_of_le (le_max' s j hj)⟩
      · intro hj
        obtain ⟨hj, hl⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj, lt_of_le_of_lt
          ((point_strictMono hν).monotone (Nat.le_of_lt_succ hl)) ha⟩
    change ∑ j ∈ s, mass γ κ m ν K j ≤ _
    rw [e, sum_lt_index (by omega), cut_eq (Nat.succ_pos _) (by omega), point_succ]
    exact cdf_mono hγ hκ (by linarith)
  · change ∑ j ∈ s, mass γ κ m ν K j ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact cdf_nonneg hγ hκ

/-- Rounding down cannot enlarge a strict right tail unless the lower
clipping point lies above the threshold. -/
theorem sum_gt_le (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hx : -(K * ν) ≤ x) :
    ∑ j ∈ (S K).filter (fun j => point ν K j > x), mass γ κ m ν K j ≤
      1 - cdf γ κ m x := by
  let s := (S K).filter (fun j => point ν K j > x)
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    obtain ⟨haS, ha⟩ := mem_filter.mp (show a ∈ s from min'_mem s hs)
    have ha' : 0 < a := (point_strictMono hν (K := K)).lt_iff_lt.mp
      (lt_of_le_of_lt (by rw [point_zero]; exact hx) ha)
    have haK : a < 2 * K + 1 := mem_range.mp haS
    have e : s = (S K).filter (fun j => a ≤ j) := by
      ext j
      constructor
      · intro hj
        exact mem_filter.mpr ⟨(mem_filter.mp hj).1, min'_le s j hj⟩
      · intro hj
        obtain ⟨hj, hl⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj, lt_of_lt_of_le ha ((point_strictMono hν).monotone hl)⟩
    change ∑ j ∈ s, mass γ κ m ν K j ≤ _
    rw [e, sum_ge_index haK.le, cut_eq ha' (by omega)]
    exact sub_le_sub (le_refl _) (cdf_mono hγ hκ (le_of_lt ha))
  · change ∑ j ∈ s, mass γ κ m ν K j ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact sub_nonneg.mpr (cdf_le_one hγ hκ)


theorem sum_lt_le_mode (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν)
    (hm : m ≤ x) (hx : x ≤ K * ν) :
    ∑ j ∈ (S K).filter (fun j => point ν K j < x), mass γ κ m ν K j ≤
      γ / (γ + κ) + γ * (x - m) + γ * ν := by
  apply (sum_lt_le hγ hκ hν hx).trans
  have h := (cdf_diff (m := m) hγ hκ (show m ≤ x + ν by linarith)).2
  rw [cdf_mode hγ hκ] at h
  linarith

theorem sum_gt_le_exp (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν)
    (hm : m ≤ x) (hx : -(K * ν) ≤ x) :
    ∑ j ∈ (S K).filter (fun j => point ν K j > x), mass γ κ m ν K j ≤
      exp (γ * (m - x)) := by
  apply (sum_gt_le hγ hκ hν hx).trans
  rw [cdf_right hm, sub_sub_cancel]
  exact mul_le_of_le_one_left (exp_pos _).le
    ((div_le_one (by positivity : 0 < γ + κ)).mpr (by linarith))

/-! Exceptional offset bounds for the time cutoffs. -/

theorem left_tail (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δ) :
    ∑ j ∈ (S K).filter (fun j => point ν K j < -δ / 4), mass γ κ (-δ / 4) ν K j ≤
      γ / (γ + κ) + γ * ν := by
  have hx : -δ / 4 ≤ K * ν := by
    have : 0 ≤ K * ν := by positivity
    linarith
  simpa using sum_lt_le_mode hγ hκ hν le_rfl hx

theorem strip_tail (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δ)
    (hx : -δ / 4 + 2 * δ ^ 3 ≤ K * ν) :
    ∑ j ∈ (S K).filter (fun j => point ν K j < -δ / 4 + 2 * δ ^ 3),
      mass γ κ (-δ / 4) ν K j ≤ γ / (γ + κ) + γ * ν + 2 * γ * δ ^ 3 := by
  have hm : -δ / 4 ≤ -δ / 4 + 2 * δ ^ 3 := le_add_of_nonneg_right (by positivity)
  apply (sum_lt_le_mode hγ hκ hν hm hx).trans
  exact le_of_eq (by ring)

theorem right_tail (hκ : 0 < κ) (hν : 0 < ν) (hδ : 0 < δ) :
    ∑ j ∈ (S K).filter (fun j => point ν K j > δ / 8),
      mass (1 / δ ^ 2) κ (-δ / 4) ν K j ≤ exp (-3 / (8 * δ)) := by
  have hx : -(K * ν) ≤ δ / 8 := by
    have : 0 ≤ K * ν := by positivity
    linarith
  have hm : -δ / 4 ≤ δ / 8 := by linarith
  have hγ : 0 < 1 / δ ^ 2 := by positivity
  apply (sum_gt_le_exp hγ hκ hν hm hx).trans
  have h : 1 / δ ^ 2 * (-δ / 4 - δ / 8) = -3 / (8 * δ) := by
    field_simp
    ring
  exact le_of_eq (congrArg exp h)

end
end Traffic.V2.Offsets
#print axioms Traffic.V2.Offsets.cdf_diff
#print axioms Traffic.V2.Offsets.point_lattice
#print axioms Traffic.V2.Offsets.point_mem
#print axioms Traffic.V2.Offsets.mass_nonneg
#print axioms Traffic.V2.Offsets.mass_first
#print axioms Traffic.V2.Offsets.mass_last
#print axioms Traffic.V2.Offsets.mass_eq
#print axioms Traffic.V2.Offsets.mass_le
#print axioms Traffic.V2.Offsets.sum_mass
#print axioms Traffic.V2.Offsets.sum_lt_index
#print axioms Traffic.V2.Offsets.sum_ge_index
#print axioms Traffic.V2.Offsets.sum_interval
#print axioms Traffic.V2.Offsets.sum_lt_point
#print axioms Traffic.V2.Offsets.sum_ge_point
#print axioms Traffic.V2.Offsets.sum_lt_le
#print axioms Traffic.V2.Offsets.sum_gt_le
#print axioms Traffic.V2.Offsets.left_tail
#print axioms Traffic.V2.Offsets.strip_tail
#print axioms Traffic.V2.Offsets.right_tail
