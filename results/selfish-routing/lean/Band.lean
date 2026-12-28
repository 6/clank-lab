import Reduction

/-! Deterministic bounds for the event clock and the retained grid levels. -/

namespace Traffic.V2.Band
noncomputable section
open Real Finset

variable {δ ν τ X p q : ℝ}

/-- A lower bound on the log gap, using only the larger level as denominator. -/
theorem log_gap (hp : 0 < p) (hq : 0 < q) :
    (q - p) / q ≤ log q - log p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h
  rw [sub_div, div_self hq.ne']
  linarith

/-- Interior levels remain in the recording band after rounding up.
The lower estimate works all the way down to the edge of the lower ramp. -/
theorem in_band_of_le (hd : 0 < δ) (hs : δ ≤ 1 / 100) (hν : ν ≤ δ ^ 2)
    (hx : -δ / 4 ≤ X) (hX : X ≤ δ / 8)
    (hp : 2 * δ ≤ p) (hP : p ≤ 1 - 4 * δ)
    {c : ℝ} (hc : log p ≤ c) (hC : c ≤ log p + ν) :
    X + c ∈ Set.Icc (log δ) (log (1 - 2 * δ) - 2 * δ ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 - 2 * δ := by linarith
  constructor
  · have h : 1 / 2 ≤ (p - δ) / p := (le_div_iff₀ hp0).2 (by linarith)
    linarith [log_gap hd hp0]
  · have h : 2 * δ ≤ (1 - 2 * δ - p) / (1 - 2 * δ) :=
      (le_div_iff₀ hq).2 (by nlinarith [sq_nonneg δ])
    nlinarith [log_gap hp0 hq, mul_le_mul_of_nonneg_left hs hd.le]

/-- The plateau of the weight function suffices. -/
theorem in_band (hd : 0 < δ) (hs : δ ≤ 1 / 100) (hν : ν ≤ δ ^ 2)
    (hx : X ∈ Set.Icc (-δ / 4 + 2 * δ ^ 3) (δ / 8))
    (hp : p ∈ Set.Icc (2 * δ) (1 - 4 * δ))
    {c : ℝ} (hc : log p ≤ c) (hC : c ≤ log p + ν) :
    X + c ∈ Set.Icc (log δ) (log (1 - 2 * δ) - 2 * δ ^ 2) := by
  exact in_band_of_le hd hs hν (le_trans (le_add_of_nonneg_right (by positivity)) hx.1)
    hx.2 hp.1 hp.2 hc hC

/-- A recorded or earlier level cannot exceed one. -/
theorem level_le_one (hd : 0 < δ) (hs : δ ≤ 1 / 100)
    (hx : -δ / 4 ≤ X) (hp : 0 < p)
    {c : ℝ} (hc : log p ≤ c) (hcut : X + c ≤ log (1 - 2 * δ)) :
    p ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 - 2 * δ by linarith)
  apply (Real.log_le_log_iff hp zero_lt_one).mp
  rw [Real.log_one]
  linarith

/-- Grid levels at a fixed site passing the two interior cutoffs. -/
def levels (L : ℕ) (τ δ : ℝ) : Finset ℕ :=
  (Icc 2 L).filter fun l => 2 * δ ≤ (l : ℝ) * τ ∧ (l : ℝ) * τ ≤ 1 - 4 * δ

/-- Dropping the first partial cell at the left and including the last full
cell at the right loses at most one mesh width. -/
theorem count_levels (L : ℕ) (hd : 0 < δ) (hs : δ ≤ 1 / 100)
    (ht : 0 < τ) (hts : τ ≤ δ ^ 2) (hL : 1 ≤ (L : ℝ) * τ) :
    1 - 6 * δ - τ ≤ ((levels L τ δ).card : ℝ) * τ := by
  let a := ⌊2 * δ / τ⌋₊
  let b := ⌊(1 - 4 * δ) / τ⌋₊
  have ha : (a : ℝ) * τ ≤ 2 * δ :=
    (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have ha' : 2 * δ < ((a : ℝ) + 1) * τ :=
    (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hb : (b : ℝ) * τ ≤ 1 - 4 * δ :=
    (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (by linarith) ht.le))
  have hb' : 1 - 4 * δ < ((b : ℝ) + 1) * τ :=
    (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hsub : Ioc a b ⊆ levels L τ δ := by
    intro l hl
    obtain ⟨hal, hlb⟩ := mem_Ioc.mp hl
    have hlow : 2 * δ < (l : ℝ) * τ := by
      apply ha'.trans_le
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact_mod_cast Nat.succ_le_of_lt hal
    have hupp : (l : ℝ) * τ ≤ 1 - 4 * δ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlb) ht.le).trans hb
    have h2 : 1 < (l : ℝ) := by
      apply lt_of_mul_lt_mul_right _ ht.le
      nlinarith [mul_le_mul_of_nonneg_left hs hd.le]
    have htop : (l : ℝ) ≤ L := le_of_mul_le_mul_right (by linarith) ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (by exact_mod_cast h2),
      by exact_mod_cast htop⟩, hlow.le, hupp⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have hab : (b : ℝ) ≤ (a : ℝ) + (levels L τ δ).card := by
    exact_mod_cast (show b ≤ a + (levels L τ δ).card by omega)
  linarith [mul_le_mul_of_nonneg_right hab ht.le]

/-- Round up to the ν mesh, also for negative logarithms. -/
def roundedLog (ν p : ℝ) : ℝ := (⌈log p / ν⌉ : ℤ) * ν

theorem roundedLog_bounds (hν : 0 < ν) (p : ℝ) :
    log p ≤ roundedLog ν p ∧ roundedLog ν p ≤ log p + ν := by
  constructor
  · exact (div_le_iff₀ hν).mp (Int.le_ceil _)
  · have h := (lt_div_iff₀ hν).mp
      (show (↑⌈log p / ν⌉ : ℝ) - 1 < log p / ν by linarith [Int.ceil_lt_add_one (log p / ν)])
    unfold roundedLog
    linarith

theorem roundedLog_mono (hν : 0 < ν) : MonotoneOn (roundedLog ν) (Set.Ioi 0) := by
  intro p hp q _ hpq
  unfold roundedLog
  apply mul_le_mul_of_nonneg_right _ hν.le
  exact_mod_cast Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log hp hpq) hν.le)

/-- The separation estimate also applies to any clock with the stated rounding error. -/
theorem clock_gap {U n cp cq : ℝ} (hp : 0 < p) (hpq : p + τ ≤ q)
    (ht : 0 < τ) (hU : q ≤ U) (hmesh : (10 * n + 1) * ν * U < τ)
    (hν : 0 ≤ ν) (hn : 0 ≤ n)
    (hc : cp ≤ log p + ν) (hd : log q ≤ cq) :
    10 * n * ν < cq - cp := by
  have hq : 0 < q := by linarith
  have h : (10 * n + 1) * ν < (q - p) / q := by
    apply (lt_div_iff₀ hq).mpr
    exact (mul_le_mul_of_nonneg_left hU (by positivity)).trans_lt (hmesh.trans_le (by linarith))
  linarith [log_gap hp hq]

theorem roundedLog_separated {i j L n : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ L)
    (ht : 0 < τ) (hν : 0 < ν)
    (hmesh : (10 * (n : ℝ) + 1) * ν * (L * τ) < τ) :
    10 * (n : ℝ) * ν < roundedLog ν (j * τ) - roundedLog ν (i * τ) := by
  have hs : (i : ℝ) * τ + τ ≤ (j : ℝ) * τ := by
    linarith [mul_le_mul_of_nonneg_right
      (show (i : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt hij) ht.le]
  exact clock_gap (by positivity) hs ht
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) ht.le)
    hmesh hν.le (by positivity) (roundedLog_bounds hν _).2 (roundedLog_bounds hν _).1

theorem roundedLog_distinct {i j L n : ℕ} (hi : i ∈ Icc 2 L) (hj : j ∈ Icc 2 L)
    (hne : i ≠ j) (ht : 0 < τ) (hν : 0 < ν)
    (hmesh : (10 * (n : ℝ) + 1) * ν * (L * τ) < τ) :
    10 * (n : ℝ) * ν < |roundedLog ν (j * τ) - roundedLog ν (i * τ)| := by
  obtain ⟨hi₀, hiL⟩ := mem_Icc.mp hi
  obtain ⟨hj₀, hjL⟩ := mem_Icc.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact (roundedLog_separated (by omega) h hjL ht hν hmesh).trans_le (le_abs_self _)
  · rw [abs_sub_comm]
    exact (roundedLog_separated (by omega) h hiL ht hν hmesh).trans_le (le_abs_self _)

end
end Traffic.V2.Band

#print axioms Traffic.V2.Band.log_gap
#print axioms Traffic.V2.Band.in_band_of_le
#print axioms Traffic.V2.Band.in_band
#print axioms Traffic.V2.Band.level_le_one
#print axioms Traffic.V2.Band.count_levels
#print axioms Traffic.V2.Band.roundedLog_bounds
#print axioms Traffic.V2.Band.roundedLog_mono
#print axioms Traffic.V2.Band.clock_gap
#print axioms Traffic.V2.Band.roundedLog_separated
#print axioms Traffic.V2.Band.roundedLog_distinct
