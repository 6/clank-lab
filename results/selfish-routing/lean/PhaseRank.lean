import Reduction

/-! Rank clocks for uniformly spaced phases, including both endpoints of every phase. -/
namespace Traffic.PhaseRank

noncomputable section
open Finset Set

variable {m : ℕ}

def time (m k : ℕ) : ℝ := (k : ℝ) / m

/-- The length of phase `i` elapsed by rank `z`. -/
def elapsed (i : Fin m) (z : ℝ) : ℝ :=
  max 0 (min (z - time m i.val) (1 / (m : ℝ)))

def clock (p : Profile m) (z : ℝ) : ℝ := ∑ i, elapsed i z * p i

theorem clock_continuous (p : Profile m) : Continuous (clock p) := by
  unfold clock elapsed
  fun_prop

theorem clock_continuousOn (p : Profile m) :
    ContinuousOn (clock p) (Icc 0 1) :=
  (clock_continuous p).continuousOn

theorem time_mono (m : ℕ) : Monotone (time m) := by
  intro a b hab
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)

theorem time_succ (m k : ℕ) : time m (k + 1) = time m k + 1 / (m : ℝ) := by
  simp [time, add_div]

theorem time_end (hm : 0 < m) : time m m = 1 :=
  div_self (by exact_mod_cast hm.ne')

private theorem elapsed_full (i : Fin m) {z : ℝ} (h : time m (i.val + 1) ≤ z) :
    elapsed i z = 1 / (m : ℝ) := by
  rw [time_succ] at h
  unfold elapsed
  rw [min_eq_right (by linarith), max_eq_right (by positivity)]

private theorem elapsed_zero (i : Fin m) {z : ℝ} (h : z ≤ time m i.val) :
    elapsed i z = 0 :=
  max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h))

theorem clock_time (p : Profile m) (k : ℕ) : clock p (time m k) = stamp p k := by
  unfold clock stamp
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · rw [ite_eq_left hi, elapsed_full i (time_mono m hi)]
    ring
  · rw [ite_eq_right hi, elapsed_zero i (time_mono m (le_of_not_gt hi)), zero_mul, zero_mul]

theorem clock_phase (p : Profile m) (i : Fin m) {z : ℝ}
    (hz : z ∈ Icc (time m i.val) (time m (i.val + 1))) :
    clock p z = stamp p i.val + (z - time m i.val) * p i := by
  have hsingle : (∑ j : Fin m, if j = i then (z - time m i.val) * p i else 0) =
      (z - time m i.val) * p i := by simp
  rw [← hsingle, ← clock_time]
  unfold clock
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h | rfl | h
  · have hji : time m (j.val + 1) ≤ time m i.val := time_mono m h
    rw [ite_eq_right h.ne, add_zero, elapsed_full j (hji.trans hz.1), elapsed_full j hji]
  · have hle := hz.2
    rw [time_succ] at hle
    rw [ite_eq_left rfl, elapsed_zero j le_rfl, zero_mul, zero_add]
    unfold elapsed
    rw [min_eq_left (by linarith), max_eq_right (sub_nonneg.mpr hz.1)]
  · have hij : time m (i.val + 1) ≤ time m j.val := time_mono m h
    rw [ite_eq_right h.ne', add_zero, elapsed_zero j (hz.2.trans hij),
      elapsed_zero j (time_mono m h.le)]

/-- A closed phase containing any given rank, including rank one. -/
theorem exists_phase (hm : 0 < m) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin m, z ∈ Icc (time m i.val) (time m (i.val + 1)) := by
  suffices ∀ k ≤ m, z ≤ time m k →
      ∃ i : Fin m, z ∈ Icc (time m i.val) (time m (i.val + 1)) from
    this m le_rfl ((time_end hm).symm ▸ hz.2)
  intro k
  induction k with
  | zero =>
    intro _ h
    exact ⟨⟨0, hm⟩, by simpa [time] using hz.1, h.trans (time_mono m (Nat.zero_le 1))⟩
  | succ k ih =>
    intro hk h
    rcases le_total z (time m k) with hl | hl
    · exact ih (Nat.le_of_succ_le hk) hl
    · exact ⟨⟨k, hk⟩, hl, h⟩

theorem stamp_flat (c : ℝ) (k : ℕ) (hk : k ≤ m) :
    stamp (flat m c) k = time m k * c := by
  induction k with
  | zero => simp [stamp, time]
  | succ k ih =>
    have h := clock_phase (flat m c) ⟨k, hk⟩
      (z := time m (k + 1)) ⟨time_mono m (Nat.le_succ k), le_rfl⟩
    rw [clock_time] at h
    rw [h, ih (Nat.le_of_succ_le hk)]
    unfold flat
    ring

theorem clock_flat (hm : 0 < m) (c : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    clock (flat m c) z = z * c := by
  obtain ⟨i, hi⟩ := exists_phase hm hz
  rw [clock_phase _ i hi, stamp_flat c _ i.isLt.le]
  unfold flat
  ring

theorem elapsed_mono (i : Fin m) : Monotone (elapsed i) := by
  intro a b h
  exact max_le_max le_rfl (min_le_min (sub_le_sub h le_rfl) le_rfl)

theorem clock_strictMonoOn (hm : 0 < m) {p : Profile m} (hp : ∀ i, 0 < p i) :
    StrictMonoOn (clock p) (Icc 0 1) := by
  intro a ha b hb hab
  have h : clock (flat m 1) a < clock (flat m 1) b := by
    rw [clock_flat hm _ ha, clock_flat hm _ hb, mul_one, mul_one]
    exact hab
  have hex : ∃ i : Fin m, elapsed i a < elapsed i b := by
    by_contra! hle
    apply h.not_ge
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) zero_le_one
  obtain ⟨i, hi⟩ := hex
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (elapsed_mono j hab.le) (hp j).le)
    ⟨i, mem_univ i, mul_lt_mul_of_pos_right hi (hp i)⟩

/-- An affine comparison is determined by the two endpoint comparisons. -/
private theorem phase_le (p q : Profile m) (d : ℝ) (i : Fin m)
    (hl : stamp q i.val ≤ stamp p i.val + d)
    (hr : stamp q (i.val + 1) ≤ stamp p (i.val + 1) + d)
    (z : ℝ) (hz : z ∈ Icc (time m i.val) (time m (i.val + 1))) :
    clock q z ≤ clock p z + d := by
  rw [clock_phase q i hz, clock_phase p i hz]
  rcases le_total (q i) (p i) with h | h
  · linarith only [hl, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz.1)]
  · have he : time m (i.val + 1) ∈ Icc (time m i.val) (time m (i.val + 1)) :=
      ⟨hz.1.trans hz.2, le_rfl⟩
    rw [← clock_time, ← clock_time, clock_phase q i he, clock_phase p i he] at hr
    linarith only [hr, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz.2)]

/-- The choice of service regime is uniform over the entire closed phase. -/
theorem compatible_phase {p q x : Profile m} {d : ℝ} (hc : compatible p q d x) (i : Fin m) :
    ((∀ z ∈ Icc (time m i.val) (time m (i.val + 1)), clock q z ≤ clock p z + d) ∧ x i = 0) ∨
    ((∀ z ∈ Icc (time m i.val) (time m (i.val + 1)), clock p z + d ≤ clock q z) ∧
      x i = q i) := by
  rcases hc i with ⟨hl, hr, hx⟩ | ⟨hl, hr, hx⟩
  · exact Or.inl ⟨phase_le p q d i (by linarith) (by linarith), hx⟩
  · refine Or.inr ⟨?_, hx⟩
    intro z hz
    have h := phase_le q p (-d) i (by linarith) (by linarith) z hz
    linarith

/-- Taking divergence commutes with accumulating the phase slopes. -/
theorem div_clock (G : Network) (x : G.E → Profile m) (z : ℝ) (v : G.V) :
    G.div (fun e => clock (x e) z) v =
      clock (fun i => G.div (fun e => x e i) v) z := by
  unfold Network.div clock
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  apply sum_congr rfl
  intro e _
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [ht, hh, sum_neg_distrib]

theorem clock_flux (hm : 0 < m) (G : Network) (x : G.E → Profile m)
    (hx : ∀ i v, G.div (fun e => x e i) v = G.flux 1 v)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (v : G.V) :
    G.div (fun e => clock (x e) z) v = G.flux z v := by
  rw [div_clock]
  simp only [hx]
  change clock (flat m (G.flux 1 v)) z = _
  rw [clock_flat hm _ hz]
  unfold Network.flux
  simp [mul_sub, mul_ite]

/-- Direct specialization to the capacity-weighted divergence in `Phases`. -/
theorem cap_clock_flux (hm : 0 < m) (G : Network) (x : G.E → Profile m)
    (hx : ∀ i v, G.div (fun e => G.cap e * x e i) v = G.flux 1 v)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (v : G.V) :
    G.div (fun e => G.cap e * clock (x e) z) v = G.flux z v := by
  have he : (fun e => G.cap e * clock (x e) z) =
      (fun e => clock (m := m) (fun i => G.cap e * x e i) z) := by
    funext e
    unfold clock
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he]
  exact clock_flux hm G (fun e i => G.cap e * x e i) hx hz v

end
end Traffic.PhaseRank

#print axioms Traffic.PhaseRank.clock_continuous
#print axioms Traffic.PhaseRank.clock_continuousOn
#print axioms Traffic.PhaseRank.clock_time
#print axioms Traffic.PhaseRank.clock_phase
#print axioms Traffic.PhaseRank.exists_phase
#print axioms Traffic.PhaseRank.stamp_flat
#print axioms Traffic.PhaseRank.clock_flat
#print axioms Traffic.PhaseRank.clock_strictMonoOn
#print axioms Traffic.PhaseRank.compatible_phase
#print axioms Traffic.PhaseRank.div_clock
#print axioms Traffic.PhaseRank.clock_flux
#print axioms Traffic.PhaseRank.cap_clock_flux
