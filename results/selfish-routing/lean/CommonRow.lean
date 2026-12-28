import KeyRow
import Isolated

/-! Profiles obtained by advancing all single sites to the same clock time. -/
namespace Traffic.V2.Schedule
open Finset Real
noncomputable section

variable {g : Grid} {α : Type}

/-- Include every admitted step whose clock time is at most the common cutoff. -/
def common (C : Config g α) (B : Stage) (x : Fin g.m → α) (T : ℝ) : Profile g.m :=
  fun i => start C B i + (#((E C x).filter (fun a => a.1 = i ∧ y C x a ≤ T)) : ℝ) * C.τ

variable {C : Config g α} {B : Stage} {x x' : Fin g.m → α} {T : ℝ} {i : Fin g.m}

private def commonRowSteps (C : Config g α) (x : Fin g.m → α) (T : ℝ) (i : Fin g.m) :=
  (E C x).filter (fun a => a.1 = i ∧ y C x a ≤ T)

private theorem commonRow_card_le (C : Config g α) (x : Fin g.m → α) (T : ℝ)
    (i : Fin g.m) : #(commonRowSteps C x T i) ≤ C.L - 1 := by
  have hs : commonRowSteps C x T i ⊆ Stairs.levels i (C.L - 1) := by
    rintro ⟨j, n⟩ hn
    rw [commonRowSteps, mem_filter, memE] at hn
    simp only at hn
    exact Stairs.mem_levels.mpr ⟨hn.2.1, hn.1.1.2.1, by omega⟩
  simpa only [Stairs.levels, card_map, card_range] using card_le_card hs

private theorem commonRow_single (B : Stage) (x : Fin g.m → α) (T : ℝ)
    (hi : C.D ≤ i.val) :
    common C B x T i = (↑(#(commonRowSteps C x T i) + 1 : ℕ) : ℝ) * C.τ := by
  simp only [common, commonRowSteps, start, ite_eq_right (not_lt.mpr hi), Nat.cast_add,
    Nat.cast_one, add_mul, one_mul, add_comm]

theorem common_has (x : Fin g.m → α) (T : ℝ) (r : Regular C) (hz : B.z ∈ g.S) :
    g.has (common C B x T) := by
  intro i
  by_cases hi : i.val < C.D
  · have hempty : commonRowSteps C x T i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      rw [commonRowSteps, mem_filter, memE] at ha
      exact hi.not_ge (ha.2.1 ▸ ha.1.1.1)
    unfold commonRowSteps at hempty
    simp [common, start, hi, hempty, hz]
  · rw [commonRow_single B x T (not_lt.mp hi)]
    exact r.grid _ (by omega) (by have := commonRow_card_le C x T i; have := r.levels; omega)

theorem common_congr (B : Stage) (T : ℝ) (hi : x i = x' i) :
    common C B x T i = common C B x' T i := by
  have he : commonRowSteps C x T i = commonRowSteps C x' T i := by
    ext a
    rw [commonRowSteps, commonRowSteps, mem_filter, mem_filter]
    by_cases ha : a.1 = i
    · simp only [memE, y, ha, hi]
    · simp [ha]
  unfold commonRowSteps at he
  simp only [common, he]

/-- The number of completed steps locates the clock cutoff. The upper
admission bound is included so this also works after the clock stops. -/
private theorem commonRow_reached (r : Regular C) (hν : 0 < C.ν)
    (hi : C.D ≤ i.val) {l : ℕ} (hl : 2 ≤ l) (hL : l ≤ C.L) :
    l ≤ #(commonRowSteps C x T i) + 1 ↔ y C x (i, l) ≤ min T (h C) := by
  have mono : ∀ {p q : ℕ}, 2 ≤ p → p ≤ q → y C x (i, p) ≤ y C x (i, q) := by
    intro p q hp hpq
    have ht := r.ht
    have hp' : 0 < p := by omega
    have hq' : 0 < q := by omega
    apply add_le_add_right
    apply Band.roundedLog_mono hν
    · change 0 < (p : ℝ) * C.τ
      positivity
    · change 0 < (q : ℝ) * C.τ
      positivity
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpq) ht.le
  constructor
  · intro hcount
    by_contra hlate
    have hs : commonRowSteps C x T i ⊆ Stairs.levels i (l - 2) := by
      rintro ⟨j, n⟩ hn
      rw [commonRowSteps, mem_filter, memE] at hn
      simp only at hn
      obtain ⟨⟨⟨_, hn, _⟩, hadm⟩, rfl, htime⟩ := hn
      have hnlt : n < l := lt_of_not_ge fun hln =>
        hlate ((mono hl hln).trans (le_min htime hadm))
      exact Stairs.mem_levels.mpr ⟨rfl, hn, by omega⟩
    have hc := card_le_card hs
    simp only [Stairs.levels, card_map, card_range] at hc
    omega
  · intro hy
    have hs : Stairs.levels i (l - 1) ⊆ commonRowSteps C x T i := by
      rintro ⟨j, n⟩ hn
      obtain ⟨rfl, hn, hu⟩ := Stairs.mem_levels.mp hn
      have hnl : n ≤ l := by omega
      obtain ⟨htime, hadm⟩ := le_min_iff.mp ((mono hn hnl).trans hy)
      exact mem_filter.mpr ⟨(memE ..).mpr ⟨⟨hi, hn, hnl.trans hL⟩, hadm⟩, rfl, htime⟩
    have hc := card_le_card hs
    simp only [Stairs.levels, card_map, card_range] at hc
    omega

/-- The lower endpoint belongs to the band and the upper endpoint does not. -/
theorem common_band_iff (B : Stage) (r : Regular C) (hf : fineClock C)
    (hi : C.D ≤ i.val) {l : ℕ} (hl : 2 ≤ l) (hL : l < C.L) (hT : T ≤ h C) :
    common C B x T i = (l : ℝ) * C.τ ↔
      y C x (i, l) ≤ T ∧ T < y C x (i, l + 1) := by
  rw [commonRow_single B x T hi, mul_left_inj' r.ht.ne', Nat.cast_inj]
  have hlo := commonRow_reached (x := x) (T := T) r hf.1 hi hl hL.le
  have hhi := commonRow_reached (x := x) (T := T) r hf.1 hi
    (show 2 ≤ l + 1 by omega) hL
  rw [min_eq_left hT] at hlo hhi
  rw [← hlo, ← not_le, ← hhi]
  omega

/-- The first step is present even before any label fires. All later heights
are bounded using the actual offset, with no assumption on the cutoff. -/
theorem common_le_exp (B : Stage) (x : Fin g.m → α) (T : ℝ)
    (r : Regular C) (hν : 0 < C.ν) (hi : C.D ≤ i.val) :
    common C B x T i ≤ max C.τ (exp (T - C.X (x i))) := by
  rw [commonRow_single B x T hi]
  let l := #(commonRowSteps C x T i) + 1
  change (l : ℝ) * C.τ ≤ _
  have hl : 1 ≤ l := Nat.succ_pos _
  rcases hl.eq_or_lt with he | hl
  · rw [← he, Nat.cast_one, one_mul]
    exact le_max_left ..
  have hL : l ≤ C.L := by
    have := commonRow_card_le C x T i
    have := r.levels
    unfold l
    omega
  have hy := ((commonRow_reached (x := x) (T := T) r hν hi hl hL).mp le_rfl).trans
    (min_le_left _ _)
  change C.X (x i) + Band.roundedLog C.ν (l * C.τ) ≤ T at hy
  have hlog := (Band.roundedLog_bounds hν (l * C.τ)).1
  have hp := mul_pos (Nat.cast_pos.mpr (show 0 < l by omega) : (0 : ℝ) < l) r.ht
  apply le_max_of_le_right
  calc
    _ = exp (log (l * C.τ)) := (exp_log hp).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith only [hy, hlog])

/-- At the first table's cutoff the estimate needs no upper bound on the
radius or on the step size. -/
theorem common_le_max (B : Stage) (reg : Regular C) (hν : 0 < C.ν)
    (hi : C.D ≤ i.val) {r U : ℝ} (hr : 0 < r) (hU : 0 < U)
    (hX : h C - log U ≤ C.X (x i)) :
    common C B x (log (2 * r)) i ≤ max C.τ (2 * r * U / exp (h C)) := by
  refine (common_le_exp B x _ reg hν hi).trans (max_le_max le_rfl ?_)
  calc
    _ ≤ exp (log (2 * r) + log U - h C) := exp_le_exp.mpr (by linarith only [hX])
    _ = _ := by rw [exp_sub, exp_add, exp_log (by positivity : 0 < 2 * r), exp_log hU]

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.common_has
#print axioms Traffic.V2.Schedule.common_congr
#print axioms Traffic.V2.Schedule.common_band_iff
#print axioms Traffic.V2.Schedule.common_le_exp
#print axioms Traffic.V2.Schedule.common_le_max
