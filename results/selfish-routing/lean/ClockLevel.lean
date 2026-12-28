import LawCell
import BoxPrice
import LevelRow

/-! Clip the clock at levels 1 and L. Only interior levels have two clock cuts. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset

variable (s : Params) (weak : Bool) (T X : ℝ)

/-- The bottom level includes the entire lower tail, even before its own tick. -/
def clockSet : Finset ℕ := by
  classical
  exact (Icc 1 s.L).filter fun l => l = 1 ∨
    (if weak then X + Band.roundedLog s.ν (s.p l) ≤ T
     else X + Band.roundedLog s.ν (s.p l) < T)

def clockLevel : ℕ := (s.clockSet weak T X).sup id

theorem one_mem_clockSet : 1 ∈ s.clockSet weak T X := by
  have hL : 1 ≤ s.L := by
    by_contra! h
    have hz : s.L = 0 := by omega
    have hu := s.cap_eq
    rw [hz, Nat.cast_zero, zero_mul] at hu
    exact s.hU.ne hu
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hL⟩, Or.inl rfl⟩

theorem clockLevel_mem : s.clockLevel weak T X ∈ s.clockSet weak T X := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (s.clockSet weak T X)
    ⟨1, s.one_mem_clockSet weak T X⟩ id
  rw [clockLevel, he]
  exact hi

theorem clockLevel_range :
    1 ≤ s.clockLevel weak T X ∧ s.clockLevel weak T X ≤ s.L :=
  mem_Icc.mp (mem_filter.mp (s.clockLevel_mem weak T X)).1

theorem clockLevel_offsets (K : ℕ) :
    ∀ i ∈ Offsets.S K, 1 ≤ s.clockLevel weak T (Offsets.point s.ν K i) ∧
      s.clockLevel weak T (Offsets.point s.ν K i) ≤ s.L :=
  fun _ _ => s.clockLevel_range weak T _

theorem le_clockLevel_iff {l : ℕ} (hl : 2 ≤ l) (hL : l ≤ s.L) :
    l ≤ s.clockLevel weak T X ↔
      (if weak then X + Band.roundedLog s.ν (s.p l) ≤ T
       else X + Band.roundedLog s.ν (s.p l) < T) := by
  constructor
  · intro h
    have ht := (mem_filter.mp (s.clockLevel_mem weak T X)).2.resolve_left (by omega)
    have hp : 0 < s.p l := mul_pos (Nat.cast_pos.mpr (by omega)) s.ht
    have hq : s.p l ≤ s.p (s.clockLevel weak T X) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) s.ht.le
    have hlog := add_le_add_right (Band.roundedLog_mono s.hn hp (hp.trans_le hq) hq) X
    cases weak
    · exact lt_of_le_of_lt hlog ht
    · exact hlog.trans ht
  · intro h
    exact Finset.le_sup (f := id) (show l ∈ s.clockSet weak T X from
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hL⟩, Or.inr h⟩)

theorem p_clockLevel_le :
    s.p (s.clockLevel weak T X) ≤ max s.τ (Real.exp (T - X)) := by
  obtain ⟨hl, hL⟩ := s.clockLevel_range weak T X
  by_cases h : s.clockLevel weak T X = 1
  · rw [h, p, Nat.cast_one, one_mul]
    exact le_max_left _ _
  have ht := (s.le_clockLevel_iff weak T X (by omega) hL).mp le_rfl
  have hcut : X + Band.roundedLog s.ν (s.p (s.clockLevel weak T X)) ≤ T := by
    cases weak
    · exact le_of_lt ht
    · exact ht
  refine le_max_of_le_right ((Real.log_le_iff_le_exp
    (show 0 < s.p (s.clockLevel weak T X) from mul_pos (Nat.cast_pos.mpr hl) s.ht)).mp ?_)
  exact (Band.roundedLog_bounds s.hn _).1.trans (le_sub_iff_add_le'.mpr hcut)

theorem clockLevel_eq_iff {l : ℕ} (hl : 2 ≤ l) (hL : l < s.L) :
    s.clockLevel weak T X = l ↔
      (if weak then X + Band.roundedLog s.ν (s.p l) ≤ T ∧
        T < X + Band.roundedLog s.ν (s.p (l + 1))
       else X + Band.roundedLog s.ν (s.p l) < T ∧
        T ≤ X + Band.roundedLog s.ν (s.p (l + 1))) := by
  have he : s.clockLevel weak T X = l ↔
      l ≤ s.clockLevel weak T X ∧ ¬ l + 1 ≤ s.clockLevel weak T X := by omega
  rw [he, s.le_clockLevel_iff weak T X hl hL.le,
    s.le_clockLevel_iff weak T X (l := l + 1) (by omega) hL]
  cases weak <;> simp

variable {T} {K : ℕ} {z : ℤ}

theorem clockLevel_box
    (hb : ∀ t l, 1 ≤ l → l ≤ s.L → WidthMass.Bounds s.γ s.κ s.m t s.τ s.ν l)
    (hT : T = (z : ℝ) * s.ν) (hc : 2 * s.c ≤ Real.exp (T - s.m - s.ν))
    (he : LawCell.Unclipped s K T) :
    Box s (LawCell.law s K (fun i => s.clockLevel weak T (Offsets.point s.ν K i))
      (s.clockLevel_offsets weak T K)) := by
  refine ⟨?_, rfl, LawCell.μ_zero s K _ (s.clockLevel_offsets weak T K)⟩
  change Cell s (LawCell.μ s K (fun i => s.clockLevel weak T (Offsets.point s.ν K i)))
  cases weak
  · apply LawCell.cell_lt_le hb hT hc he
    exact fun i _ l hl hL => s.clockLevel_eq_iff false T (Offsets.point s.ν K i) hl hL
  · apply LawCell.cell_le_lt hb hT hc he
    exact fun i _ l hl hL => s.clockLevel_eq_iff true T (Offsets.point s.ν K i) hl hL

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.clockLevel
#print axioms Traffic.V2.LevelWeights.Params.one_mem_clockSet
#print axioms Traffic.V2.LevelWeights.Params.clockLevel_mem
#print axioms Traffic.V2.LevelWeights.Params.clockLevel_range
#print axioms Traffic.V2.LevelWeights.Params.clockLevel_offsets
#print axioms Traffic.V2.LevelWeights.Params.le_clockLevel_iff
#print axioms Traffic.V2.LevelWeights.Params.p_clockLevel_le
#print axioms Traffic.V2.LevelWeights.Params.clockLevel_eq_iff
#print axioms Traffic.V2.LevelWeights.Params.clockLevel_box
