import WidthMass
import CdfLevel

/-! Exact masses for two endpoint conventions on a clipped offset clock. -/
namespace Traffic.V2.ExactMass
noncomputable section
open Offsets WidthMass Real

variable {γ κ m T τ ν ξ : ℝ} {K l : ℕ} {z : ℤ}

/-- The integer cuts are strictly inside the clip. This leaves room to shift
both cuts one tick when the larger offset is included. -/
private theorem cuts (hν : 0 < ν) (hτ : 0 < τ) (hT : T = (z : ℝ) * ν) (hl : 1 ≤ l)
    (hlo : -(K : ℝ) * ν < edge T τ ν (l + 1)) (hhi : edge T τ ν l < (K : ℝ) * ν) :
    ∃ y a b : ℤ, T = ((y : ℝ) - K) * ν ∧
      Band.roundedLog ν ((l : ℝ) * τ) = (a : ℝ) * ν ∧
      Band.roundedLog ν ((↑(l + 1) : ℝ) * τ) = (b : ℝ) * ν ∧
      a ≤ b ∧ 0 < y - b ∧ y - a < 2 * (K : ℤ) := by
  let a : ℤ := ⌈log ((l : ℝ) * τ) / ν⌉
  let b : ℤ := ⌈log ((↑(l + 1) : ℝ) * τ) / ν⌉
  have hp : 0 < (l : ℝ) * τ := mul_pos (by exact_mod_cast hl) hτ
  have hpq : (l : ℝ) * τ ≤ (↑(l + 1) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ l) hτ.le
  have hab : a ≤ b :=
    Int.ceil_mono (div_le_div_of_nonneg_right (log_le_log hp hpq) hν.le)
  have lo : -(K : ℤ) < z - b := by
    have h : -(K : ℝ) < (z : ℝ) - b := by
      rw [← mul_lt_mul_iff_left₀ hν, sub_mul, ← hT]
      exact hlo
    exact_mod_cast h
  have hi : z - a < (K : ℤ) := by
    have h : (z : ℝ) - a < (K : ℝ) := by
      rw [← mul_lt_mul_iff_left₀ hν, sub_mul, ← hT]
      exact hhi
    exact_mod_cast h
  refine ⟨z + K, a, b, ?_, rfl, rfl, hab, by omega, by omega⟩
  simpa only [Int.cast_add, Int.cast_natCast, add_sub_cancel_right] using hT

/-- A weak lower clock test includes the upper offset and advances both CDF cuts. -/
theorem sum_le_lt (hν : 0 < ν) (hτ : 0 < τ) (hT : T = (z : ℝ) * ν) (hl : 1 ≤ l)
    (hlo : -(K : ℝ) * ν < edge T τ ν (l + 1)) (hhi : edge T τ ν l < (K : ℝ) * ν) :
    ∑ i ∈ (S K).filter (fun i =>
      point ν K i + Band.roundedLog ν ((l : ℝ) * τ) ≤ T ∧
      T < point ν K i + Band.roundedLog ν ((↑(l + 1) : ℝ) * τ)),
      Offsets.mass γ κ m ν K i = WidthMass.mass γ κ m (T + ν) τ ν l := by
  obtain ⟨y, a, b, hy, ha, hb, hab, hleft, hright⟩ := cuts hν hτ hT hl hlo hhi
  simpa only [WidthMass.mass, edge, ha, hb, sub_lt_iff_lt_add, le_sub_iff_add_le, and_comm]
    using sum_real_level_Ioc (γ := γ) (κ := κ) (m := m) (K := K) hν hy hab
      (by omega) (by omega)

/-- A strict lower clock test excludes the upper offset and uses the original cuts. -/
theorem sum_lt_le (hν : 0 < ν) (hτ : 0 < τ) (hT : T = (z : ℝ) * ν) (hl : 1 ≤ l)
    (hlo : -(K : ℝ) * ν < edge T τ ν (l + 1)) (hhi : edge T τ ν l < (K : ℝ) * ν) :
    ∑ i ∈ (S K).filter (fun i =>
      point ν K i + Band.roundedLog ν ((l : ℝ) * τ) < T ∧
      T ≤ point ν K i + Band.roundedLog ν ((↑(l + 1) : ℝ) * τ)),
      Offsets.mass γ κ m ν K i = WidthMass.mass γ κ m T τ ν l := by
  obtain ⟨y, a, b, hy, ha, hb, hab, hleft, hright⟩ := cuts hν hτ hT hl hlo hhi
  simpa only [WidthMass.mass, edge, ha, hb, sub_le_iff_le_add, lt_sub_iff_add_lt, and_comm]
    using sum_real_level_Ico (γ := γ) (κ := κ) (m := m) (K := K) hν hy hab hleft hright.le

/-- The true log gap costs at most τ / ξ, and rounding costs at most one tick. -/
theorem width_le (hν : 0 < ν) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hp : ξ ≤ (l : ℝ) * τ) (hmesh : ν ≤ τ / ξ) :
    LogWidth.W τ ν l ≤ 2 * (τ / ξ) := by
  have hpos := hξ.trans_le hp
  have hgap := Band.log_gap (add_pos hpos hτ) hpos
  rw [show (l : ℝ) * τ - (l * τ + τ) = -τ by ring, neg_div] at hgap
  have hd := div_le_div_of_nonneg_left hτ.le hξ hp
  unfold LogWidth.W
  rw [Nat.cast_succ, add_mul, one_mul]
  linarith only [hgap, hd, hmesh, (Band.roundedLog_bounds hν ((l : ℝ) * τ)).1,
    (Band.roundedLog_bounds hν ((l : ℝ) * τ + τ)).2]

/-- Uniform in the real clock time and the location of the mode. -/
theorem mass_le (hγ : 0 < γ) (hκ : 0 < κ) (hν : 0 < ν) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hp : ξ ≤ (l : ℝ) * τ) (hmesh : ν ≤ τ / ξ) :
    WidthMass.mass γ κ m T τ ν l ≤ 2 * γ * τ / ξ := by
  have hpos := hξ.trans_le hp
  have hpq : (l : ℝ) * τ ≤ (↑(l + 1) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ l) hτ.le
  have he : edge T τ ν (l + 1) ≤ edge T τ ν l :=
    sub_le_sub_left (Band.roundedLog_mono hν hpos (hpos.trans_le hpq) hpq) T
  have hw : edge T τ ν l - edge T τ ν (l + 1) = LogWidth.W τ ν l := by
    unfold edge LogWidth.W
    ring
  calc
    _ ≤ (edge T τ ν l - edge T τ ν (l + 1)) * γ :=
      (cdf_bounds (m := m) (L := 0) (U := γ) hγ hκ he
        (fun _ _ _ => ⟨(f_pos hγ hκ).le, f_le hγ hκ⟩)).2
    _ ≤ 2 * (τ / ξ) * γ := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right (width_le hν hτ hξ hp hmesh) hγ.le
    _ = _ := by ring

theorem sum_le_lt_bound (hν : 0 < ν) (hτ : 0 < τ) (hT : T = (z : ℝ) * ν) (hl : 1 ≤ l)
    (hlo : -(K : ℝ) * ν < edge T τ ν (l + 1)) (hhi : edge T τ ν l < (K : ℝ) * ν)
    (hγ : 0 < γ) (hκ : 0 < κ) (hξ : 0 < ξ)
    (hp : ξ ≤ (l : ℝ) * τ) (hmesh : ν ≤ τ / ξ) :
    ∑ i ∈ (S K).filter (fun i =>
      point ν K i + Band.roundedLog ν ((l : ℝ) * τ) ≤ T ∧
      T < point ν K i + Band.roundedLog ν ((↑(l + 1) : ℝ) * τ)),
      Offsets.mass γ κ m ν K i ≤ 2 * γ * τ / ξ := by
  rw [sum_le_lt hν hτ hT hl hlo hhi]
  exact mass_le hγ hκ hν hτ hξ hp hmesh

theorem sum_lt_le_bound (hν : 0 < ν) (hτ : 0 < τ) (hT : T = (z : ℝ) * ν) (hl : 1 ≤ l)
    (hlo : -(K : ℝ) * ν < edge T τ ν (l + 1)) (hhi : edge T τ ν l < (K : ℝ) * ν)
    (hγ : 0 < γ) (hκ : 0 < κ) (hξ : 0 < ξ)
    (hp : ξ ≤ (l : ℝ) * τ) (hmesh : ν ≤ τ / ξ) :
    ∑ i ∈ (S K).filter (fun i =>
      point ν K i + Band.roundedLog ν ((l : ℝ) * τ) < T ∧
      T ≤ point ν K i + Band.roundedLog ν ((↑(l + 1) : ℝ) * τ)),
      Offsets.mass γ κ m ν K i ≤ 2 * γ * τ / ξ := by
  rw [sum_lt_le hν hτ hT hl hlo hhi]
  exact mass_le hγ hκ hν hτ hξ hp hmesh

end
end Traffic.V2.ExactMass

#print axioms Traffic.V2.ExactMass.sum_le_lt
#print axioms Traffic.V2.ExactMass.sum_lt_le
#print axioms Traffic.V2.ExactMass.width_le
#print axioms Traffic.V2.ExactMass.mass_le
#print axioms Traffic.V2.ExactMass.sum_le_lt_bound
#print axioms Traffic.V2.ExactMass.sum_lt_le_bound
