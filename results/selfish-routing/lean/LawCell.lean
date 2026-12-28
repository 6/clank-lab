import LevelWeights
import ExactMass
import Law

/-! Push a clipped offset law onto levels. Only the interior fibers need clock tests. -/
namespace Traffic.V2.LawCell
noncomputable section
open Finset LevelWeights WidthMass

variable (s : Params) (K : ℕ) (lev : ℕ → ℕ)

/-- The mass of one level, including all offsets mapped there by clipping. -/
def μ (l : ℕ) : ℝ :=
  ∑ i ∈ (Offsets.S K).filter (fun i => lev i = l), Offsets.mass s.γ s.κ s.m s.ν K i

theorem μ_nonneg (l : ℕ) : 0 ≤ μ s K lev l :=
  sum_nonneg fun _ hi => Offsets.mass_nonneg s.hg s.hk s.hn (mem_filter.mp hi).1

variable (hr : ∀ i ∈ Offsets.S K, 1 ≤ lev i ∧ lev i ≤ s.L)
include hr in
theorem μ_zero : μ s K lev 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  obtain ⟨hi, h⟩ := mem_filter.mp hi
  exact absurd h (Nat.ne_of_gt (hr i hi).1)

include hr in
theorem sum_mul_eq (f : ℕ → ℝ) :
    ∑ l ∈ range (s.L + 1), μ s K lev l * f l =
      ∑ i ∈ Offsets.S K, Offsets.mass s.γ s.κ s.m s.ν K i * f (lev i) := by
  have hmap : ∀ i ∈ Offsets.S K, lev i ∈ range (s.L + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hr i hi).2)
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hmap
    (fun i => Offsets.mass s.γ s.κ s.m s.ν K i * f (lev i)))
  refine sum_congr rfl fun l _ => ?_
  rw [μ, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

def law : Law ℕ where
  S := range (s.L + 1)
  μ := μ s K lev
  prob l _ := μ_nonneg s K lev l
  mass := by
    have h := sum_mul_eq s K lev hr (fun _ => 1)
    simpa only [mul_one, Offsets.sum_mass] using h

theorem avg (f : ℕ → ℝ) :
    (law s K lev hr).avg f =
      ∑ i ∈ Offsets.S K, Offsets.mass s.γ s.κ s.m s.ν K i * f (lev i) :=
  sum_mul_eq s K lev hr f

variable {s K lev} {T : ℝ} {z : ℤ}

/-- Two adjacent interior fibers give a cell at a common clock time. -/
theorem cell_of_interior
    (hb : ∀ t l, 1 ≤ l → l ≤ s.L → Bounds s.γ s.κ s.m t s.τ s.ν l)
    (hc : 2 * s.c ≤ Real.exp (T - s.m - s.ν))
    (hm : ∀ l, 2 ≤ l → l < s.L →
      μ s K lev l = WidthMass.mass s.γ s.κ s.m T s.τ s.ν l) :
    Cell s (μ s K lev) := by
  refine ⟨fun l _ => μ_nonneg s K lev l, T, hc, ?_⟩
  intro l hl hL
  exact ⟨hb T l (by omega) (by omega), hm l hl (by omega), hm (l + 1) (by omega) (by omega)⟩

/-- Only the two cuts used by each interior level must avoid clipping. -/
def Unclipped (s : Params) (K : ℕ) (T : ℝ) : Prop :=
  ∀ l, 1 ≤ l → l < s.L →
    -(K : ℝ) * s.ν < edge T s.τ s.ν (l + 1) ∧ edge T s.τ s.ν l < (K : ℝ) * s.ν

/-- Weak lower test. Both CDF cuts advance by one tick. -/
theorem cell_le_lt
    (hb : ∀ t l, 1 ≤ l → l ≤ s.L → Bounds s.γ s.κ s.m t s.τ s.ν l)
    (hT : T = (z : ℝ) * s.ν) (hc : 2 * s.c ≤ Real.exp (T - s.m - s.ν))
    (he : Unclipped s K T)
    (hlev : ∀ i ∈ Offsets.S K, ∀ l, 2 ≤ l → l < s.L →
      (lev i = l ↔
        Offsets.point s.ν K i + Band.roundedLog s.ν ((l : ℝ) * s.τ) ≤ T ∧
        T < Offsets.point s.ν K i + Band.roundedLog s.ν ((↑(l + 1) : ℝ) * s.τ))) :
    Cell s (μ s K lev) := by
  have hc' : 2 * s.c ≤ Real.exp (T + s.ν - s.m - s.ν) :=
    hc.trans (Real.exp_le_exp.mpr (by linarith only [s.hn]))
  apply cell_of_interior hb hc'
  intro l hl hL
  obtain ⟨hlo, hhi⟩ := he l (by omega) hL
  rw [← ExactMass.sum_le_lt s.hn s.ht hT (by omega) hlo hhi]
  exact sum_congr (filter_congr fun i hi => hlev i hi l hl hL) fun _ _ => rfl

/-- Strict lower test. The CDF cuts use the original clock. -/
theorem cell_lt_le
    (hb : ∀ t l, 1 ≤ l → l ≤ s.L → Bounds s.γ s.κ s.m t s.τ s.ν l)
    (hT : T = (z : ℝ) * s.ν) (hc : 2 * s.c ≤ Real.exp (T - s.m - s.ν))
    (he : Unclipped s K T)
    (hlev : ∀ i ∈ Offsets.S K, ∀ l, 2 ≤ l → l < s.L →
      (lev i = l ↔
        Offsets.point s.ν K i + Band.roundedLog s.ν ((l : ℝ) * s.τ) < T ∧
        T ≤ Offsets.point s.ν K i + Band.roundedLog s.ν ((↑(l + 1) : ℝ) * s.τ))) :
    Cell s (μ s K lev) := by
  apply cell_of_interior hb hc
  intro l hl hL
  obtain ⟨hlo, hhi⟩ := he l (by omega) hL
  rw [← ExactMass.sum_lt_le s.hn s.ht hT (by omega) hlo hhi]
  exact sum_congr (filter_congr fun i hi => hlev i hi l hl hL) fun _ _ => rfl

end
end Traffic.V2.LawCell

#print axioms Traffic.V2.LawCell.μ_nonneg
#print axioms Traffic.V2.LawCell.μ_zero
#print axioms Traffic.V2.LawCell.sum_mul_eq
#print axioms Traffic.V2.LawCell.law
#print axioms Traffic.V2.LawCell.avg
#print axioms Traffic.V2.LawCell.cell_of_interior
#print axioms Traffic.V2.LawCell.cell_le_lt
#print axioms Traffic.V2.LawCell.cell_lt_le
