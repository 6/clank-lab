import Profile

namespace KPR
open Filter Topology

theorem cusp_shift {z w : ℕ → ℂ} {t : ℂ}
    (pos : ∀ n, 0 < (z n).im)
    (small : Tendsto (fun n => (z n).im) atTop (𝓝 0))
    (dir : Tendsto (fun n => (Real.sqrt (z n).im : ℂ) / z n) atTop (𝓝 1))
    (offset : Tendsto (fun n => (w n - z n) / ((z n).im : ℂ)) atTop (𝓝 t)) :
    Tendsto (fun n => -1 / w n - -1 / z n) atTop (𝓝 t) := by
  have hs : Tendsto (fun n => (Real.sqrt (z n).im : ℂ)) atTop (𝓝 0) := by
    simpa using small.sqrt.ofReal
  have hz : ∀ n, z n ≠ 0 := by
    intro n hn
    simpa [hn] using pos n
  have hsquare (n : ℕ) :
      (Real.sqrt (z n).im : ℂ) ^ 2 = ((z n).im : ℂ) := by
    exact_mod_cast Real.sq_sqrt (pos n).le
  have hratio : Tendsto (fun n => w n / z n) atTop (𝓝 1) := by
    have h := ((offset.mul hs).mul dir).add (tendsto_const_nhds (x := (1 : ℂ)))
    simp only [mul_zero, zero_mul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hp := Complex.ofReal_ne_zero.mpr (pos n).ne'
    have hz' := hz n
    change (w n - z n) / ((z n).im : ℂ) * ↑(Real.sqrt (z n).im) *
      (↑(Real.sqrt (z n).im) / z n) + 1 = w n / z n
    field_simp
    rw [hsquare]
    ring
  have hw := hratio.eventually_ne one_ne_zero
  have h := ((offset.mul dir).mul dir).div hratio one_ne_zero
  simp only [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [hw] with n hn
  have hz' := hz n
  have hp := Complex.ofReal_ne_zero.mpr (pos n).ne'
  have hw' : w n ≠ 0 := by intro he; simp [he] at hn
  simp only [Pi.div_apply]
  field_simp
  rw [hsquare]
  ring

/-- Sufficient data along a single cusp sequence. The function H includes
the fixed unit phase. The term base absorbs the common polar contribution. -/
structure CuspData (U : Pair) where
  z : ℕ → ℂ
  H : ℂ → ℂ
  base : ℕ → ℂ
  pos : ∀ n, 0 < (z n).im
  small : Tendsto (fun n => (z n).im) atTop (𝓝 0)
  dir : Tendsto (fun n => (Real.sqrt (z n).im : ℂ) / z n) atTop (𝓝 1)
  hol : AnalyticOnNhd ℂ H (Metric.ball 0 1)
  nonconst : ∃ u ∈ Metric.ball (0 : ℂ) 1, H u ≠ H 0
  cont : ∀ t : ℝ, ContinuousAt H (t : ℂ)
  formula : ∀ (t : ℝ) (w : ℕ → ℂ),
    (∀ᶠ n in atTop, Near (z n) (w n) t) →
    Tendsto (fun n => (w n - z n) / ((z n).im : ℂ)) atTop (𝓝 (t : ℂ)) →
    Tendsto (fun n => U false (w n) - base n - H (-1 / w n - -1 / z n)) atTop (𝓝 0)

def CuspData.profile {U : Pair} (d : CuspData U) : Profile U where
  z := d.z
  H := d.H
  base := d.base
  A := fun _ => 1
  pos := d.pos
  small := d.small
  scale := fun _ => one_pos
  growth := by
    have hl := (Real.continuousAt_rpow_const (x := (0 : ℝ))
      (q := (1 : ℝ)/4) (Or.inr (by norm_num))).tendsto.comp d.small
    simpa [Function.comp_def, gap, Real.zero_rpow (by norm_num : (1 : ℝ)/4 ≠ 0)] using hl
  hol := d.hol
  nonconst := d.nonconst
  limit t w near hoff := by
    have h := (d.cont t).tendsto.comp (cusp_shift d.pos d.small d.dir hoff)
    have h' := (d.formula t w near hoff).add h
    simpa [Function.comp_def] using h'

#print axioms CuspData.profile
end KPR
