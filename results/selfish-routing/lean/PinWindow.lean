import ClockIndex

/-! Offsets in the reverse crossing band. First work on the entire integer
clock, before restricting to atoms of the clipped law. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real Schedule Function
noncomputable section

variable (d : Data) (x : Fin d.g.m → ℕ) (j : ℕ) (a b : Keys.Label d.g.m)

private theorem pin_bounds (hb : b.1 < a.1) {r : ℝ} (hr : 0 < r)
    (hp : r ≤ b.2 * d.C.τ) (hP : b.2 * d.C.τ ≤ 3*r/2)
    (ht : log (2*r) ≤ keyTime d.C x j a - (j*d.C.ν)*b.1.val)
    (hT : keyTime d.C x j a - (j*d.C.ν)*b.1.val ≤ h d.C - d.δ^2)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hn : d.C.ν ≤ d.δ^2)
    (u : ℤ) (hu : u ∈ Ioc (d.tie x j b a)
      (d.tie x j b a + (a.1.val - b.1.val : ℕ))) :
    let z := ((u:ℝ) - d.clip) * d.C.ν
    0 ≤ z ∧ z ≤ 1 - log r ∧ z + Band.roundedLog d.C.ν (b.2*d.C.τ) ≤ h d.C := by
  dsimp only
  have hν := d.sizes.hν
  rw [mem_Ioc, Int.natCast_sub hb.le] at hu
  have hlo : (d.tie x j b a : ℝ) < u := by exact_mod_cast hu.1
  have hhi : (u:ℝ) ≤ d.tie x j b a + ((a.1.val:ℝ) - b.1.val) := by
    exact_mod_cast hu.2
  have hdiff : (u:ℝ) - d.tie x j b a ≤ d.g.m := by
    linarith only [hhi, Nat.cast_nonneg (α := ℝ) b.1.val,
      (show (a.1.val:ℝ) < d.g.m by exact_mod_cast a.1.isLt)]
  have hstep := (mul_le_mul_of_nonneg_right hdiff hν.le).trans hm
  have hpos := mul_pos (sub_pos.mpr hlo) hν
  have he :
      ((u:ℝ) - d.clip) * d.C.ν + Band.roundedLog d.C.ν (b.2*d.C.τ) =
        keyTime d.C x j a - (j*d.C.ν)*b.1.val +
          ((u:ℝ) - d.tie x j b a) * d.C.ν := by
    rw [d.at_clock, tie]
    simp only [position, height, Band.roundedLog, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast]
    ring
  have hy : ((u:ℝ) - d.clip) * d.C.ν + Band.roundedLog d.C.ν (b.2*d.C.τ) ≤
      h d.C := by linarith only [he, hstep, hT]
  obtain ⟨hlo', hhi'⟩ := Band.roundedLog_bounds hν (b.2*d.C.τ)
  refine ⟨?_, ?_, hy⟩
  · have h2 : 0 < 2*r := by positivity
    have gap : 1/4 ≤ log (2*r) - log (b.2*d.C.τ) :=
      le_trans ((le_div_iff₀ h2).mpr (by linarith only [hP]))
        (Band.log_gap (hr.trans_le hp) h2)
    have hsmall : d.δ^2 ≤ 1/4 := by nlinarith [d.hd, d.hs]
    linarith only [he, ht, hpos, gap, hhi', hn, hsmall]
  · have hh : h d.C ≤ 0 := by
      change log (1 - 2*d.δ) ≤ 0
      exact log_nonpos (by linarith [d.hs]) (by linarith [d.hd])
    linarith only [hy, hh, hlo', log_le_log hr hp]

/-- Every integer in the reverse band is strictly inside the support. -/
theorem pin_interior (hb : b.1 < a.1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : r ≤ b.2 * d.C.τ) (hP : b.2 * d.C.τ ≤ 3*r/2)
    (ht : log (2*r) ≤ keyTime d.C x j a - (j*d.C.ν)*b.1.val)
    (hT : keyTime d.C x j a - (j*d.C.ν)*b.1.val ≤ h d.C - d.δ^2)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hn : d.C.ν ≤ d.δ^2)
    (hc : 1 - log r < d.clip * d.C.ν)
    (u : ℤ) (hu : u ∈ Ioc (d.tie x j b a)
      (d.tie x j b a + (a.1.val - b.1.val : ℕ))) :
    0 < u ∧ u < 2 * (d.clip : ℤ) := by
  obtain ⟨hl, hh, _⟩ := d.pin_bounds x j a b hb hr hp hP ht hT hm hn u hu
  have hν := d.sizes.hν
  have hl' : (0:ℝ) < u := by
    apply (mul_lt_mul_iff_left₀ hν).mp
    linarith only [hl, hc, log_nonpos hr.le hr1]
  have hh' : (u:ℝ) < 2 * d.clip := by
    apply (mul_lt_mul_iff_left₀ hν).mp
    linarith only [hh, hc]
  exact ⟨by exact_mod_cast hl', by exact_mod_cast hh'⟩

/-- Updating the earlier coordinate admits its step at a non-hot offset.
This conclusion needs no additional clipping hypothesis. -/
theorem pin_window (hb : b.1 < a.1)
    (hD : d.C.D ≤ b.1.val) (hl : 2 ≤ b.2) (hL : b.2 ≤ d.C.L)
    {r : ℝ} (hr : 0 < r)
    (hp : r ≤ b.2 * d.C.τ) (hP : b.2 * d.C.τ ≤ 3*r/2)
    (ht : log (2*r) ≤ keyTime d.C x j a - (j*d.C.ν)*b.1.val)
    (hT : keyTime d.C x j a - (j*d.C.ν)*b.1.val ≤ h d.C - d.δ^2)
    (hm : d.g.m * d.C.ν ≤ d.δ^2) (hn : d.C.ν ≤ d.δ^2)
    (u : ℕ) (hu : (u:ℤ) ∈ Ioc (d.tie x j b a)
      (d.tie x j b a + (a.1.val - b.1.val : ℕ))) :
    0 ≤ d.C.X u ∧ d.C.X u ≤ 1 - log r ∧ ¬d.hot u ∧
      b ∈ E d.C (update x b.1 u) := by
  have hz := d.pin_bounds x j a b hb hr hp hP ht hT hm hn u hu
  simp only [Int.cast_natCast] at hz
  change 0 ≤ d.C.X u ∧ d.C.X u ≤ 1 - log r ∧
    d.C.X u + Band.roundedLog d.C.ν (b.2*d.C.τ) ≤ h d.C at hz
  refine ⟨hz.1, hz.2.1, ?_, (memE ..).mpr ⟨⟨hD, hl, hL⟩, ?_⟩⟩
  · have hh : h d.C ≤ log d.b := by
      change log (1 - 2*d.δ) ≤ log (1 - d.δ)
      exact log_le_log (by linarith [d.hs]) (by linarith [d.hd])
    exact not_lt.mpr ((sub_nonpos.mpr hh).trans hz.1)
  · rw [y, update_self]
    exact hz.2.2

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.pin_interior
#print axioms Traffic.V2.Dyadic.Data.pin_window
