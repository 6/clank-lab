import Gasull.Plane

/-! Proposition 2 of the paper, from its stated hypotheses. -/

open Real intervalIntegral

namespace Gasull

/-- The integral of `C P / u^3` is positive at every closed solution `u` of multiplier one.
Here `b = 1/r - r`, `lin a b k` is `M` and `quad a l` is `C`. -/
theorem multiplier_one {a b k l r : ℝ} (hr : 0 < r) (hb : b = 1/r - r) (hA : 0 < k*r + l)
    (hB : 0 < k/r - l) (hb0 : 0 < b) (hl : l < 0) {u P : ℝ → ℝ} (pu : ∀ t, 0 < u t)
    (du : ∀ t, HasDerivAt u (-a*u t - (b*cos t + (k + a*b)*sin t)
      - ((l - a)*sin t^2 - sin t*cos t)/u t) t)
    (per : ∀ t, u (t + 2*π) = u t)
    (h0 : ∫ t in (0:ℝ)..2*π, (-a + ((l - a)*sin t^2 - sin t*cos t)/u t^2) = 0)
    (pP : ∀ t, 0 < P t)
    (dP : ∀ t, HasDerivAt P ((-a + ((l - a)*sin t^2 - sin t*cos t)/u t^2)*P t) t) :
    0 < ∫ t in (0:ℝ)..2*π, ((l - a)*sin t^2 - sin t*cos t)*P t/u t^3 := by
  have hS : Sol a (lin a b k) (quad a l) u := ⟨pu, du, per⟩
  have hk : 0 < k := by
    have : 0 < k*(r + 1/r) := by
      have e : k*(r + 1/r) = k*r + k/r := by ring
      rw [e]; linarith
    exact pos_of_mul_pos_left this (by positivity)
  have hH : 0 < k/b + l := by
    have e : k + b*l = (k*r + l)/r - l*r := by rw [hb]; field_simp; ring
    have : 0 < k + b*l := by
      rw [e]; have := div_pos hA hr; have := mul_pos (neg_pos.2 hl) hr; linarith
    have e2 : k/b + l = (k + b*l)/b := by field_simp
    rw [e2]; positivity
  have O := hS.orbit hr hb
  let j := fun t => -a + quad a l t/u t^2
  have cj : Continuous j := continuous_const.add ((cont_quad a l).div (hS.cont.pow 2)
    fun t => (pow_pos (pu t) 2).ne')
  have pj : Function.Periodic j (2*π) := fun t => by simp only [j, quad_per, per]
  have eP := exp_solR (z := P) (g := j) cj dP
  have Pper : ∀ t, P (t + 2*π) = P t := fun t => by
    have h1 : ∫ x in t..(t + 2*π), j x = 0 := by
      rw [pj.intervalIntegral_add_eq t 0, zero_add]; exact h0
    rw [eP (t + 2*π), eP t, ← integral_add_adjacent_intervals (cj.intervalIntegrable 0 t)
      (cj.intervalIntegrable t (t + 2*π)), h1, add_zero]
  exact Neutral.curvature (u := u) (P := P)
    ⟨O, ⟨hb0, hk, hl, hH, O.ak_bound hb0 hk hl.le⟩, dP, pP, Pper⟩

/-- info: 'Gasull.multiplier_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms multiplier_one

end Gasull
