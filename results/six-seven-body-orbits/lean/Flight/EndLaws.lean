import Flight.Laws
import Flight.GapLaw

/-! # The two trajectory estimates with the ordinary-edge bound discharged -/

noncomputable section
namespace SixSeven.Flight
open NBody
open scoped Classical
set_option synthInstance.maxSize 4096
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T c C : ℝ}

theorem joint_ordinary : JointOrdinary hm :=
  fun e B i j l => Twin.joint_estimate (e.mass hm) i j l B (n-4)

theorem departures (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (hc : 0 < c) (hC : 0 < C) : DepartureEstimate hm M T c C :=
  departures_of_joint hm hα hl hM hT hc hC (joint_ordinary hm)

theorem departures_lifetime (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (hc : 0 < c) (hC : 0 < C) : LifetimeEstimate hm M T c C :=
  (both_of_ordinary hm hα hl hM hT hc hC fun d B hB =>
    Twin.ordinary_of_joint (d.mass_pos hm) hl (by have := d.card_merged; omega) hB
      (joint_ordinary hm d B)).2

theorem visits (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T) :
    VisitsEstimate hm M T :=
  visits_of_joint hm hα hl hM hT (joint_ordinary hm)

end SixSeven.Flight
