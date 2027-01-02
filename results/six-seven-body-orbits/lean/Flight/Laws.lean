import Flight.FlightLaw
import Flight.TwoEdges

/-! # The two trajectory estimates from the joint ordinary-edge volume bound -/

noncomputable section
namespace SixSeven.Flight
open NBody
open scoped Classical
set_option synthInstance.maxSize 4096
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T c C : ℝ}

/-- Only instances on the physical merged mass vectors are used. -/
def JointOrdinary : Prop :=
  ∀ (d : Triple n) (B : ℝ) (i j l : d.Merged), JointOEstimate (d.mass hm) i j l B (n-4)

theorem departures_of_joint (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (hc : 0 < c) (hC : 0 < C) (ho : JointOrdinary hm) :
    DepartureEstimate hm M T c C :=
  departures_of_ordinary hm hα hl hM hT hc hC fun d B hB =>
    Twin.ordinary_of_joint (d.mass_pos hm) hl (by have := d.card_merged; omega) hB (ho d B)

theorem visits_of_joint (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (ho : JointOrdinary hm) : VisitsEstimate hm M T :=
  visits_of_departures hm hα hl hM hT fun _ _ hc hC =>
    departures_of_joint hm hα hl hM hT hc hC ho

end SixSeven.Flight
