import Flight.EndLaws
import Main.Reduction

open NBody Filter SixSeven
open scoped Topology
namespace SixSeven.VolumeReduction
theorem flight_kinematics [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hα : α = 1) : Last.Kinematics hm where
  hard w _ _ hf _ hv he := Flight.hard_pair w hm hα hf hv (by norm_num : (0:ℝ) < 0.3) he
  deriv w _ _ _ _ h ht := Flight.S_deriv w hm h ht

theorem full_exit_law [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hα : α = 1) (C T : ℝ) {η : ℝ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) : ExitLaw hm C T η :=
  Last.exit_law hm hα (flight_kinematics hm hα) C T hη
end SixSeven.VolumeReduction

noncomputable section
namespace SixSeven.VolumeReduction
open NBody Set Filter MeasureTheory

theorem flight_of_dyadic [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T C : ℝ} (hf : Flight.DepartureEstimate hm M T 0.3 C) : FlightBound hm M T C := by
  obtain ⟨η,D,hη,hd,h⟩ := hf
  refine ⟨fun v => Flight.rate hm 0.3 C v,η,D,hη,hd,?_⟩
  filter_upwards [h] with v hv
  constructor
  · intro w q u h
    exact Flight.le_rate hm 0.3 C v (d := w) (z := (q,u))
      ⟨h.pair,h.direction,h.slab.1,h.slab.2,h.separated,h.spin,
      ⟨h.positions.1,h.velocities.1,fun i hi => ⟨h.positions.2 i hi,h.velocities.2 i hi⟩⟩,
      h.hard,h.speed.1,h.speed.2⟩
  · intro z hz he τ ht q u hi hr
    simpa only [Flight.scale_zero] using hv z hz he τ q u ht hi hr 0

open Binding

/-- The last-crossing estimate needs no averaging, shell or entry estimate. -/
theorem crossings [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hα : α = 1) (hl : Low n Setting.d) {M T C : ℝ}
    (hM : 0 < M) (hT : 0 ≤ T) (hC : 0 < C)
    {η : ℝ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    CrossingEstimate hm cutoff M T C η :=
  crossings_of_flight hm hα
    (flight_of_dyadic hm (Flight.departures hm hα hl hM hT (by norm_num) hC))
    (full_exit_law hm hα C T hη)

end SixSeven.VolumeReduction
