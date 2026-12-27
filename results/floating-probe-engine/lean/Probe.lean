import Probe.Tails

open MeasureTheory
noncomputable section
namespace Probe


/-- An equilibrium probe at chemical potential B, with each passive
heat current directed down its own temperature gradient. The signs are
weak, so the result includes zero links and even permits unrestricted
neutral heat exchange across a link at equal temperatures. -/
def ProbeLaw (L R B K H : ℝ) (y : Density) : Prop :=
  (∃ M : ℝ, 0 < M ∧ y = occupation M B ∧ 0 ≤ (M-L)*K ∧ 0 ≤ (R-M)*H) ∨
  (Step y B ∧ 0 ≤ K ∧ H ≤ 0)

/-- With d the direct density, u the L-to-M density, and v the M-to-R
density, impose zero net charge and zero net heat at M simultaneously.
For every positive generated power there is a two-terminal elastic
transmission at the SAME bias and power with at least this efficiency.
No assumption on the placement of the probe temperature, sign of the
bias, distribution of power between paths or convergence of integrals. -/
theorem engine_ceiling {nL nR nM : ℕ} {D U W y : Density} {L R V B K H F : ℝ}
    (ports : Ports D U W nL nR nM) (hL : 0 < L) (hR : L < R)
    (probe : ProbeLaw L R B K H y) (leak : 0 ≤ F) :
    let d := flow D (gap L 0 R V)
    let u := flow U (occupation L 0 - y)
    let v := flow W (y - occupation R V)
    mass u = mass v →
    heat u - B * mass u + K = heat v - B * mass v + H →
    0 < V * (mass d + mass u) →
    Dominates L R V (budget nL nR) (mass d + mass u) (heat d + (heat u + K) + F) := by
  dsimp only
  intro charge thermal power
  have hr := hL.trans hR
  have hd := regular_flow ports.direct hL hr 0 V
  rcases probe with ⟨M, hM, rfl, hk, hh⟩ | ⟨hs,hk,hh⟩
  · exact engine ports hL hR hM hd (regular_flow ports.upper hL hM 0 B)
      (regular_flow ports.lower hM hr B V) charge thermal hk hh leak power
  · exact engine_zero ports hL hR hs.lo hs.hi hd
      (((tails_fermi hL 0).diff hs.tails).transmit ports.upper)
      ((hs.tails.diff (tails_fermi hr V)).transmit ports.lower)
      charge thermal hk hh leak power

#print axioms engine_ceiling

end Probe
