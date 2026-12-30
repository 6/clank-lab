import Product
import Tail
import Density
import KernelTools
import KPoint
import ThreePoint
import MainTheorem

open MeasureTheory ProductWitness KissingSDP Filter Topology
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Appendix lemmas (Section 5 / Appendix A) -/

example {good bad tail ε budget : ℝ}
    (hg : 0 ≤ good) (ht : tail ≤ bad) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hb : 0 ≤ budget)
    (h : budget ≤ good + bad → 2 * bad ≤ ε * (good + bad)) :
    -budget ≤ ε * good - tail := by
  exact support_estimate hg ht he he' hb h

/-- info: 'ProductWitness.support_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProductWitness.support_estimate

example {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    (hc : Convex ℝ S) (hk : IsCompact S) {h : ℝ} (hh : 0 ≤ h)
    (hs : ∀ a : ι → ℝ, ∃ x ∈ S, -h * (∑ i, |a i|) ≤ ∑ i, a i * x i) :
    ∃ x ∈ S, ∀ i, |x i| ≤ h := by
  exact finite_separation hc hk hh hs

/-- info: 'ProductWitness.finite_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProductWitness.finite_separation

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T J : E →L[ℝ] E) {ρ : ℝ} (h : ‖T-J‖ ≤ ρ) (x y : E) :
    |⟪x, T y⟫ - ⟪x, J y⟫| ≤ ρ * ‖x‖ * ‖y‖ := by
  exact spectral T J h x y

/-- info: 'ProductWitness.spectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProductWitness.spectral

example {C t : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t) (hu : C ≤ 1+t)
    (q : ℕ) (hq : q*t ≤ 1/2) : C^q * (1-q*t) ≤ 1 := by
  exact product_control hc ht hu q hq

/-- info: 'ProductWitness.product_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProductWitness.product_control

example {C L ρ ε h : ℝ} {q : ℕ}
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hr : 0 ≤ ρ) (he : 0 ≤ ε) (hh : 0 ≤ h)
    (hh' : h ≤ 1/2) (hu : C*(1-h) ≤ 1+ε) (hr' : ρ*(1-h) ≤ h)
    (hm : L*h ≤ 1/4) (hq : (q : ℝ)*(ε+h) ≤ 1/4) :
    L*ρ*C^q ≤ 1 := by
  exact smallness hc hl hr he hh hh' hu hr' hm hq

/-- info: 'ProductWitness.smallness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProductWitness.smallness

example {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w f : X → ℝ) (L ρ K a pair : ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ K)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hsmall : L * ρ * K ≤ 1)
    (hi : Integrable (fun x => w x * (f x)^2) μ)
    (hi' : Integrable (fun x => (w x * f x)^2) μ)
    (hpair : (∫ x, w x * f x ∂μ)^2 - ρ * (∫ x, (w x * f x)^2 ∂μ) ≤ pair) :
    0 ≤ a^2 + 2*a*L*(∫ x, w x * f x ∂μ) +
        L*(∫ x, w x * (f x)^2 ∂μ) + L^2 * pair := by
  exact anchored w f L ρ K a pair hw hL hρ hsmall hi hi' hpair

/-- info: 'ProductWitness.anchored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProductWitness.anchored

/-! ### Main paper steps: `lem:tail`, `lem:density`, and `thm:main` -/

/-- info: 'KissingSDP.laplace_normLogMod_le_salmonVFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.laplace_normLogMod_le_salmonVFinite

/-- info: 'KissingSDP.signed_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.signed_concentration

/-- info: 'KissingSDP.gegenbauer_orth0_of_harmonics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.gegenbauer_orth0_of_harmonics

/-- info: 'KissingSDP.pair_density_existence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.pair_density_existence

/-- info: 'KissingSDP.F_S_pos_of_salmon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.F_S_pos_of_salmon

/-- info: 'KissingSDP.continuous_psd_uniform_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.continuous_psd_uniform_approx

/-- info: 'KissingSDP.caratheodory_measure_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.caratheodory_measure_compression

/-- info: 'KissingSDP.delsartePolyVal_eq_delsarteVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.delsartePolyVal_eq_delsarteVal

/-- info: 'KissingSDP.bo_product_anchored_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.bo_product_anchored_eq

/-- info: 'KissingSDP.bv_product_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.bv_product_feasible

/-- info: 'KissingSDP.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.main_theorem

/-- info: 'KissingSDP.slot_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.slot_restriction

/-- info: 'KissingSDP.local_boVal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.local_boVal_le

/-- info: 'KissingSDP.local_dlPrimalVal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.local_dlPrimalVal_le

/-- info: 'KissingSDP.local_dlDualVal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KissingSDP.local_dlDualVal_le
