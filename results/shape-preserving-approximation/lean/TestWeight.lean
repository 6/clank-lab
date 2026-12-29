import JetCone

/- A fixed smooth weight with support strictly inside the flat interval. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KLPS

def bump : ContDiffBump (0 : ℝ) := ⟨1/128, 1/64, by norm_num, by norm_num⟩

def weight : Fn := bump.normed volume

lemma weight_support {x : ℝ} (h : weight x ≠ 0) : |x| < 1/64 := by
  have h' : x ∈ Function.support (bump.normed volume) := h
  rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h'
  exact h'

lemma weight_band (x : ℝ) (_ : x ∈ I) (h : weight x ≠ 0) : |x| ≤ radius := by
  unfold radius
  linarith [weight_support h]

lemma weight_jet_zero {x : ℝ} (hx : 1/64 < |x|) (i : ℕ) : D i weight x = 0 := by
  have he : weight =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact by_contra fun h => (weight_support h).not_ge (le_of_lt hy)
  unfold D
  rw [(he.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq he.eq_of_nhds,
    iteratedDerivWithin_const]
  simp

theorem weight_ok : Weight weight where
  smooth n := (bump.contDiff_normed (n := (n : ℕ∞))).contDiffOn
  left := weight_jet_zero (by norm_num)
  right := weight_jet_zero (by norm_num)
  nonneg x _ := bump.nonneg_normed x
  unit := by
    rw [intervalIntegral.integral_of_le ends, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact bump.integral_normed
    · intro x hx
      by_contra h
      obtain ⟨hl, hr⟩ := abs_lt.mp (weight_support h)
      exact hx ⟨by linarith, by linarith⟩

/-- Only the density of the approximating proxies is conditional. -/
def Construction (q : ℕ) : Prop :=
  ∃ B : ℕ → ℝ, (∀ r, 0 ≤ B r) ∧ DenseProxies weight q B (@curve q)

theorem claim_of_construction {q : ℕ} (h : Construction q) : Claim q := by
  obtain ⟨_, hB, hd⟩ := h
  exact main_of_inputs (inputs_of_proxies weight_ok weight_band hB hd)

theorem op9_of_construction {q : ℕ} (hq : 0 < q) (h : Construction q) : OP9 q :=
  op9_of_claim hq (claim_of_construction h)

end KLPS

#print axioms KLPS.weight_ok
#print axioms KLPS.claim_of_construction
#print axioms KLPS.op9_of_construction
