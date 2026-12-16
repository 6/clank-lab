import Visit
import Tail

/- Interface between the analytic tail, the two exact finite sums and
   the walk comparison. No hypothesis on either infinite tail is needed. -/
namespace Rotor.Five
open Real Set
noncomputable section

variable {I : Type} (D : Data I)

/-- Two finite sums, plus the comparison with dimension five obtained
by Jensen and the moment expansion. The prefix includes index 0 for g
and starts at index 1 for M. -/
structure Returns (g M : ℝ) : Prop where
  partialSums : ∃ u v : ℝ, u ≤ 1156292/1000000 ∧ v ≤ 582443/1000000 ∧
    g ≤ u + (∑' n, remainder n) ∧ M ≤ v + (∑' n, weighted n)
  lower : 1 ≤ g ∧ 0 ≤ M

theorem Returns.bounds {g M : ℝ} (h : Returns g M) :
    (1 ≤ g ∧ g ≤ 29/25) ∧ (0 ≤ M ∧ M ≤ 2/3) := by
  obtain ⟨u,v,hu,hv,gu,mv⟩ := h.partialSums
  obtain ⟨⟨_,mw⟩,⟨_,gr⟩⟩ := gaussian_tails
  exact ⟨⟨h.lower.1, by linarith⟩, ⟨h.lower.2, by linarith⟩⟩

/-- E i is the mean of H(J_i) under the completed-walk law.
The derivative here is that of the mass before taking its logarithm. -/
structure MassResponse (p : I) (t : ℝ) where
  E : ℕ → ℝ
  derivative : HasDerivAt (fun z => exp (D.logWeight p z))
    (exp (D.logWeight p t) * ((D.len p : ℝ) + E (D.len p + 1) - E 0)) t
  difference : ∀ i ≤ D.len p, D.drop p t i = E i - E (i+1)

theorem log_response {p : I} {t : ℝ} (h : MassResponse D p t) :
    HasDerivAt (D.logWeight p)
      ((D.len p : ℝ) - ∑ i ∈ Finset.range (D.len p + 1), D.drop p t i) t := by
  have e : ∑ i ∈ Finset.range (D.len p + 1), D.drop p t i = h.E 0 - h.E (D.len p+1) := by
    rw [← Finset.sum_range_sub']
    exact Finset.sum_congr rfl (fun i hi => h.difference i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have l := h.derivative.log (Real.exp_pos _).ne'
  simp only [Real.log_exp, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] at l
  rw [e, show (D.len p : ℝ) - (h.E 0 - h.E (D.len p + 1)) =
    D.len p + h.E (D.len p + 1) - h.E 0 by ring]
  exact l

structure LocalInputs (a b : ℝ) : Prop where
  start : D.a = log a
  finish : D.b = log (min b (5*a/3))
  returns : Returns D.g D.M
  distance : ∀ p, D.r ≤ D.len p
  first : HasSum (fun p => exp (D.logWeight p D.a)) D.A
  last : HasSum (fun p => exp (D.logWeight p D.b)) D.B
  two_sites : 2 * D.B ^ 2 ≤ D.M
  masses : ∀ p t, t ∈ Icc D.a D.b → Nonempty (MassResponse D p t)
  visits : ∀ p t, t ∈ Ioo D.a D.b → ∀ i ≤ D.len p,
    Nonempty (Visit D.g D.M (D.drop p t i) (D.defect p t i))

theorem certified_comparison {a b : ℝ} (ha : 0 < a) (hab : a < b) (h : LocalInputs D a b) :
    D.A ≤ exp (-(2/5) * min (log (b/a)) (log (5/3)) * D.r) := by
  have hb : 0 < b := ha.trans hab
  have hc : a < min b (5*a/3) := lt_min hab (by linarith)
  have gap : D.a < D.b := by
    rw [h.start, h.finish]
    exact Real.log_lt_log ha hc
  have span : D.b - D.a = min (log (b/a)) (log (5/3)) := by
    rw [h.start, h.finish, ← Real.log_div (ha.trans hc).ne' ha.ne']
    rcases le_total b (5*a/3) with hi | hi
    · rw [min_eq_left hi, min_eq_left (Real.log_le_log (by positivity)
        (show b/a ≤ 5/3 by apply (div_le_iff₀ ha).mpr; linarith))]
    · rw [min_eq_right hi, min_eq_right (Real.log_le_log (by norm_num)
        (show 5/3 ≤ b/a by apply (le_div_iff₀ ha).mpr; linarith))]
      congr 1
      field_simp
  have short : exp (D.b - D.a) ≤ 5/3 := by
    rw [span]
    exact (Real.exp_le_exp.mpr (min_le_right _ _)).trans_eq (Real.exp_log (by norm_num))
  rw [← span]
  apply comparison_of_visits
  refine ⟨gap, short, h.returns.bounds.1, h.returns.bounds.2, h.distance, h.first, h.last,
    h.two_sites, ?_, h.visits⟩
  intro p t ht
  obtain ⟨H⟩ := h.masses p t ht
  exact log_response D H

#print axioms certified_comparison

end
end Rotor.Five
