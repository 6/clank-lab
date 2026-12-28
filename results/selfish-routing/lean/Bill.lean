import LevelWeights

/-! Per-row cost, with the three masses and the common step divided out.
The choice of estimate may depend on the entire row, including the three
coordinates just summed by parts. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open CurlSums

variable (s : Params)
def M := 4 * s.κ + 4
def O := 10 * s.U * ((8 * s.γ + 1) / s.c)
def C := AbsResponse.M s.γ s.κ + 10 * s.U * AbsResponse.A s.γ s.κ s.c

theorem M_nn : 0 ≤ s.M := by
  have := s.hk
  unfold M
  positivity

theorem O_nn : 0 ≤ s.O := by
  have := s.hg
  have := s.hc
  have := s.hU
  unfold O
  positivity

theorem C_nn : 0 ≤ s.C := by
  have := s.hg
  have := s.hk
  have := s.hc
  have := s.hU
  unfold C AbsResponse.M AbsResponse.A
  positivity

open scoped Classical in
def bill (light : Prop) (a b c : ℕ) (P Q : ℝ) : ℝ :=
  if s.Paid a ∧ s.Paid b ∧ s.Paid c then
    if light then
      (s.M * s.r c + s.O) * s.r a * s.r b * max 0 P +
      (s.M * s.r a + s.O) * s.r c * s.r b * max 0 Q +
      s.C * (max 0 (-P) + max 0 (-Q))
    else s.C * (|P| + |Q|)
  else 0

theorem bill_nn (light : Prop) (a b c : ℕ) (P Q : ℝ) :
    0 ≤ s.bill light a b c P Q := by
  have := s.C_nn
  have := s.M_nn
  have := s.O_nn
  have := (s.r_unit a).1
  have := (s.r_unit b).1
  have := (s.r_unit c).1
  unfold bill
  split_ifs <;> positivity

theorem pay {μ σ π : ℕ → ℝ} {a b c : ℕ} {light : Prop} {P Q : ℝ}
    (hμ : Cell s μ) (hσ : Cell s σ) (hπ : Cell s π)
    (ha : a ≤ s.L) (hb : b ≤ s.L) (hc : c ≤ s.L) (hs : light → s.p b ≤ s.U / 2) :
    terms (s.outerW μ) (s.midW σ) (s.outerW π) a b c P Q ≤
      s.τ * (μ a * σ b * π c) * s.bill light a b c P Q := by
  have ab := absolute hμ hσ hπ ha hb hc
  unfold bill
  split_ifs with h h'
  · have sg := signed hμ hσ hπ ha hb hc (hs h')
    refine (sg.terms_le (P := P) (Q := Q) ab).trans_eq ?_
    unfold M O C
    ring
  · exact (le_abs_self _).trans ((ab.abs_terms_le (P := P) (Q := Q)).trans_eq
      (mul_assoc _ _ _))
  · rw [terms_off μ σ π P Q h, mul_zero]

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.bill_nn
#print axioms Traffic.V2.LevelWeights.Params.pay
