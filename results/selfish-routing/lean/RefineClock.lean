import RefineSlope

/-! With the slope grid fixed, there are only finitely many
pairs of possible events. All errors due to the clock mesh
can now be made small together. -/
namespace Traffic.V2.Dyadic.Plan.Slope
noncomputable section
open Real DyadLaw Filter Finset
open scoped Topology Classical
variable {p : Plan} {ε : ℝ} (s : p.Slope ε)

def T : Ticks where
  D := p.D
  H := s.H
  U := p.U
  hD := s.good.hD
  refinement := s.pos
  unit := le_trans (by decide : 1 ≤ 16) s.good.hU

def labels := (univ : Finset (Fin p.m)) ×ˢ Icc 2 s.T.L
def penalty := p.U * |2 * (2*(p.b*Data.base p.t+p.U*p.buffer)/s.T.τ)|
def pairs :=
  ((s.labels ×ˢ s.labels).card:ℝ) * (s.penalty *
    ((p.m:ℝ)*s.T.L*((2*((3*p.m:ℕ):ℝ)+1)*p.γ)))

structure Fine (x : ℝ) : Prop where
  unit : x ≤ 1
  mesh : x ≤ s.T.τ/100
  window : x ≤ s.T.τ/(s.ξ/2)
  width : ∀ l, 1 ≤ l → l ≤ s.T.L →
    ∀ γ κ m t : ℝ, 0 < γ → 0 < κ → WidthMass.Bounds γ κ m t s.T.τ x l
  clock : (10*(p.m:ℝ)+1) * x * (s.T.L * s.T.τ) < s.T.τ
  ties : p.m * ((p.κ+2*p.γ)*x) ≤ 1
  cover : p.m * x ≤ p.δ^2
  later : p.κ*((p.m:ℝ)+1)*x ≤ 1
  coverage : p.coverage + s.T.τ + ((p.U:ℝ)+2)*p.γ*x < ε
  direct : p.direct + s.T.τ*p.buffer + s.pairs*x < ε
  own : p.own + 2*s.pairs*x < log (p.δ/(8*p.r))*ε

theorem fine_eventually : ∀ᶠ x : ℝ in 𝓝[>] 0, s.Fine x := by
  have hτ := s.T.step_pos
  have hξ := s.hx
  have hd := s.good.hd
  have hc : p.coverage + s.T.τ < ε := s.cover
  have hl : p.direct + s.T.τ*p.buffer < ε := s.later
  obtain ⟨b,hb,h⟩ := WidthMass.exists_mesh hτ s.T.L
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(small_lt one_pos),
    (small_lt (by positivity : 0 < s.T.τ/100)),
    (small_lt (by positivity : 0 < s.T.τ/(s.ξ/2))),
    (small_lt hb),
    (small_linear ((10*(p.m:ℝ)+1)*(s.T.L*s.T.τ)) hτ),
    (small_linear (p.m*(p.κ+2*p.γ)) one_pos),
    (small_linear p.m (by positivity : 0 < p.δ^2)),
    (small_linear (p.κ*((p.m:ℝ)+1)) one_pos),
    (small_linear (((p.U:ℝ)+2)*p.γ) (sub_pos.mpr hc)),
    (small_linear s.pairs (sub_pos.mpr hl)),
    (small_linear (2*s.pairs) (sub_pos.mpr s.good.own))]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  intro hx
  exact ⟨h₁.le,h₂.le,h₃.le,h x hx h₄,by linarith only [h₅],by linarith only [h₆],
    h₇.le,h₈.le,by linarith only [h₉],by linarith only [h₁₀],by linarith only [h₁₁]⟩

theorem clock : ∃ R : ℕ, 0 < R ∧ s.Fine (ν p.N R p.δ) := by
  have hd := s.good.hd
  have hn := n_pos p.N
  have ht : ∀ᶠ x : ℝ in 𝓝 0, 0 < x → s.Fine x :=
    eventually_nhdsWithin_iff.mp s.fine_eventually
  obtain ⟨i,hi,h⟩ := small_mesh (p.δ^2) (2*n p.N) (by positivity) (by positivity) ht
  exact ⟨i,hi,h (ν_pos p.N hi hd)⟩

end
end Traffic.V2.Dyadic.Plan.Slope

#print axioms Traffic.V2.Dyadic.Plan.Slope.clock
