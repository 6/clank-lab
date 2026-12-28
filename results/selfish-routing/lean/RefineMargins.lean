import RefineClip

/-! All three margin levels belong to the grid. The bound for
quadratic losses uses the product D times the fine step. -/
namespace Traffic.V2.Dyadic.Plan.Slope
noncomputable section
open DyadLaw
variable {p : Plan} {ε : ℝ} (s : p.Slope ε)

theorem margin_level (b : ℕ) (hb : b ≤ 3) :
    1 - (b:ℝ)*p.δ/4 ∈ (s.T.grid (n p.N)).S := by
  obtain ⟨j,hj,he⟩ := s.aligned
  have hH := s.pos
  have hbj := Nat.mul_le_mul hb hj
  have hl : 1 ≤ 4*s.H - b*j := by omega
  have hu : 4*s.H - b*j ≤ s.T.L :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ s.T.unit)
  have h := s.T.level (n p.N) _ hl hu
  have e : ((4*s.H - b*j:ℕ):ℝ)*s.T.τ = 1-(b:ℝ)*p.δ/4 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← he]
    change _ * (1/(4*(s.H:ℝ))) = _
    field_simp
  rw [e] at h
  exact h

theorem small : 2*s.T.s*p.U ≤ s.T.τ*p.t := by
  have h := mul_le_mul_of_nonneg_right s.good.room s.T.small_pos.le
  rw [← s.T.step]
  change _ ≤ (p.D:ℝ)*s.T.s*p.t
  linarith only [h]

theorem grid_small : s.T.s*p.m ≤ 1 := by
  have hD : 0 < (p.D:ℝ) := by exact_mod_cast s.good.hD
  apply le_of_mul_le_mul_left _ hD
  rw [← mul_assoc,show (p.D:ℝ)*s.T.s = s.T.τ from s.T.step,mul_one,mul_comm]
  exact s.grid

variable {s} (z : s.Mesh)

theorem Mesh.margins : z.d.MarginsOK p.K (p.J+5) p.L p.lo p.mid p.t := by
  have hd := s.good.hd
  refine ⟨s.good.fit,s.good.width,?_,?_,?_,s.good.top,?_,?_,?_,
    s.good.slack,s.good.pay,s.good.gap,s.small,s.grid_small⟩
  · change p.b ≤ p.lo
    unfold Plan.b lo
    linarith only [hd]
  · unfold lo mid
    linarith only [hd]
  · unfold mid t
    linarith only [hd]
  · change p.lo ∈ (s.T.grid (n p.N)).S
    simpa only [lo,Nat.cast_ofNat] using s.margin_level 3 (by decide)
  · rw [show p.mid = 1 - ((2:ℕ):ℝ)*p.δ/4 by unfold mid; push_cast; ring]
    exact s.margin_level 2 (by decide)
  · change p.t ∈ (s.T.grid (n p.N)).S
    simpa only [t,Nat.cast_one,one_mul] using s.margin_level 1 (by decide)

theorem Mesh.bill : z.a.BillOK p.K p.L p.W p.t p.v := by
  have h : 0 ≤ p.mark := by unfold mark; positivity
  refine ⟨s.good.funds_nn h,s.good.funds_nn zero_le_one,s.good.rare,?_⟩
  have hD : 0 < (p.D:ℝ) := by exact_mod_cast s.good.hD
  change (p.main+2*p.rare) * (((n p.N:ℝ)+(n p.N:ℝ)^2)*
    (4*p.γ/s.ξ * s.T.τ^2 * (4*p.funds 1) / (s.ξ/2))) ≤ s.T.s
  apply le_of_mul_le_mul_left _ hD
  rw [show (p.D:ℝ)*s.T.s = s.T.τ from s.T.step]
  calc
    _ = p.quadratic s.ξ * s.T.τ * s.T.τ := by unfold quadratic; ring
    _ ≤ _ := mul_le_of_le_one_left s.T.step_pos.le s.loss

end
end Traffic.V2.Dyadic.Plan.Slope

#print axioms Traffic.V2.Dyadic.Plan.Slope.Mesh.margins
#print axioms Traffic.V2.Dyadic.Plan.Slope.Mesh.bill
