import RefineClock

/-! Select a common clipping threshold and instantiate the actual
schedule, its screen and the scale for the row tests. -/
namespace Traffic.V2.Dyadic.Plan.Slope
noncomputable section
open Real DyadLaw Filter
variable {p : Plan} {ε : ℝ} (s : p.Slope ε)

structure Mesh where
  R : ℕ
  hR : 0 < R
  fine : s.Fine (ν p.N R p.δ)
  clip : ℕ
  large : 2 < clip * ν p.N R p.δ
  low : 1-log p.r < clip * ν p.N R p.δ
  inside : p.A+1 < clip * ν p.N R p.δ
  left : log p.U - log (2*p.c) - (-p.δ/4) < clip * ν p.N R p.δ
  right : -log s.T.τ < clip * ν p.N R p.δ

theorem mesh : Nonempty s.Mesh := by
  obtain ⟨R,hR,h⟩ := s.clock
  have hv := ν_pos p.N hR s.good.hd
  let A := max (max (2:ℝ) (1-log p.r)) (p.A+1)
  let B := max (log p.U-log (2*p.c)-(-p.δ/4)) (-log s.T.τ)
  obtain ⟨i,hi⟩ := exists_nat_gt (max A B / ν p.N R p.δ)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp ((div_lt_iff₀ hv).mp hi)
  obtain ⟨hc,hd⟩ := max_lt_iff.mp ha
  exact ⟨⟨R,hR,h,i,(max_lt_iff.mp hc).1,(max_lt_iff.mp hc).2,hd,
    (max_lt_iff.mp hb).1,(max_lt_iff.mp hb).2⟩⟩

variable {s}
namespace Mesh
variable (z : s.Mesh)

def X := Offsets.point (ν p.N z.R p.δ) z.clip
def d : Data where
  T := s.T
  N := p.N
  R := z.R
  M := p.M
  clip := z.clip
  δ := p.δ
  κ := p.κ
  η := p.η
  hR := z.hR
  hd := s.good.hd
  hs := s.good.small
  hκ := s.good.kappa
  hη := s.good.hη.le
  fine := s.fine
  screen := Windows.screen p.m p.K p.M p.J
    (fun v => z.X v < log (1-2*p.δ) - log (p.U/(2:ℝ)) ∨ 20*log (n p.N) < z.X v)
    (fun v => z.X v < log (1-2*p.δ) - log p.b)
    (fun v => 0 ≤ z.X v ∧ z.X v ≤ p.δ/4)
  χ := fun v => Ramp.χ p.δ (z.X v)
  weight := fun _ => ⟨Ramp.χ_nonneg ..,Ramp.χ_le_one ..⟩
  core := fun _ hv => Ramp.χ_core s.good.hd hv.1 hv.2

theorem screen : z.d.screen = Windows.screen z.d.g.m p.K z.d.M p.J
    z.d.outer z.d.hot z.d.central := rfl

theorem cap (s : p.Slope ε) : p.c ≤ 1 := by
  unfold Plan.c
  linarith only [s.good.start,s.good.small]

def a : z.d.Scale where
  ξ := s.ξ
  c := p.c
  hx := s.hx
  small := s.cutoff
  xc := s.xc
  cu := show 4*p.c ≤ (p.U:ℝ) by linarith only [s.good.cap,cap s]

theorem regular : z.a.regular :=
  ⟨⟨z.left,z.right⟩,fun t l hl hL =>
    z.fine.width l hl hL _ _ _ t s.good.gamma s.good.kappa⟩

theorem window : z.a.Window p.W p.v :=
  ⟨z.regular,s.good.cap,z.fine.window,s.good.hW,s.good.hv,s.window,s.good.power⟩

theorem near : z.a.Near p.K p.J p.r p.A := by
  have hk : p.K ≤ z.d.g.m := by
    change p.K ≤ p.D + n p.N
    have := s.good.fit
    omega
  have hc : 4*p.c ≤ p.r := by unfold Plan.c; linarith only [s.good.hr]
  have hf : 4*s.ξ ≤ exp (log p.r - p.δ^2 - 20*log (n p.N) - ν p.N z.R p.δ) :=
    s.level.trans (exp_le_exp.mpr (sub_le_sub_left z.fine.unit _))
  refine ⟨⟨rfl,⟨z.d.sizes.hν,z.fine.clock⟩,s.step_r,s.good.start.le,z.fine.mesh,s.narrow,
    s.good.hκ,one_lt_two.trans z.large,z.low,?_,s.good.cap,
    z.d.screens_of_windows hk z.screen,rfl,rfl,rfl⟩,z.regular,z.fine.ties,hc,rfl,hf,
    z.d.offsetRange s.good.hN s.good.hU z.screen rfl,z.inside⟩
  change 2*p.c ≤ p.r
  unfold Plan.c
  linarith only [s.good.hr]

end Mesh
end
end Traffic.V2.Dyadic.Plan.Slope

#print axioms Traffic.V2.Dyadic.Plan.Slope.mesh
#print axioms Traffic.V2.Dyadic.Plan.Slope.Mesh.window
#print axioms Traffic.V2.Dyadic.Plan.Slope.Mesh.near
