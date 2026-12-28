import ReplayParent
import ReplayAvg
import TailScreen

/-! Use the same lower bound for the resampling probability in
both coordinates. The shift is zero for crossings and one for drops. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Schedule Real Finset
variable {d : Data} {a : Scale d} {r : ℝ} {K J : ℕ}

structure Scale.Replay (a : Scale d) (K J : ℕ) (r : ℝ) : Prop where
  cutoff : d.χ = fun u => Ramp.χ d.δ (d.C.X u)
  fine : fineClock d.C
  step : d.C.τ ≤ r/6
  small : 8*r ≤ d.δ
  mesh : d.C.ν ≤ d.C.τ/100
  narrow : d.C.τ ≤ d.δ^3
  tail : 1/d.δ^2 ≤ d.κ
  clip : 1 < d.clip*d.C.ν
  low : 1 - log r < d.clip*d.C.ν
  floor : 2*a.c ≤ r
  cap : 16 ≤ a.params.U
  short : d.screens K J
  high : d.screen.high = d.hot
  long : d.screen.long = Windows.family d.g.m d.M
  anchor : d.screen.anchor = d.central

namespace Scale.Replay
variable (H : a.Replay K J r)

include H in
theorem pos : 0 < r := by linarith only [d.sizes.ht,H.step]

include H in
theorem log_nn : 0 ≤ log (d.δ/(8*r)) :=
  log_nonneg ((one_le_div (mul_pos (by norm_num) H.pos)).mpr H.small)

include H in
theorem grid (T V : ℝ) (o : ℕ) (S R : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (G : ℕ → ℕ → ℝ) (hg : ∀ c ∈ d.P.S, ∀ b ∈ d.P.S, 0 ≤ G c b)
    (cover : ∀ q ∈ S, ∀ u ∈ R, 0 < f q u →
      d.Interior r T (q+o) ∧ d.Interior r V u ∧
      ∀ c ∈ d.replay T (q+o), ∀ b ∈ d.replay V u, f q u ≤ G c b) :
    d.payRate r * (d.payRate r * ∑ q ∈ S, ∑ u ∈ R, f q u) ≤
      d.P.avg (fun c => d.P.avg (G c)) := by
  refine d.P.price_boxes (d.payRate_pos r)
    (fun c => a.params.clockLevel true T (d.C.X c) - o)
    (fun b => a.params.clockLevel true V (d.C.X b))
    f G hg (fun q => d.replay T (q+o)) (d.replay V) ?_
  intro q hq u hu hf
  obtain ⟨hx,hy,h⟩ := cover q hq u hu hf
  refine ⟨hx.replay_mass H.pos H.tail H.clip H.low H.narrow H.mesh,?_,
    hy.replay_mass H.pos H.tail H.clip H.low H.narrow H.mesh,?_,h⟩
  · intro c hc
    exact ⟨(mem_filter.mp hc).1,by rw [hx.clock a true H.mesh hc,Nat.add_sub_cancel]⟩
  · intro b hb
    exact ⟨(mem_filter.mp hb).1,hy.clock a true H.mesh hb⟩

end Scale.Replay
end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.log_nn
#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.grid
