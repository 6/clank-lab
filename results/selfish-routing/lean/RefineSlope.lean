import Plan

/-! Choose the height cutoff, then the slope step. Every
subsequent clock refinement can use these same slope levels. -/
namespace Traffic.V2.Dyadic.Plan
noncomputable section
open Real DyadLaw Filter
open scoped Topology

theorem small_linear (A : ℝ) {B : ℝ} (h : 0 < B) :
    ∀ᶠ x : ℝ in 𝓝 0, A*x < B :=
  ((tendsto_const_nhds (x := A)).mul (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).eventually_lt_const
    (by simpa only [mul_zero] using h : A*0 < B)

theorem small_lt {B : ℝ} (h : 0 < B) : ∀ᶠ x : ℝ in 𝓝 0, x < B :=
  (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).eventually_lt_const h

theorem small_mesh (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {P : ℝ → Prop}
    (he : ∀ᶠ x : ℝ in 𝓝 0, P x) : ∃ i : ℕ, 0 < i ∧ P (a/(b*i)) := by
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := he.exists_Ioo_subset
  obtain ⟨i,hi⟩ := exists_nat_gt (a/(u*b))
  have hi' : 0 < (i:ℝ) := (by positivity : 0 < a/(u*b)).trans hi
  have hi'' := (div_lt_iff₀ (by positivity : 0 < u*b)).mp hi
  refine ⟨i, by exact_mod_cast hi', sub ⟨hl.trans (by positivity), ?_⟩⟩
  rw [div_lt_iff₀ (by positivity : 0 < b*i)]
  linarith only [hi'']

variable (p : Plan)
def step (H : ℕ) := 1/(4*(H:ℝ))
def quadratic (ξ : ℝ) :=
  (p.main + 2*p.rare) * (((n p.N:ℝ)+(n p.N:ℝ)^2) *
    (4*p.γ/ξ * (4*p.funds 1) / (ξ/2))) * p.D
def safe := exp (log p.r - p.δ^2 - 20 * log (n p.N) - 1)

structure Slope (ε : ℝ) where
  good : p.Good ε
  ξ : ℝ
  hx : 0 < ξ
  xc : 4*ξ ≤ p.c
  level : 4*ξ ≤ p.safe
  window : 2*ξ ≤ p.floor
  H : ℕ
  pos : 0 < H
  aligned : ∃ j : ℕ, j ≤ H ∧ p.δ * H = (j:ℝ)
  cutoff : 32 * (1+p.γ+p.κ) * step H ≤ ξ
  fine : step H ≤ p.δ^2
  step_r : step H ≤ p.r/6
  narrow : step H ≤ p.δ^3
  grid : (p.m:ℝ) * step H ≤ p.D
  onset : p.A + log (4*step H / p.δ^2) + 1 + p.δ^2 ≤ log p.δ
  loss : p.quadratic ξ * step H ≤ 1
  cover : p.coverage + step H < ε
  later : p.direct + step H * p.buffer < ε

variable {p} {ε : ℝ}
theorem Good.slope (h : p.Good ε) : Nonempty (p.Slope ε) := by
  have hd := h.hd
  have hD := h.hD
  have hr := h.hr
  have hc : 0 < p.c := by unfold c; positivity
  have hs : 0 < p.safe := exp_pos _
  let ξ := min (min p.c p.safe) p.floor / 4
  have hξ : 0 < ξ := by have := h.floor_pos; unfold ξ; positivity
  have hm : 4*ξ ≤ min (min p.c p.safe) p.floor := by unfold ξ; exact le_of_eq (by ring)
  obtain ⟨a,ha,he⟩ := h.denom
  let U := exp (log p.δ-p.A-1-p.δ^2)
  have hu : 0 < U := exp_pos _
  have ht : ∀ᶠ x : ℝ in 𝓝 0,
      32*(1+p.γ+p.κ)*x < ξ ∧ x < p.δ^2 ∧ x < p.r/6 ∧ x < p.δ^3 ∧
      (p.m:ℝ)*x < p.D ∧ 4*x < U*p.δ^2 ∧ p.quadratic ξ*x < 1 ∧
      p.coverage + x < ε ∧ p.direct + x*p.buffer < ε := by
    filter_upwards [small_linear (32*(1+p.γ+p.κ)) hξ,
      small_lt (by positivity : 0 < p.δ^2), small_lt (by positivity : 0 < p.r/6),
      small_lt (by positivity : 0 < p.δ^3),
      small_linear p.m (by positivity : 0 < (p.D:ℝ)),
      small_linear 4 (by positivity : 0 < U*p.δ^2),
      small_linear (p.quadratic ξ) one_pos, small_lt (sub_pos.mpr h.cover),
      small_linear p.buffer (sub_pos.mpr h.later)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1,h2,h3,h4,h5,h6,h7,by linarith only [h8],by linarith only [h9]⟩
  obtain ⟨j,hj,H⟩ := small_mesh 1 (4*a) one_pos (by positivity) ht
  simp only [show 1/(4*(a:ℝ)*j) = step (a*j) by rw [step,Nat.cast_mul,mul_assoc]] at H
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := H
  refine ⟨⟨h,ξ,hξ,(hm.trans (min_le_left ..)).trans (min_le_left ..),
    (hm.trans (min_le_left ..)).trans (min_le_right ..),
    by linarith only [hm.trans (min_le_right ..),hξ],
    a*j,Nat.mul_pos ha hj,⟨j,Nat.le_mul_of_pos_left _ ha,?_⟩,
    h1.le,h2.le,h3.le,h4.le,h5.le,?_,h7.le,h8,h9⟩⟩
  · rw [Nat.cast_mul,← mul_assoc,he,one_mul]
  · have hh : 4*step (a*j)/p.δ^2 < U := (div_lt_iff₀ (by positivity)).mpr h6
    have hlog := Real.log_lt_log (by unfold step; positivity) hh
    unfold U at hlog
    rw [Real.log_exp] at hlog
    linarith only [hlog]

end
end Traffic.V2.Dyadic.Plan

#print axioms Traffic.V2.Dyadic.Plan.Good.slope
