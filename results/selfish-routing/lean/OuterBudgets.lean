import ShapeSeed

/-! Spend the strict slack in order. Increase P to lower
the sorting bill, then decrease the slope β, then increase S
after U is fixed. -/
namespace Traffic.V2.Dyadic.Shape
noncomputable section
open Filter Real DyadLaw LevelWeights
open scoped Topology
variable {ε x₀ y₀ : ℝ} {s : Shape}

def Budget (s : Shape) (ε x y : ℝ) := s.direct x y < ε ∧ s.own x y < s.goal ε

theorem Budget.stable (h : s.Budget ε x₀ y₀) {x y : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    ∀ᶠ i in atTop, s.Budget ε (x i) (y i) := by
  have hf (c : ℝ) : Tendsto (fun i => s.factor (x i) c * s.sort) atTop
      (𝓝 (s.factor x₀ c * s.sort)) :=
    ((hx.const_mul (2*c)).div_const (s.δ^2)).mul_const _
  have hr (F t : ℝ) : Tendsto (fun i => s.rate (y i) F t) atTop (𝓝 (s.rate y₀ F t)) :=
    hy.const_mul _
  have hd : Tendsto (fun i => s.direct (x i) (y i)) atTop (𝓝 (s.direct x₀ y₀)) :=
    (hf _).add (hr _ _)
  have ho : Tendsto (fun i => s.own (x i) (y i)) atTop (𝓝 (s.own x₀ y₀)) :=
    (((((hf _).const_add s.start).add (hr _ _)).const_add (Data.base s.t)).const_mul 2).add (hr _ _)
  exact (hd.eventually_lt_const h.1).and (ho.eventually_lt_const h.2)

theorem cost_limit (s : Shape) (P : ℝ) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 y₀)) :
    Tendsto (fun i => s.cost P (w i)) atTop (𝓝 (s.cost P y₀)) :=
  (((hw.const_mul 8).const_mul 12).mul_const (2*s.C)).const_mul (8*P)

theorem Budget.chooseP (h : s.Budget ε 0 0) :
    ∃ P : ℝ, 0 < P ∧ s.Budget ε (1/P) 0 := by
  obtain ⟨i,hi,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.stable recip_index tendsto_const_nhds)).exists
  exact ⟨i,by positivity,ht⟩

theorem Budget.chooseBeta (h : s.Budget ε x₀ 0) (P : ℝ) :
    ∃ β : ℝ, 0 < β ∧ s.Budget ε x₀ (s.cost P β) := by
  have he : s.cost P 0 = 0 := by unfold cost; ring
  have H := s.cost_limit P recip_index
  rw [he] at H
  obtain ⟨i,hi,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.stable tendsto_const_nhds H)).exists
  exact ⟨1/(i:ℝ),by positivity,ht⟩

theorem Budget.chooseS {P β : ℝ} (h : s.Budget ε x₀ (s.cost P β)) (U : ℕ) :
    ∃ S : ℕ, 0 < S ∧ s.Budget ε x₀ (s.cost P (β+s.X U/S)) := by
  have H := (recip_index.const_mul (s.X U)).const_add β
  rw [mul_zero,add_zero] at H
  obtain ⟨i,hi,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.stable tendsto_const_nhds (s.cost_limit P H))).exists
  refine ⟨i,hi,?_⟩
  rw [← mul_one_div]
  exact ht

end
end Traffic.V2.Dyadic.Shape

#print axioms Traffic.V2.Dyadic.Shape.Budget.stable
#print axioms Traffic.V2.Dyadic.Shape.Budget.chooseP
#print axioms Traffic.V2.Dyadic.Shape.Budget.chooseBeta
#print axioms Traffic.V2.Dyadic.Shape.Budget.chooseS
