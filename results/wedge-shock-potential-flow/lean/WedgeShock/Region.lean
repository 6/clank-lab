import WedgeShock.Polar

/-! # The flow region near the vertex and the axis segment `P₂P₃` (Step 4) -/

open Set Filter Topology Complex

namespace WedgeShock

/-- Raw data of one reflected flow near the wedge vertex `P₃ = 0`.
`θ` is the wedge angle; in coordinates `(T,S)` along and normal to the upper wedge side the
reflected shock is `S = f T`; `foot` is the distance from `P₃` to the point `P₂ = (-foot, 0)`
where the shock meets the symmetry axis; `φ` is the pseudo-potential minus the constant
`φ₁(P₃)`, reflected evenly in the axis. The structure itself carries no property. -/
structure Flow where
  θ : ℝ
  f : ℝ → ℝ
  foot : ℝ
  φ : ℂ → ℝ

/-- Coordinate along the wedge side, after folding the plane onto the upper half. -/
noncomputable def coordT (θ : ℝ) (x : ℂ) : ℝ := x.re * Real.cos θ + |x.im| * Real.sin θ

/-- Coordinate normal to the wedge side, after folding the plane onto the upper half. -/
noncomputable def coordS (θ : ℝ) (x : ℂ) : ℝ := -(x.re * Real.sin θ) + |x.im| * Real.cos θ

/-- The reflected flow region: outside the closed wedge, downstream of the foot of the shock and
below the shock graph. In the upper half plane this is
`{max (0, -T tan θ) ≤ S, 0 < S < f T}`: the axis is interior after reflection. -/
def region (F : Flow) : Set ℂ :=
  {x | 0 < coordS F.θ x ∧ -(F.foot * Real.cos F.θ) < coordT F.θ x ∧ coordS F.θ x < F.f (coordT F.θ x)}

/-- The point `P₂`. -/
noncomputable def footPt (F : Flow) : ℂ := ((-F.foot : ℝ) : ℂ)

/-- What the graph structure says about one flow near the vertex: over `T(P₂) < T < δ` the shock
graph lies strictly above the wedge side (`T ≥ 0`) and above the symmetry axis (`T < 0`). -/
def GraphAt (δ : ℝ) (F : Flow) : Prop :=
  ∀ T, -(F.foot * Real.cos F.θ) < T → T < δ → max 0 (-(T * Real.tan F.θ)) < F.f T

/-- The open segment `P₂P₃` of the symmetry axis. -/
def axisSeg (F : Flow) : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Ioo (-F.foot) 0

variable {F : Flow}

theorem isPreconnected_axisSeg (F : Flow) : IsPreconnected (axisSeg F) :=
  isPreconnected_Ioo.image _ continuous_ofReal.continuousOn

/-- After even reflection the open segment is interior to the flow region. -/
theorem axisSeg_subset_region {δ : ℝ} (hg : GraphAt δ F) (h0 : 0 < F.θ) (h1 : F.θ < Real.pi / 2)
    (hδ : 0 < δ) : axisSeg F ⊆ region F := by
  have hc : 0 < Real.cos F.θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin F.θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have hT : coordT F.θ (t : ℂ) = t * Real.cos F.θ := by simp [coordT]
  have hS : coordS F.θ (t : ℂ) = -(t * Real.sin F.θ) := by simp [coordS]
  have h2 : -(F.foot * Real.cos F.θ) < t * Real.cos F.θ := by
    have := mul_lt_mul_of_pos_right ht1 hc
    linarith
  have h3 : t * Real.cos F.θ < δ := (mul_neg_of_neg_of_pos ht2 hc).trans hδ
  have h4 := (le_max_right _ _).trans_lt (hg _ h2 h3)
  have h5 : -(t * Real.cos F.θ * Real.tan F.θ) = -(t * Real.sin F.θ) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [h5] at h4
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]; exact neg_pos.2 (mul_neg_of_neg_of_pos ht2 hs)
  · rwa [hT]
  · rwa [hT, hS]

/-- The segment shrinks to the vertex as `P₂ → P₃`. -/
theorem norm_lt_of_mem_axisSeg {x : ℂ} (hx : x ∈ axisSeg F) : ‖x‖ < F.foot := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht2]
  linarith

theorem closure_axisSeg (ha : 0 < F.foot) :
    (0 : ℂ) ∈ closure (axisSeg F) ∧ footPt F ∈ closure (axisSeg F) := by
  have h : ∀ t ∈ Icc (-F.foot) 0, (t : ℂ) ∈ closure (axisSeg F) := by
    intro t ht
    rw [← closure_Ioo (by linarith : -F.foot ≠ 0)] at ht
    exact image_closure_subset_closure_image continuous_ofReal ⟨t, ht, rfl⟩
  exact ⟨by simpa using h 0 ⟨by linarith, le_rfl⟩, h (-F.foot) ⟨le_rfl, by linarith⟩⟩

end WedgeShock
