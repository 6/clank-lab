import Scottish115.Coordinates
import Mathlib.Topology.MetricSpace.HausdorffDimension
open Set Module MeasureTheory
open scoped ENNReal
noncomputable section
namespace Scottish115.Ribbon
abbrev V := EuclideanSpace ℂ (Fin 2)

theorem rankV : finrank ℝ V = 4 := by
  rw [← finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex, finrank_euclideanSpace]
  rfl

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- With three real nuisance parameters, a nontrivial complex linear equation
on two vector offsets still cuts out a set of real dimension at most seven. -/
def bad (a b : Y → ℂ) (v : Y → V) : Set (V × V) :=
  {P | ∃ y, (a y ≠ 0 ∨ b y ≠ 0) ∧ a y • P.1 + b y • P.2 = v y}

theorem dim_bad (d : finrank ℝ Y = 3) {a b : Y → ℂ} {v : Y → V}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hv : Differentiable ℝ v) :
    dimH (bad a b v) ≤ 7 := by
  let S := {p : Y × V | a p.1 ≠ 0}
  let T := {p : Y × V | b p.1 ≠ 0}
  let f := fun p : Y × V => ((a p.1)⁻¹ • (v p.1 - b p.1 • p.2), p.2)
  let g := fun p : Y × V => (p.2, (b p.1)⁻¹ • (v p.1 - a p.1 • p.2))
  have hf : DifferentiableOn ℝ f S := by
    intro x hx
    exact (((((ha.comp differentiable_fst) x).inv hx).smul
      (((hv.comp differentiable_fst) x).sub
        (((hb.comp differentiable_fst) x).smul differentiableAt_snd))).prodMk
          differentiableAt_snd).differentiableWithinAt
  have hg : DifferentiableOn ℝ g T := by
    intro x hx
    exact (differentiableAt_snd.prodMk ((((hb.comp differentiable_fst) x).inv hx).smul
      (((hv.comp differentiable_fst) x).sub
        (((ha.comp differentiable_fst) x).smul differentiableAt_snd)))).differentiableWithinAt
  have h : bad a b v ⊆ f '' S ∪ g '' T := by
    rintro P ⟨y, hne | hne, he⟩
    · exact Or.inl ⟨(y,P.2), hne, Prod.ext (by simp [f, ← he, inv_smul_smul₀ hne]) rfl⟩
    · exact Or.inr ⟨(y,P.1), hne, Prod.ext rfl (by simp [g, ← he, inv_smul_smul₀ hne])⟩
  have bound (s : Set (Y × V)) : dimH s ≤ 7 := by
    refine (dimH_mono (subset_univ s)).trans ?_
    rw [Real.dimH_univ_eq_finrank, finrank_prod, d, rankV]
    norm_num
  refine (dimH_mono h).trans ?_
  rw [dimH_union]
  exact max_le (hf.dimH_image_le.trans (bound S)) (hg.dimH_image_le.trans (bound T))

theorem tiny {s : Set (V × V)} (h : dimH s ≤ 7) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : V × V, ‖P‖ < ε ∧ P ∉ s := by
  have hd := dense_compl_of_dimH_lt_finrank (s := s) (h.trans_lt (by
    rw [finrank_prod, rankV]; norm_num))
  simpa [Set.Nonempty, Metric.mem_ball] using Metric.dense_iff.mp hd 0 ε hε

end Scottish115.Ribbon
