import DensityShiftD.Defs
import DensityShift

/-!
# Dimension 2 from the finished planar theorem
-/

namespace DensityShiftD

/-- `ℤ × ℤ ≃ (Fin 2 → ℤ)`. -/
def e2 : (Fin 2 → ℤ) ≃ ℤ × ℤ := finTwoArrowEquiv ℤ

lemma e2_symm (p : ℤ × ℤ) : e2.symm p = ![p.1, p.2] := rfl

lemma cubeCount_two (x : DensityShift.Config) (u v : ℤ) (n : ℕ) :
    cubeCount (d := 2) (fun z => x (e2 z)) ![u, v] n = DensityShift.squareCount x u v n := by
  unfold cubeCount DensityShift.squareCount cube
  refine Finset.card_bij (fun z _ => e2 z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.forall_fin_two] at hz
    simpa [e2] using hz
  · intro z _ z' _ h; exact e2.injective h
  · intro p hp
    refine ⟨e2.symm p, ?_, e2.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.forall_fin_two]
    simpa [e2] using hp

theorem not_sofic_two {a : ℝ} (h1 : 1 < a) (h2 : a < 2) : ¬ IsSofic (densityShift 2 a) := by
  rintro ⟨B, hB, H, π, h⟩
  refine DensityShift.densityShift_not_sofic a h1 h2 ⟨B, hB, H 0, H 1, π, ?_⟩
  have key : ∀ x : DensityShift.Config, x ∈ DensityShift.densityShift a ↔
      (fun z => x (e2 z)) ∈ densityShift 2 a := by
    intro x
    constructor
    · intro hx n hn u
      have : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
      rw [this, cubeCount_two]; exact hx n hn _ _
    · intro hx n hn u v
      rw [← cubeCount_two]; exact hx n hn _
  ext x
  rw [key, h]
  constructor
  · rintro ⟨y, hy, hx⟩
    refine ⟨fun p => y (e2.symm p), fun i j => ?_, fun i j => ?_, ?_⟩
    · have := hy 0 (e2.symm (i, j))
      convert this using 2
      ext k; fin_cases k <;> simp [e2_symm]
    · have := hy 1 (e2.symm (i, j))
      convert this using 2
      ext k; fin_cases k <;> simp [e2_symm]
    · funext p
      have := congrFun hx (e2.symm p)
      simpa using this
  · rintro ⟨y, hH, hV, rfl⟩
    refine ⟨fun z => y (e2 z), ?_, rfl⟩
    intro i z
    fin_cases i
    · have := hH (z 0) (z 1)
      simpa [e2] using this
    · have := hV (z 0) (z 1)
      simpa [e2] using this

end DensityShiftD
