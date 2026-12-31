import DensityShiftD

/-!
# The two steps of the proof, for every `d ≥ 2`

`DensityShiftD.inputs_densityShift` constructs the disjointness tests for `d ≥ 3` and
`DensityShift.inputs_densityShift` constructs them in the plane. Here the planar tests are carried
over to `Fin 2 → ℤ`, so that the construction is one statement for all `d ≥ 2`.
-/

namespace Steps

open DensityShiftD

/-- **Gluing.** A set of configurations that has, for every `C`, more than `C * w ^ (d - 1)`
disjointness tests across the boundary of some cube of side `w` is not sofic. -/
theorem gluing {d : ℕ} {T : Set (Config d)} (h : Inputs T) : ¬ IsSoficGeneral T :=
  fun hT => not_sofic_of_inputs h hT.isSofic

/-- The planar tests on `Fin 2 → ℤ`. -/
theorem tests_two {a : ℝ} (h1 : 1 < a) (h2 : a < 2) : Inputs (densityShift 2 a) := by
  have key : ∀ x : DensityShift.Config, x ∈ DensityShift.densityShift a ↔
      (fun z => x (e2 z)) ∈ densityShift 2 a := by
    intro x
    constructor
    · intro hx n hn u
      have : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
      rw [this, cubeCount_two]; exact hx n hn _ _
    · intro hx n hn u v
      rw [← cubeCount_two]; exact hx n hn _
  have box : ∀ (o : ℤ) (w : ℕ) (c : Fin 2 → ℤ),
      InBox o w c ↔ DensityShift.InBox o w (e2 c) := by
    intro o w c
    simp only [InBox, DensityShift.InBox, Fin.forall_fin_two, e2, finTwoArrowEquiv_apply]
    tauto
  intro C
  obtain ⟨w, ι, hι, hk, ⟨F⟩⟩ := DensityShift.inputs_densityShift h1 h2 C
  refine ⟨w, ι, hι, by simpa using hk, ⟨?_⟩⟩
  exact
    { o := F.o
      Z := fun x y c => F.Z x y (e2 c)
      inside := fun x y y' c hc => F.inside x y y' _ ((box _ _ _).1 hc)
      outside := fun x x' y c hc => F.outside x x' y _ fun h => hc ((box _ _ _).2 h)
      mem := fun x => (key _).1 (F.mem x)
      not_mem := fun x y i hx hy h => F.not_mem x y i hx hy ((key _).2 h) }

/-- **Construction.** For `d ≥ 2` and `d - 1 < a < d` the density shift has more than
`C * w ^ (d - 1)` disjointness tests across the boundary of some cube of side `w`, for
every `C`. -/
theorem tests (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (h1 : (d : ℝ) - 1 < a) (h2 : a < d) :
    Inputs (densityShift d a) := by
  rcases hd.eq_or_lt with rfl | hd
  · exact tests_two (by push_cast at h1; linarith) (by exact_mod_cast h2)
  · exact inputs_densityShift d hd a h1 h2

end Steps
