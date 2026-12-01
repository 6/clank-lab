import PadicCircuits.PublishedBound

/-! A three-root example over the 3-adics in the original conjecture's range.
The equations are y = x² + 39 and xy = 13x² + 27. Substitution gives
(x - 1)(x - 3)(x - 9) = 0. This example checks the definition of the
supremum in dimension two. -/
namespace LocalFewnomial

open scoped Matrix BigOperators

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def exps (k : Fin 4) : Fin 2 → ℤ := ![![0, 0], ![2, 0], ![0, 1], ![1, 1]] k

private noncomputable def cubicSystem : CircuitSystem 3 2 where
  exponent := exps
  coefficient := ![![-39, -1, 1, 0], ![-27, -13, 0, 1]]
  distinct := by decide
  used := by
    intro k
    fin_cases k
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩

private def point₂ (a b : ℚ_[3]) : Fin 2 → ℚ_[3] := ![a, b]

private theorem phases₂ (a : ℕ) (h : a ≠ 0) (e t : ℕ) (ha : a = 3 ^ e * (1 + 3 * t)) :
    PhaseOne (a : ℚ_[3]) := by
  refine ⟨by exact_mod_cast h, (e : ℤ), (t : ℚ_[3]), ?_, ?_⟩
  · simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := 3) (t : ℤ)
  · simpa using congrArg (fun z : ℕ => (z : ℚ_[3])) ha

private theorem eligible₂ (x y : ℕ) (hx : PhaseOne (x : ℚ_[3])) (hy : PhaseOne (y : ℚ_[3]))
    (h₀ : y = 39 + x^2) (h₁ : x * y = 27 + 13 * x^2)
    (hdet : (2 * (x : ℤ)^2 + (y : ℤ) - 26 * (x : ℤ)) ≠ 0) :
    cubicSystem.eligible (point₂ x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro i
    have eq₀ : (y : ℚ_[3]) = 39 + (x : ℚ_[3])^2 := by exact_mod_cast h₀
    have eq₁ : (x : ℚ_[3]) * (y : ℚ_[3]) = 27 + 13 * (x : ℚ_[3])^2 := by exact_mod_cast h₁
    fin_cases i <;> norm_num [cubicSystem, CircuitSystem.value, monomial, exps, point₂,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;>
      first | linear_combination eq₀ | linear_combination -eq₀ | linear_combination eq₁
  · have hx0 := hx.1
    have hy0 := hy.1
    have hd : (2 * (x : ℚ_[3])^2 + (y : ℚ_[3]) - 26 * (x : ℚ_[3])) ≠ 0 := by exact_mod_cast hdet
    convert neg_ne_zero.mpr hd using 1
    norm_num [cubicSystem, CircuitSystem.jacobian, monomial, exps, point₂, Matrix.det_fin_two,
        Fin.sum_univ_succ, Fin.prod_univ_succ, hx0, hy0]
    ring

theorem three_eligible_roots_dimension_two :
    ∃ (F : CircuitSystem 3 2) (S : Finset (Fin 2 → ℚ_[3])),
      S.card = 3 ∧ ∀ x ∈ S, F.eligible x := by
  classical
  have distinct (a b c d : ℚ_[3]) (h : a ≠ c) : point₂ a b ≠ point₂ c d :=
    fun he => h (congrFun he 0)
  refine ⟨cubicSystem, {point₂ 1 40, point₂ 3 48, point₂ 9 120}, ?_, ?_⟩
  · simp [distinct 1 40 3 48 (by norm_num), distinct 1 40 9 120 (by norm_num),
          distinct 3 48 9 120 (by norm_num)]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact eligible₂ 1 40 (phases₂ 1 (by decide) 0 0 (by decide))
        (phases₂ 40 (by decide) 0 13 (by decide)) (by decide) (by decide) (by decide)
    · exact eligible₂ 3 48 (phases₂ 3 (by decide) 1 0 (by decide))
        (phases₂ 48 (by decide) 1 5 (by decide)) (by decide) (by decide) (by decide)
    · exact eligible₂ 9 120 (phases₂ 9 (by decide) 2 0 (by decide))
        (phases₂ 120 (by decide) 1 13 (by decide)) (by decide) (by decide) (by decide)
theorem three_le_circuitSupremum : 3 ≤ circuitSupremum 3 2 := by
  classical
  obtain ⟨F, S, hcard, h⟩ := three_eligible_roots_dimension_two
  calc
    (3 : ENat) = (S : Set (Fin 2 → ℚ_[3])).encard := by simp [hcard]
    _ ≤ {x | F.eligible x}.encard := Set.encard_mono h
    _ ≤ circuitSupremum 3 2 :=
      le_iSup (fun T : CircuitSystem 3 2 => {x | T.eligible x}.encard) F

end LocalFewnomial
