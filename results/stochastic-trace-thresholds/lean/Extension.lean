import Suleimanova

open scoped BigOperators

namespace Suleimanova

/-- Append a coordinate while retaining the old centered spectral directions. -/
theorem one_coordinate_extension : OneCoordinateExtension := by
  intro m b p U hU
  classical
  let k : ℝ := (m : ℝ) + 1
  let t : ℝ := 1 / Real.sqrt (k * (k + 1))
  have hk : 0 < k := by positivity
  have hk' : 0 < k + 1 := by positivity
  have hkn : k ≠ 0 := ne_of_gt hk
  have hk'n : k + 1 ≠ 0 := ne_of_gt hk'
  have ht : t * t = 1 / (k * (k + 1)) := by
    dsimp only [t]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  let v : Fin (m + 2) → ℝ := Fin.snoc (fun _ => t) (-k * t)
  let pad (u : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ := Fin.snoc u 0
  let V : Fin (m + 1) → Fin (m + 2) → ℝ := Fin.insertNth p v (fun i => pad (U i))
  have hVp : V p = v := by simp [V]
  have hVi (i : Fin m) : V (p.succAbove i) = pad (U i) := by simp [V]
  have hkcast : (↑(m + 1) : ℝ) = k := by simp [k]
  have hvc : ∑ j, v j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hkcast]
    ring
  have hvn : ∑ j, v j * v j = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hkcast]
    calc
      k * (t * t) + (-k * t) * (-k * t) = k * (k + 1) * (t * t) := by ring
      _ = 1 := by rw [ht]; field_simp
  have hpc (i : Fin m) : ∑ j, pad (U i) j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simpa [pad] using hU.centered i
  have hpp (i j : Fin m) :
      ∑ l, pad (U i) l * pad (U j) l = if i = j then 1 else 0 := by
    rw [Fin.sum_univ_castSucc]
    simpa [pad] using hU.orthonormal i j
  have hpv (i : Fin m) : ∑ j, pad (U i) j * v j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [pad, v, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero,
      ← Finset.sum_mul, hU.centered, zero_mul]
  have hvp (i : Fin m) : ∑ j, v j * pad (U i) j = 0 := by
    simpa only [mul_comm] using hpv i
  have hframe : CenteredFrame (m + 1) V := by
    constructor
    · refine p.succAboveCases ?_ (fun i => ?_)
      · simpa only [hVp] using hvc
      · simpa only [hVi] using hpc i
    · refine p.succAboveCases ?_ (fun i => ?_)
      · refine p.succAboveCases ?_ (fun j => ?_)
        · simpa only [hVp, ite_eq_left_iff, dite_eq_ite, ite_true] using hvn
        · simpa [hVp, hVi, (Fin.succAbove_ne p j).symm] using hvp j
      · refine p.succAboveCases ?_ (fun j => ?_)
        · simpa [hVp, hVi, Fin.succAbove_ne p i] using hpv i
        · simpa [hVi] using hpp i j
  have hkdef : k + 1 = (m : ℝ) + 2 := by dsimp [k]; ring
  refine ⟨V, hframe, ?_, ?_⟩
  · intro i
    unfold weightedGram
    rw [Fin.sum_univ_succAbove _ p]
    simp only [hVp, hVi, v, pad, Fin.snoc_castSucc]
    rw [mul_assoc (b p) t t, ht, mul_one_div, hkdef, add_comm]
  · unfold weightedGram
    rw [Fin.sum_univ_succAbove _ p]
    simp only [hVp, hVi, v, pad, Fin.snoc_last, mul_zero, Finset.sum_const_zero, add_zero]
    calc
      b p * (-k * t) * (-k * t) = b p * k ^ 2 * (t * t) := by ring
      _ = b p * k / (k + 1) := by rw [ht]; field_simp
      _ = _ := by rw [hkdef]

#print axioms one_coordinate_extension

end Suleimanova
