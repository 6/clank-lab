import TauExt.InputsC

namespace TauNewton

variable {K : Type*} [Field K]

/-- A triangular pattern with nonzero diagonal gives independent rows in the
span of the column factors. -/
theorem triangularC (T : Finset PointC) (key : PointC → ℤ) (k : ℕ)
    (g h : Fin k → ℤ → K) (hinj : Set.InjOn key (↑T : Set PointC))
    (hdiag : ∀ p ∈ T, ∑ j, g j p.1 * h j p.2 ≠ 0)
    (hcross : ∀ p ∈ T, ∀ q ∈ T, key p < key q → ∑ j, g j p.1 * h j q.2 = 0) :
    T.card ≤ k := by
  classical
  let row (p : T) : ℤ → K := ∑ j, g j p.val.1 • h j
  have hrow (p : T) (s : ℤ) : row p s = ∑ j, g j p.val.1 * h j s := by
    simp [row, Finset.sum_apply, Pi.smul_apply]
  have hli : LinearIndependent K row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hi
    let active := Finset.univ.filter (fun j : T => c j ≠ 0)
    have hactive (j : T) : j ∈ active ↔ c j ≠ 0 := by simp [active]
    obtain ⟨j, hj, hmax⟩ := active.exists_max_image (fun p => key p.val)
      ⟨i, (hactive i).mpr hi⟩
    have hsum : ∑ l : T, c l * row l j.val.2 = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hc j.val.2
    have hsingle : ∑ l : T, c l * row l j.val.2 = c j * row j j.val.2 := by
      apply Finset.sum_eq_single j
      · intro l _ hlj
        by_cases hz : c l = 0
        · simp [hz]
        · have hne : key l.val ≠ key j.val := fun he =>
            hlj (Subtype.ext (hinj l.property j.property he))
          have hlt := lt_of_le_of_ne (hmax l ((hactive l).mpr hz)) hne
          rw [hrow, hcross l.val l.property j.val j.property hlt, mul_zero]
      · simp
    rw [hsingle, hrow] at hsum
    exact (mul_ne_zero ((hactive j).mp hj) (hdiag j.val j.property)) hsum
  let W := Submodule.span K (Set.range h)
  let _ : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range h)
  let v (p : T) : W := ⟨row p, Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp W.subtype hli
  calc
    T.card = Fintype.card T := (Fintype.card_coe T).symm
    _ ≤ Module.finrank K W := hv.fintype_card_le_finrank
    _ ≤ k := by simpa [W, Set.finrank] using (finrank_range_le_card (R := K) h)

end TauNewton
