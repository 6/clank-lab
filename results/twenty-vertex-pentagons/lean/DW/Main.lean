import DW.Defs

open PowerSeries

namespace DW

/-- Iterates converging to the root with constant term zero. -/
noncomputable def it : ℕ → ℚ⟦X⟧
  | 0 => 0
  | n + 1 => X + X * it n + it n ^ 2

theorem X_dvd_it : ∀ n, X ∣ it n
  | 0 => dvd_zero _
  | n + 1 => by
    have h := X_dvd_it n
    exact dvd_add (dvd_add dvd_rfl (dvd_mul_right _ _)) (h.trans (dvd_pow_self _ two_ne_zero))

theorem it_step : ∀ n, X ^ (n + 1) ∣ it (n + 1) - it n
  | 0 => by
    rw [show it 0 = 0 from rfl, sub_zero]
    simpa using X_dvd_it 1
  | n + 1 => by
    have h := it_step n
    have h2 : X ∣ X + it (n + 1) + it n :=
      dvd_add (dvd_add dvd_rfl (X_dvd_it _)) (X_dvd_it _)
    have e : it (n + 1 + 1) - it (n + 1) = (X + it (n + 1) + it n) * (it (n + 1) - it n) := by
      rw [show it (n + 1 + 1) = X + X * it (n + 1) + it (n + 1) ^ 2 from rfl]
      nth_rw 3 [show it (n + 1) = X + X * it n + it n ^ 2 from rfl]
      ring
    rw [e, pow_succ' X (n + 1)]
    exact mul_dvd_mul h2 h

theorem it_le {m n : ℕ} (h : m ≤ n) : X ^ (m + 1) ∣ it n - it m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := dvd_add ((pow_dvd_pow X (by omega)).trans (it_step n)) ih
    simpa using this

noncomputable def tser : ℚ⟦X⟧ := mk fun n => coeff n (it n)

theorem tser_sub (n : ℕ) : X ^ (n + 1) ∣ tser - it n := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.1 (it_le (show m ≤ n by omega)) m (by omega)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, tser, coeff_mk, h, sub_self]

theorem tser_eq : tser = X + X * tser + tser ^ 2 := by
  rw [← sub_eq_zero]
  ext n
  have h1 := tser_sub (n + 1)
  have h2 := tser_sub n
  have e : tser - (X + X * tser + tser ^ 2) =
      (tser - it (n + 1)) - (X + tser + it n) * (tser - it n) := by
    rw [show it (n + 1) = X + X * it n + it n ^ 2 from rfl]; ring
  have : X ^ (n + 1) ∣ tser - (X + X * tser + tser ^ 2) := by
    rw [e]
    exact dvd_sub ((pow_dvd_pow X (by omega)).trans h1) (h2.mul_left _)
  simpa using X_pow_dvd_iff.1 this n (by omega)

theorem exists_roots : ∃ x t, Roots x t := by
  have h0 : constantCoeff tser = 0 := by
    have := (X_dvd_it 0)
    rw [← coeff_zero_eq_constantCoeff_apply, tser, coeff_mk]; simp [it]
  refine ⟨1 - X - tser, tser, by ring, ?_, by simp [h0], h0⟩
  linear_combination tser_eq

theorem Fice_rec {x t : ℚ⟦X⟧} (h : Roots x t) (k : ℕ) : Rec (Fice x t k) := by
  obtain ⟨h1, h2, -, -⟩ := h
  intro m
  have hx : x ^ 2 + t ^ 2 = 1 - 4 * X + X ^ 2 := by linear_combination (x + t + 1 - X) * h1 - 2 * h2
  have hxt : x ^ 2 * t ^ 2 = X ^ 2 := by linear_combination (x * t + X) * h2
  simp only [Fice]
  linear_combination (x ^ (2 * (m + 1) + k + 1) - t ^ (2 * (m + 1) + k + 1)) * hx -
    (x ^ (2 * m + k + 1) - t ^ (2 * m + k + 1)) * hxt

theorem main_of_inputs (h1 : IceStatement) (h2 : LGVStatement) (h3 : ReflectStatement)
    (h4 : CoreStatement) (n k : ℕ) : iceCount n k = tilingCount n k := by
  obtain ⟨x, t, h⟩ := exists_roots
  have : (iceCount n k : ℚ) = (tilingCount n k : ℚ) := by
    rw [h1 x t h, h4 n _ (Fice_rec h k), ← h3 x t h, ← h2]; simp
  exact_mod_cast this


end DW
