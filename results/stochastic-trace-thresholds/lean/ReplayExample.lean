import Rotation

open Suleimanova

/-- A strict interpolation input exercises the public matrix statement. -/
theorem strict_interpolation_control :
    ∃ Q : Fin 2 → Fin 2 → ℝ,
      (∀ k l, ∑ i, Q k i * Q l i = if k = l then 1 else 0) ∧
      weightedGram (fun k : Fin 2 => if k = 0 then -2 else 4) Q 1 1 = 1 := by
  let f (k : Fin 2) : ℝ := if k = 0 then -2 else 4
  have hlow : f 0 ≤ 1 := by norm_num [f]
  have hhigh : 1 ≤ f 1 := by norm_num [f]
  obtain ⟨Q, hQ, hlast, _⟩ := prescribed_last_diagonal 1 f 1 ⟨0, hlow⟩ ⟨1, hhigh⟩
  exact ⟨Q, hQ, hlast⟩
