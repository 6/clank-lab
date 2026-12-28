import IncreasingPaths.Step
import IncreasingPaths.Rest

/-! The headline theorem. The quantitative bound is in `IncreasingPaths.Rate`. -/

namespace IncPaths
open Finset

theorem inputs : Inputs where
  familyBase := familyBase
  familyStep := fun α _ k => familyStep α k
  firstMoment := fun α _ k r => firstMoment α k r
  glue := glue
  numeric := numeric
  transfer := fun α _ k L n => transfer α k L n

end IncPaths

open IncPaths in
/-- **Headline.** There is no `c > 0` such that every edge-ordering of every `K_n`, `n ≥ 2`,
has an increasing simple path of length at least `c * n`. -/
theorem no_linear_increasing_path :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ f : Sym2 (Fin n) → ℕ, Function.Injective f →
      ∃ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
        p.IsPath ∧ (p.edges.map f).Pairwise (· < ·) ∧ c * n ≤ p.length :=
  main_of_inputs inputs
