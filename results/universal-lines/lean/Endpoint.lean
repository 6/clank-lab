import BKP.NormalForm
import BKP.Core

/-!
# Bárány–Kalai–Pór, continuous universal families of oriented lines in ℝ⁴

Bárány, Kalai and Pór (arXiv:2110.12474, §§9–10) prove that a continuous universal
family of oriented lines in ℝᵈ has trivial type for `d ≥ 5` and write that they believe
the same holds in `ℝ⁴`.  An oriented line is given by a point `a t` and a direction
`v t`.  For `t₁ < t₂ < t₃` the heights are `hᵢ = det [a tᵢ, v t₁, v t₂, v t₃]`
(columns, `BKP.heights`).  The family is universal of type `σ` if for every such
triple `h (σ 0) < h (σ 1) < h (σ 2)` (`BKP.Universal`), which includes general
position.  Trivial types are the identity and the reversal.
-/

open Set

/-- **Endpoint.**  A continuous universal family of oriented lines in `ℝ⁴` on a nonempty
open interval has trivial type. -/
theorem bkp_universal_lines_d4 (l r : ℝ) (hlr : l < r) (a v : ℝ → Fin 4 → ℝ)
    (ha : ContinuousOn a (Ioo l r)) (hv : ContinuousOn v (Ioo l r))
    (σ : Equiv.Perm (Fin 3)) (hU : BKP.Universal (Ioo l r) a v σ) :
    σ = 1 ∨ σ = Equiv.swap 0 2 := by
  by_contra hσ
  obtain ⟨l', r', a', v', hlr', ha', hv', h4, hstar⟩ := BKP.normalForm hlr ha hv hU hσ
  exact BKP.core hlr' ha' hv' h4 hstar
