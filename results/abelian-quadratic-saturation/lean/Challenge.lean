import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.Pi

/-!
# Statement of the theorem

A word is a map from the natural numbers to a finite alphabet `Fin k`. The
Parikh vector of a factor counts how often each letter occurs in it.
-/

namespace AbelianSaturation

/-- The Parikh vector of the length-`d` factor of `w` starting at position `i`. -/
def parikh {k : ℕ} (w : ℕ → Fin k) (i d : ℕ) : Fin k → ℕ :=
  fun c => ((List.range d).map fun t => w (i + t)).count c

/-- The Parikh vectors of the nonempty factors of the window of length `n`
starting at position `a`: factors start at `a + i` with length `d`, where
`1 ≤ d` and `i + d ≤ n`. -/
def windowVectors {k : ℕ} (w : ℕ → Fin k) (a n : ℕ) : Finset (Fin k → ℕ) :=
  ((Finset.range n ×ˢ Finset.range (n + 1)).filter
      fun p => 1 ≤ p.2 ∧ p.1 + p.2 ≤ n).image
    fun p => parikh w (a + p.1) p.2

/-- Abelian quadratic saturation: some constant `C > 0` gives at least
`n² / C` different Parikh vectors in every window of every length `n`. -/
def QuadraticallySaturated {k : ℕ} (w : ℕ → Fin k) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ a n : ℕ, n ^ 2 ≤ C * (windowVectors w a n).card

end AbelianSaturation
