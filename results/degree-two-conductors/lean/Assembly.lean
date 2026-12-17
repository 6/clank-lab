import Signs
import Cusp
import Seed

namespace KPR
/-- Kaczorowski, Perelli and Radziejewski, Acta Arithmetica,
DOI 10.4064/aa220721-30-9, §3.4 Lemma 6. See Source.md. -/
axiom KPR_Lemma6 (q : ℝ)
    (hq : (∃ m : ℕ, 3 ≤ m ∧ q = 4 * Real.cos (Real.pi / m) ^ 2) ∨ 4 ≤ q) :
    Occurs q

structure Remaining : Prop where
  inversion : ∀ (h : ℝ) (d : Data), d.valid h →
    ∃ U χ, Transfer h U χ ∧ Nonempty (CuspData U)
  words : ∀ (h : ℝ), 0 < h → ∀ n : ℕ,
    0 < h * |(col h n).2| → h * |(col h n).2| < 1 → Returns h

theorem main_of_remaining (R : Remaining) : Claim := by
  apply main_of_inputs
  constructor
  · intro h d hd
    obtain ⟨U, χ, act, ⟨c⟩⟩ := R.inversion h d hd
    exact ⟨U, χ, act, c.profile.separation⟩
  · intro h hp bad
    obtain ⟨n, hn, hu⟩ := small_entry hp bad
    exact R.words h hp n hn hu
  · exact fun q hq => KPR_Lemma6 q (Or.symm hq)
  · exact plus_allowed
  · exact minus_excluded

#print axioms main_of_remaining
end KPR
