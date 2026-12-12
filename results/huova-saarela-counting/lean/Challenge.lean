import HuovaSaarelaCounting

open Filter
open scoped Topology Polynomial PowerSeries

namespace Challenge

def occurrences {α : Type} [DecidableEq α] (factor : List α) : List α → ℕ
  | [] => 0
  | a :: rest =>
    (if (a :: rest).take factor.length = factor then 1 else 0) + occurrences factor rest

noncomputable def count (q k p L : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun w : Fin L → Fin q =>
    List.ofFn w ≠ [] ∧ ∃ u : List (Fin q), u ≠ [] ∧
      ∀ v : List (Fin q), 0 < v.length → v.length ≤ k →
        occurrences v (List.ofFn w) = occurrences v (List.replicate p u).flatten).card

private theorem occurrences_eq {α : Type} [DecidableEq α] (v w : List α) :
    occurrences v w = HuovaSaarela.factorCount v w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [occurrences, HuovaSaarela.factorCount, ih]
    by_cases h : (a :: w).take v.length = v <;> simp [h]

private theorem count_eq (q k p L : ℕ) :
    count q k p L = HuovaSaarela.wordCount q k p L := by
  classical
  unfold count HuovaSaarela.wordCount HuovaSaarela.numberOfWords
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro w _
  simp only [HuovaSaarela.StrongPower, HuovaSaarela.AbelianEquivalent,
    HuovaSaarela.wordPower, occurrences_eq]

/-- Rationality at zero and the limiting share along lengths divisible by p. -/
theorem counting_words (q k p : ℕ) (hq : 0 < q) (hk : 0 < k) (hp : 0 < p) :
    (∃ numerator denominator : ℚ[X], denominator.coeff 0 ≠ 0 ∧
        denominator.toPowerSeries * PowerSeries.mk (fun L => (count q k p L : ℚ)) =
          numerator.toPowerSeries) ∧
      Tendsto (fun m : ℕ => (count q k p (p * m) : ℝ) / (q : ℝ) ^ (p * m))
        atTop (𝓝 (1 / (p : ℝ) ^ ((q - 1) * q ^ (k - 1)))) := by
  simp only [count_eq]
  cases k with
  | zero => omega
  | succ h => exact HuovaSaarela.counting_theorem q h p hq hp

-- Occurrences can overlap. A shorter word has no occurrence.
example : occurrences [0, 0] [0, 0, 0] = 2 := by decide
example : occurrences [0, 1] [0] = 0 := by decide
example : HuovaSaarela.wordPower 3 [0, 1] = [0, 1, 0, 1, 0, 1] := by decide

/-- info: 'Challenge.counting_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counting_words

end Challenge
/-- info: 'HuovaSaarela.rational_word_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HuovaSaarela.rational_word_series

/-- info: 'HuovaSaarela.ResidueWalk.residue_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HuovaSaarela.ResidueWalk.residue_limit

/-- info: 'HuovaSaarela.counting_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HuovaSaarela.counting_theorem
