import HuovaSaarelaCounting.ResidueLimit

namespace HuovaSaarela

open Filter
open scoped Topology

/-- The two conclusions for the literal count of words equivalent to a power. -/
def Claim (q h p : ℕ) : Prop :=
  HasRationalSeries (fun L => (wordCount q (h + 1) p L : ℚ)) ∧
  Tendsto (fun m : ℕ => (wordCount q (h + 1) p (p * m) : ℝ) / (q : ℝ) ^ (p * m))
    atTop (𝓝 (predictedShare q h p))

theorem wordCount_eq_cappedCount {q h p : ℕ}
    (hp : 0 < p) (L : ℕ) :
    wordCount q (h + 1) p L = numberOfWords (CappedTest h p (α := Fin q)) L := by
  classical
  unfold wordCount numberOfWords
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold CappedTest
  split
  · rfl
  · rename_i hlong
    exact strongPower_iff_longTest hp (Nat.lt_of_not_ge hlong)

/-- The literal all-length counting series is rational at each fixed
alphabet size, factor length and positive exponent. -/
theorem rational_word_series (q h p : ℕ) (hp : 0 < p) :
    HasRationalSeries (fun L => (wordCount q (h + 1) p L : ℚ)) := by
  simpa only [wordCount_eq_cappedCount hp] using (rational_capped_series (α := Fin q) h p hp)

/-- The two parameter restrictions for the counting theorem. -/
structure Inputs (q p : ℕ) : Prop where
  alphabet_pos : 0 < q
  exponent_pos : 0 < p

/-- Rationality of the fixed-parameter series and convergence of the share
along lengths divisible by the exponent. -/
theorem main_of_inputs {q h p : ℕ} (I : Inputs q p) : Claim q h p := by
  let hq := I.alphabet_pos
  let hp := I.exponent_pos
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  refine ⟨rational_word_series q h p hp,
    density_of_residue_limit hp (fun _ => strongPower_iff_longTest hp)
      ResidueWalk.residue_limit ?_⟩
  have hm : Tendsto (fun m : ℕ => p * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hp) tendsto_id
  exact (low_edge_fraction_tendsto hq h p).comp hm

/-- The literal word-count theorem for all positive alphabet sizes and
exponents and maximal factor length (h+1). -/
theorem counting_theorem (q h p : ℕ) (hq : 0 < q) (hp : 0 < p) : Claim q h p :=
  main_of_inputs ⟨hq, hp⟩

end HuovaSaarela
