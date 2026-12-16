import Tables
namespace Marin.Explicit

set_option maxRecDepth 8000
set_option maxHeartbeats 20000000

def good (x : Factor) := integral (scaled x) = true ∧ check (atZero (scaled x)) (D x) = true
theorem atoms (i : Ix) : good (false,i) := by
  unfold good; fin_cases i <;> (as_aux_lemma => decide +kernel)

theorem coatoms (i : Ix) : good (true,i) := by
  unfold good; fin_cases i <;> (as_aux_lemma => decide +kernel)

theorem good_all (x : Factor) : good x := by
  rcases x with ⟨_ | _,i⟩
  · exact atoms i
  · exact coatoms i
end Marin.Explicit
