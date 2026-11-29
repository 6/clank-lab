import Tau.Candidate
import Tau.Exposure
import Tau.Sectors

namespace TauNewton

variable {K : Type*} [Field K]

theorem candidateCard_input {m : ℕ} (d : FactorIndex m → Point)
    (σ : FactorIndex m → Bool) (f g : Fin m → Laurent K) :
    (candidates d σ f g).card ≤ 2 * m + 2 := by
  classical
  unfold candidates
  dsimp only
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  exact Finset.card_image_le.trans (by simp [FactorIndex, two_mul])

theorem claim : Claim (K := K) :=
  main_of_inputs ⟨expose_input, sectors_input, candidate_input, candidateCard_input⟩

end TauNewton
