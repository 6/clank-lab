import Arnold
import Pencil

/- The pointwise curvature term for the connection
of ArcFlow, in the actual mirror basis and normalization. -/
namespace Marin.Paths
open Rigidity
open Explicit (Mat)
noncomputable section

variable (r : Root) (m : ℂ)

lemma residue_cycle (p q : Mirror) :
    residues m p * residues m q - residues m q * residues m p =
    residues m q * residues m (conj p q) - residues m (conj p q) * residues m q := by
  have h := (pencil_commute m q p).eq
  rw [third_swap q p,mul_add,add_mul,mul_add,add_mul] at h
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    simp only [add_assoc] at h
    exact (add_left_cancel h).symm.trans (add_comm _ _))

def omega (x v : V) : Mat ℂ := weighted (residues m) (logWeight r x v)

theorem omega_commute {x : V} (hx : Regular x) (v w : V) :
    Commute (omega r m x v) (omega r m x w) := by
  apply commute_of_cyclic conj _ third_cycle _ _ _ (residue_cycle m) (arnold r hx v w)
  intro p q
  rw [third_swap,third_cycle]

theorem omega_rate {x : X} {v : V} {L : Mirror → ℝ → ℂ} {t : ℝ}
    (h : ∀ p, hyperplane r p v = L p t * form r p x) :
    omega r m x.val v = rate (residues m) L t := by
  rw [rate_sum,omega,weighted]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [logWeight,h,form_eq,mul_div_cancel_right₀ _ ((complement _ _).mp x.property p)]

#print axioms residue_cycle
#print axioms omega_commute
#print axioms omega_rate
end
end Marin.Paths
