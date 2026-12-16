import StarBound
import Stars
import Trial
import Entropy
import PressureNumbers

/- The singleton part of the shared estimate. -/
namespace Potts
open SliceFinite
variable {d q N : Nat} {t : Odds}

def ListTilt (d q : Nat) (t : Odds) (N : Nat) (hq : 0 < q)
    (bs : List (V d)) (j : Fin q) : Prop :=
  Moment t (ensemble d q N hq) (boltz t N)
    (fun s => (bs.map fun x => strength d * colourCount N s x j).sum)
    (bs.length * (strength d * centreCap d q))

def SingleTilt (d q : Nat) (t : Odds) (hq : 0 < q) : Prop :=
  q*t.v^(2*d) ≤ (t.u+t.v)^(2*d) →
    ∃ N, 0 < N ∧ ∀ x ∈ cube d N, ∀ j, ListTilt d q t N hq [x] j

namespace Pressure

theorem energy_bound (hd : 1000000000 ≤ d) (hq : 0 < q) (ha : AtRisk d q t)
    (hr : q*t.v^(2*d) ≤ (t.u+t.v)^(2*d))
    (hm : ∀ x ∈ cube d N, ∀ j, ListTilt d q t N hq [x] j) :
    LowEnergy d q t N hq := by
  let xs := ensemble d q N hq
  let w := fun s : V d → Fin q => boltz t N s
  let f := fun x s => w s * colourCount N s x (s x)
  have hh (x : V d) (hx : x ∈ cube d N) :
      5000*(xs.map (f x)).sum ≤ (5000*trigger d q+2*d)*part d q t N hq := by
    apply starBound hq hd ha hr xs w (fun s => colourCount N s x)
      (fun s => s x) (fun s => count_le N s x (s x))
    intro j
    simpa [ListTilt] using hm x hx j
  have he := sumConst (cube d N) (w := fun x => (xs.map (f x)).sum) hh
  have heq (s : V d → Fin q) :
      ((cube d N).map fun x => f x s).sum = 2 * (w s * energy N s) := by
    unfold f
    rw [sum_mul, stars_energy, Nat.mul_left_comm]
  rw [swapSum _ _ f] at he
  simp only [heq, sum_mul] at he
  let M := (cube d N).length * part d q t N hq
  have hh' : 10000 * thermal d q t N hq ≤ (5000*trigger d q+2*d)*M := by
    rw [show 10000 = 5000*2 by decide, Nat.mul_assoc]
    exact Nat.le_trans he (Nat.le_of_eq (by unfold M; ac_rfl))
  have aux (a b : Nat) (hab : b*(5000*trigger d q+2*d) ≤ a*10000*d) :
      b*thermal d q t N hq ≤ a*(d*(cube d N).length*part d q t N hq) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10000)
    rw [Nat.mul_left_comm]
    refine Nat.le_trans (Nat.mul_le_mul_left b hh') ?_
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right M hab) (Nat.le_of_eq (by unfold M; ac_rfl))
  constructor
  · intro e
    apply aux
    subst q
    unfold trigger centreCap
    omega
  · intro h4
    apply aux
    have h := Nat.le_trans (Nat.mul_le_mul_left (2*d/q) h4) (Nat.div_mul_le_self (2*d) q)
    unfold trigger centreCap
    omega

theorem branch (hd : 1000000000 ≤ d) (hq : 3 ≤ q) (ha : AtRisk d q t)
    (hm : SingleTilt d q t (by omega)) : Branch d q t := by
  rcases Nat.le_total ((t.u+t.v)^(2*d)) (q*t.v^(2*d)) with h | h
  · apply branch_of_cap hd hq
    · intro e
      exact cheap h (by subst q; decide)
    · intro _
      exact cheap h (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨N,hN,hh⟩ := hm h
  have hq' : 0 < q := by omega
  have hV : 0 < (cube d N).length := by rw [cube_len]; exact Nat.pow_pos (by omega)
  have he := energy_bound hd hq' ha h hh
  apply branch_of_cap hd hq
  · intro e
    subst q
    exact three hV (trial_lower hN t)
      (entropy_upper hq' t (by decide : 0 < 174) (by decide : 59 ≤ 174)
        (by rw [Nat.mul_assoc 59]; exact he.1 rfl))
  · intro h4
    exact many hV (constant_lower hq' t)
      (entropy_upper hq' t (by decide : 0 < 27) (by decide : 7 ≤ 27)
        (by rw [Nat.mul_assoc 7]; exact he.2 h4))

end Pressure

theorem worst_of_single (hd : 1000000000 ≤ d) (hq : 3 ≤ q) (ha : AtRisk d q t)
    (hm : SingleTilt d q t (by omega)) : WorstRow d q t :=
  (row_iff_worst (by omega) hq).mp (row_of_branch hq (Pressure.branch hd hq ha hm))

#print axioms worst_of_single
end Potts
