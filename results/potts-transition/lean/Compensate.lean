import Reservoir

/- From a clipped, centered moment to the raw
   star moment, with explicit reservoir size independent of torus size. -/
namespace Potts.Reservoir
open Pressure
variable {α : Type} {d q L W : Nat} {t : Odds}

private theorem fraction (hd : 1000000000 ≤ d) (hq : 0 < q)
    {T : Nat} (h : 10000*q*T - (10000+10*q)*L < L*q) :
    2*d*T ≤ (2*d/q+d/400)*L := by
  have h₁ : 10000*q*T ≤ (10000+11*q)*L := by
    rw [Nat.add_mul, Nat.mul_assoc 11]
    rw [Nat.add_mul, Nat.mul_assoc 10, Nat.mul_comm L] at h
    omega
  have h₂ : 2*d*(10000+11*q) ≤ 10000*q*(2*d/q+d/400) := by
    have hdv : 2*d ≤ q*(2*d/q) + q := by
      have := Nat.mod_add_div (2*d) q
      have := Nat.mod_lt (2*d) hq
      omega
    have hh := Nat.mul_le_mul_left q (show 10000+22*d ≤ 10000*(d/400) by omega)
    rw [Nat.mul_add, Nat.mul_comm q 10000, Nat.mul_left_comm q 22, Nat.mul_comm q d, Nat.mul_left_comm q 10000] at hh
    rw [Nat.mul_add, Nat.mul_add (10000*q), Nat.mul_assoc 10000,
      Nat.mul_assoc 10000, Nat.mul_comm (2*d) 10000, show 2*d*(11*q) = 22*(d*q) by grind]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 10000*q)
  rw [Nat.mul_left_comm, ← Nat.mul_assoc (10000*q)]
  exact Nat.le_trans (Nat.mul_le_mul_left (2*d) h₁)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm) (Nat.mul_le_mul_right L h₂))

theorem restore {xs : List α} {w S : α → Nat} {T : Nat → α → Nat}
    (hd : 1000000000 ≤ d) (hq : 0 < q) (ha : AtRisk d q t)
    (hw : strength d ≤ W)
    (hS : ∀ x ∈ xs, S x ≤ W*(2*d))
    (hl : 2*(t.u+t.v)^(W*(2*d))*100000000 ≤ L)
    (hr : Control xs w (10000*q) (10000+10*q) L T)
    (hc : Moment t xs w (fun x => S x - W*(2*d)*T L x/L) (W*(d/150))) :
    Moment t xs w S (W*centreCap d q) := by
  let P := 2*(t.u+t.v)^(W*(2*d))
  have hp : 0 < P := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.add_pos_right _ t.hv))
  change P*100000000 ≤ L at hl
  have hL : 0 < L := by omega
  have hj : P*(L*(10000*q)^2) ≤ (L*q)^2 := by
    calc
      _ = (P*100000000)*(L*q^2) := by grind
      _ ≤ L*(L*q^2) := Nat.mul_le_mul_right _ hl
      _ = _ := by grind
  have ht := tail hr (L*q) P (Nat.mul_pos hL hq) hj
  refine remove_average (U := fun x => W*(2*d)*T L x/L) hS (blockGain ha) hc ?_
  apply Nat.le_trans _ ht
  apply Nat.mul_le_mul_left
  apply sumMono
  intro x _
  split
  · rename_i hb
    split
    · exact Nat.le_refl _
    · rename_i he
      have h := fraction hd hq (Nat.lt_of_not_ge he)
      have h₁ : W*(2*d)*T L x/L ≤ W*(2*d/q+d/400) := by
        have h₂ : W*(2*d)*T L x ≤ W*(2*d/q+d/400)*L := by
          rw [Nat.mul_assoc W, Nat.mul_assoc W]
          exact Nat.mul_le_mul_left _ h
        exact Nat.le_trans (Nat.div_le_div_right h₂) (Nat.le_of_eq (Nat.mul_div_cancel _ hL))
      have h₂ : 2*d ≤ W*2000 := by unfold strength at hw; omega
      have h₃ := Nat.mul_le_mul_left W (show 2*d/q+d/400+d/150+2000 ≤ centreCap d q by
        unfold centreCap; omega)
      rw [Nat.mul_add, Nat.mul_add W (_ + d/400)] at h₃
      omega
  · exact Nat.zero_le _

#print axioms restore
end Potts.Reservoir
