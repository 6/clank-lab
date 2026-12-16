import Moment

/- Reserve only the decay actually used by the fork. -/
namespace Potts
variable {d q : Nat} {t : Odds}

private theorem room (hq : 0 < q) {a : Nat} (ha : 2*d*(125+q) < 125*q*a) :
    centreCap d q + d/200 ≤ a := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 125*q by omega)
  unfold centreCap
  have h := Nat.mul_le_mul_left 125 (Nat.div_mul_le_self (2*d) q)
  have hh := Nat.mul_le_mul_right q (show 125*(d/100+d/200) ≤ 2*d by omega)
  refine Nat.le_trans ?_ (Nat.le_of_lt ha)
  rw [Nat.add_assoc, Nat.mul_add, Nat.mul_add (2*d)]
  exact Nat.add_le_add
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl))))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh)

theorem saving (hd : 1000000000 ≤ d) (hq : 0 < q)
    {a : Nat} (ha : 2*d*(125+q) < 125*q*a) :
    strength d * centreCap d q + 2*d*(d/500000) ≤ strength d*a := by
  have h := Nat.mul_le_mul_left (strength d) (room hq ha)
  have hs : 2*d ≤ strength d*2000 := by unfold strength; omega
  rw [Nat.mul_add] at h
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) ?_) h
  refine Nat.le_trans (Nat.mul_le_mul_right (d/500000) hs) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem list_saving {α : Type} (hd : 1000000000 ≤ d) (hq : 0 < q)
    (bs : List α) (f : α → Nat) (h : ∀ b ∈ bs, 2*d*(125+q) < 125*q*f b) :
    bs.length * (strength d * centreCap d q) + 2*d*(d/500000)*bs.length ≤
      (bs.map fun x => strength d * f x).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hh := Nat.add_le_add (saving hd hq (h b (by simp)))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, Nat.succ_mul, Nat.mul_succ, List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh

#print axioms list_saving
end Potts
