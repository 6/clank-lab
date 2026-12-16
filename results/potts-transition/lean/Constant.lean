import StarBound

/- Finite removal of a compensating source.
   The centered exponential may be clipped below at one. -/
namespace Potts
open SliceFinite Pressure
variable {α : Type} {d q : Nat} {t : Odds}

private theorem ratio {D Y Z i j H : Nat}
    (hy : Y * t.v^i = D * (t.u+t.v)^i)
    (hz : Z * t.v^j = D * (t.u+t.v)^j)
    (h : j+H ≤ i) (hg : 2*t.v^H ≤ (t.u+t.v)^H) :
    2 * Z ≤ Y := by
  have hi := gain (B := j) (F := 2) hy h hg
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos t.hv : 0 < t.v^j)
  rw [← hz] at hi
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = Z*t.v^j*2)) hi

/-- U is the compensating exponent and S ≤ F. A centered moment at K
    and a small upper tail for U suffice. H pays for adding the tail. -/
theorem remove_average {xs : List α} {w S U : α → Nat} {B F K H : Nat}
    (hS : ∀ x ∈ xs, S x ≤ F)
    (hg : 2*t.v^H ≤ (t.u+t.v)^H)
    (hc : Moment t xs w (fun x => S x - U x) K)
    (ht : 2*(t.u+t.v)^F * (xs.map fun x =>
      if B < U x + K + H then w x else 0).sum ≤ (xs.map w).sum) :
    Moment t xs w S B := by
  let A := t.u+t.v
  let v := t.v
  have hv : 0 < v := t.hv
  have ha : 0 < A := Nat.add_pos_right _ hv
  obtain ⟨D,Y,hD,he,hu⟩ := hc
  let Z := fun x => A^(S x) * v^(F-S x)
  let W := (xs.map w).sum
  let bad := fun x => if B < U x + K + H then w x else 0
  have z (x : α) (hx : x ∈ xs) : Z x * v^(S x) = v^F * A^(S x) := by
    unfold Z
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (hS x hx), Nat.mul_comm]
  refine ⟨v^F,Z,Nat.pow_pos hv,z,?_⟩
  let P := D*A^K
  let Q := v^F*A^B
  have hp : 0 < P := Nat.mul_pos hD (Nat.pow_pos ha)
  have point (x : α) (hx : x ∈ xs) :
      2*P*v^B*(w x * Z x) ≤
        Q*v^K*(w x*Y x) + Q*P*(2*A^F)*bad x := by
    by_cases h : B < U x + K + H
    · apply Nat.le_trans _ (Nat.le_add_left _ _)
      have hz : Z x ≤ A^F := by
        have hh := Nat.pow_le_pow_left (Nat.le_add_left t.v t.u) (F-S x)
        exact Nat.le_trans (Nat.mul_le_mul_left (A^(S x)) hh)
          (Nat.le_of_eq (by rw [← Nat.pow_add, Nat.add_sub_of_le (hS x hx)]))
      have hb : v^B ≤ Q := by
        unfold Q
        exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) B)
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos hv))
      simp only [bad, ite_eq_left h]
      exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (2*P) hb)
        (Nat.mul_le_mul_left (w x) hz)) (Nat.le_of_eq (by ac_rfl))
    · apply Nat.le_trans _ (Nat.le_add_right _ _)
      have h₁ : (v^F * Y x * v^K * A^B) * v^(S x - U x + B) =
          (D*v^F*v^(B+K))*A^(S x - U x + B) := by
        have e : Y x * v^(S x-U x) = D*A^(S x-U x) := he x hx
        simp only [Nat.pow_add]
        calc
          _ = v^F * (Y x * v^(S x-U x)) * v^K * v^B * A^B := by ac_rfl
          _ = _ := by rw [e]; ac_rfl
      have h₂ : (D * Z x * v^B * A^K) * v^(S x + K) =
          (D*v^F*v^(B+K))*A^(S x + K) := by
        simp only [Nat.pow_add]
        calc
          _ = D * (Z x * v^(S x)) * v^B * v^K * A^K := by ac_rfl
          _ = _ := by rw [z x hx]; ac_rfl
      have hh := ratio (t := t) h₁ h₂ (by omega) hg
      exact Nat.le_trans (Nat.le_of_eq (by unfold P; ac_rfl : _ =
        2*(D * Z x * v^B * A^K) * w x))
        (Nat.le_trans (Nat.mul_le_mul_right _ hh) (Nat.le_of_eq (by unfold Q; ac_rfl)))
  have hh := sumMono xs
    (f := fun x => 2*P*v^B*(w x * Z x))
    (g := fun x => Q*v^K*(w x*Y x) + Q*P*(2*A^F)*bad x) point
  rw [sum_add, sum_mul, sum_mul, sum_mul] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hp)
  rw [← Nat.mul_assoc]
  refine Nat.le_trans hh ?_
  rw [Nat.mul_assoc Q (v^K), Nat.mul_assoc (Q*P)]
  have hh' := Nat.add_le_add (Nat.mul_le_mul_left Q hu) (Nat.mul_le_mul_left (Q*P) ht)
  refine Nat.le_trans hh' ?_
  change Q*(P*W) + Q*P*W ≤ 2*P*(Q*W)
  rw [Nat.mul_assoc Q, ← Nat.two_mul]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms remove_average
end Potts
