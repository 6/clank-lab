import Rim

/- One tilt for single stars and sparse lists. -/
namespace Potts

variable {α : Type} {d q N : Nat} {t : Odds}

/-- Cleared-denominator form of E[r^S] ≤ r^B, r = (u+v)/v.
    One may take D = v^max(S) on the finite list. -/
def Moment (t : Odds) (xs : List α) (w S : α → Nat) (B : Nat) :=
  ∃ (D : Nat) (Y : α → Nat), 0 < D ∧
    (∀ x ∈ xs, Y x * t.v^(S x) = D * (t.u+t.v)^(S x)) ∧
    t.v^B * (xs.map fun x => w x * Y x).sum ≤
      D * (t.u+t.v)^B * (xs.map w).sum

def centreCap (d q : Nat) := 2*d/q + d/100
def strength (d : Nat) := d/500

private theorem factor {A v L e F : Nat} (ha : v ≤ A)
    (hl : L ≤ e) (hf : F * v^L ≤ A^L) : F * v^e ≤ A^e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.pow_add]
  exact Nat.mul_le_mul hf (Nat.pow_le_pow_left ha _)

theorem gain {B S D Y L F : Nat} (he : Y * t.v^S = D * (t.u+t.v)^S)
    (hl : B+L ≤ S) (hf : F * t.v^L ≤ (t.u+t.v)^L) :
    D * (t.u+t.v)^B * F ≤ t.v^B * Y := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show B ≤ S by omega)
  have h := factor (Nat.le_add_left t.v t.u) (by omega : L ≤ j) hf
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos t.hv : 0 < t.v^j)
  calc
    _ = D * (t.u+t.v)^B * (F*t.v^j) := by ac_rfl
    _ ≤ D * (t.u+t.v)^B * (t.u+t.v)^j := Nat.mul_le_mul_left _ h
    _ = Y * t.v^S := by rw [he, hj, Nat.pow_add, Nat.mul_assoc]
    _ = _ := by rw [hj, Nat.pow_add]; ac_rfl

theorem moment_tail {xs : List α} {w S : α → Nat} {B L F : Nat}
    (hm : Moment t xs w S B) (P : α → Prop) [DecidablePred P]
    (hl : ∀ x, P x → B + L ≤ S x) (hf : F * t.v^L ≤ (t.u+t.v)^L) :
    F * (xs.map fun x => if P x then w x else 0).sum ≤ (xs.map w).sum := by
  obtain ⟨D,Y,hD,he,hu⟩ := hm
  have ha := Nat.add_pos_right t.u t.hv
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hD (Nat.pow_pos ha : 0 < (t.u+t.v)^B))
  refine Nat.le_trans ?_ hu
  clear hu
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    refine Nat.add_le_add ?_ (ih fun y hy => he y (List.mem_cons_of_mem _ hy))
    split
    · rename_i hx
      have h := gain (he x (by simp)) (hl x hx) hf
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = D*(t.u+t.v)^B*F*w x))
        (Nat.le_trans (Nat.mul_le_mul_right (w x) h) (Nat.le_of_eq (by ac_rfl)))
    · simp

private theorem bernoulli (a b n : Nat) :
    (b+n*a)*b^n ≤ b*(a+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc b ((a+b)^n)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (a+b) ih)
    have hh : (b+n.succ*a)*b ≤ (b+n*a)*(a+b) := by
      rw [Nat.succ_mul, Nat.add_mul, Nat.mul_add _ a, Nat.add_mul b (n*a) a]
      rw [Nat.add_mul (n*a) a b, Nat.add_mul b (n*a) b, Nat.mul_comm a b]
      omega
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = (b+n.succ*a)*b*b^n))
      (Nat.le_trans (Nat.mul_le_mul_right _ hh) (Nat.le_of_eq (by ac_rfl)))

theorem blockGain (ha : AtRisk d q t) : 2*t.v^(2*d) ≤ (t.u+t.v)^(2*d) := by
  apply Nat.le_of_mul_le_mul_left _ t.hv
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show t.v*2 ≤ t.v+2*d*t.u by
    have := ha.2; omega)) (bernoulli _ _ _)

theorem blocks {F n m : Nat} (h : F*t.v^m ≤ (t.u+t.v)^m) :
    F^n*t.v^(m*n) ≤ (t.u+t.v)^(m*n) := by
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h _

#print axioms moment_tail
end Potts
