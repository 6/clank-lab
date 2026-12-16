import Std

namespace Marin.Arithmetic

/-- The difference representation reduces integer arithmetic to natural arithmetic. -/
private abbrev diff := Int.subNatNat

private theorem diff_nat (a : Nat) : diff a 0 = Int.ofNat a := by
  unfold diff Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

private theorem diff_negSucc (a : Nat) : diff 0 (a + 1) = Int.negSucc a := rfl

private theorem diff_succ (a b : Nat) : diff (a + 1) (b + 1) = diff a b := by
  unfold diff Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

private theorem diff_ind (P : Nat → Nat → Prop)
    (pos : ∀ a, P a 0) (neg : ∀ b, P 0 (b + 1))
    (succ : ∀ a b, P a b → P (a + 1) (b + 1)) (a b : Nat) : P a b := by
  induction a generalizing b with
  | zero => cases b with
    | zero => exact pos 0
    | succ b => exact neg b
  | succ a ih => cases b with
    | zero => exact pos (a + 1)
    | succ b => exact succ a b (ih b)

private theorem diff_add (a b c d : Nat) : diff a b + diff c d = diff (a + c) (b + d) := by
  apply diff_ind (fun a b => diff a b + diff c d = diff (a + c) (b + d)) _ _ _ a b
  · intro a
    apply diff_ind (fun c d => diff a 0 + diff c d = diff (a + c) (0 + d)) _ _ _ c d
    · intro c
      rw [diff_nat, diff_nat, diff_nat]
      rfl
    · intro d
      rw [diff_nat, diff_negSucc, Nat.add_zero, Nat.zero_add]
      rfl
    · intro c d ih
      rw [diff_succ, Nat.add_succ a c, Nat.add_succ 0 d, diff_succ]
      exact ih
  · intro b
    apply diff_ind (fun c d => diff 0 (b + 1) + diff c d = diff (0 + c) (b + 1 + d)) _ _ _ c d
    · intro c
      rw [diff_negSucc, diff_nat, Nat.zero_add]
      rfl
    · intro d
      rw [diff_negSucc, diff_negSucc, Nat.zero_add, Nat.add_succ, diff_negSucc, Nat.succ_add]
      rfl
    · intro c d ih
      rw [diff_succ, Nat.add_succ 0 c, Nat.add_succ (b + 1) d, diff_succ]
      exact ih
  · intro a b ih
    rw [diff_succ, Nat.succ_add, Nat.succ_add, diff_succ]
    exact ih

private theorem diff_neg (a b : Nat) : -diff a b = diff b a := by
  apply diff_ind (fun a b => -diff a b = diff b a) _ _ _ a b
  · intro a
    cases a with
    | zero => rfl
    | succ a => rw [diff_nat, diff_negSucc]; rfl
  · intro a
    rw [diff_negSucc, diff_nat]
    rfl
  · intro a b ih
    rw [diff_succ, diff_succ]
    exact ih

private def plusPart : Int → Nat
  | .ofNat a => a
  | .negSucc _ => 0

private def minusPart : Int → Nat
  | .ofNat _ => 0
  | .negSucc b => b + 1

private theorem part_balance (a b : Nat) :
    plusPart (diff a b) + b = minusPart (diff a b) + a := by
  apply diff_ind (fun a b => plusPart (diff a b) + b = minusPart (diff a b) + a) _ _ _ a b
  · intro a
    rw [diff_nat]
    exact (Nat.zero_add a).symm
  · intro a
    rw [diff_negSucc]
    exact Nat.zero_add _
  · intro a b ih
    rw [diff_succ, Nat.add_succ, Nat.add_succ, ih]

private theorem diff_nonneg (a b : Nat) : Int.NonNeg (diff a b) ↔ b ≤ a := by
  apply diff_ind (fun a b => Int.NonNeg (diff a b) ↔ b ≤ a) _ _ _ a b
  · intro a
    rw [diff_nat]
    exact ⟨fun _ => Nat.zero_le _, fun _ => .mk _⟩
  · intro a
    rw [diff_negSucc]
    exact ⟨(fun h => nomatch h), fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  · intro a b ih
    rw [diff_succ]
    exact ⟨fun h => Nat.succ_le_succ (ih.mp h), fun h => ih.mpr (Nat.le_of_succ_le_succ h)⟩

private theorem diff_cancel (a b k : Nat) : diff (a + k) (b + k) = diff a b := by
  induction k with
  | zero => rfl
  | succ k => exact (diff_succ (a + k) (b + k)).trans ‹diff (a + k) (b + k) = diff a b›

private theorem diff_balance {a b c d : Nat} (h : a + d = c + b) :
    diff a b = diff c d := by
  calc
    diff a b = diff (a + d) (b + d) := (diff_cancel ..).symm
    _ = diff (c + b) (d + b) := by rw [← h, Nat.add_comm d b]
    _ = diff c d := diff_cancel ..

theorem cancel_eq_right {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem cancel_le_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem diff_balance_rev {a b c d : Nat} (h : diff a b = diff c d) :
    a + d = c + b := by
  have h1 := part_balance a b
  have h2 := part_balance c d
  rw [h] at h1
  let p := plusPart (diff c d)
  let n := minusPart (diff c d)
  change p + b = n + a at h1
  change p + d = n + c at h2
  apply cancel_eq_right (c := n)
  rw [Nat.add_comm _ n, Nat.add_comm _ n]
  calc
    n + (a + d) = (n + a) + d := (Nat.add_assoc ..).symm
    _ = (p + b) + d := congrArg (fun x => x + d) h1.symm
    _ = p + (b + d) := Nat.add_assoc ..
    _ = p + (d + b) := congrArg (p + ·) (Nat.add_comm ..)
    _ = (p + d) + b := (Nat.add_assoc ..).symm
    _ = (n + c) + b := congrArg (· + b) h2
    _ = n + (c + b) := Nat.add_assoc ..

/-- A proof that the signed value is represented by the difference of two natural numbers. -/
def Rep (x : Int) (p n : Nat) : Prop := x = diff p n

theorem rep_atom (x : Int) : Rep x (plusPart x) (minusPart x) := by
  cases x with
  | ofNat a => exact (diff_nat a).symm
  | negSucc a => exact (diff_negSucc a).symm

theorem rep_nat (a : Nat) : Rep (Int.ofNat a) a 0 := (diff_nat a).symm

theorem rep_add {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    Rep (x + y) (a + c) (b + d) := by
  change x = diff a b at hx
  change y = diff c d at hy
  change x + y = diff (a + c) (b + d)
  rw [hx, hy, diff_add]

theorem rep_neg {x : Int} {a b : Nat} (hx : Rep x a b) : Rep (-x) b a := by
  change x = diff a b at hx
  change -x = diff b a
  rw [hx, diff_neg]

theorem rep_sub {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    Rep (x - y) (a + d) (b + c) :=
  rep_add hx (rep_neg hy)

theorem rep_le {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    (x ≤ y) ↔ d + a ≤ c + b := by
  change Int.NonNeg (y - x) ↔ d + a ≤ c + b
  have e : y - x = diff (c + b) (d + a) := rep_sub hy hx
  rw [e]
  exact diff_nonneg ..

theorem rep_lt {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    (x < y) ↔ d + (a + 1) ≤ c + b := by
  change x + 1 ≤ y ↔ d + (a + 1) ≤ c + b
  have e : Rep (x + 1) (a + 1) b := rep_add hx (rep_nat 1)
  exact rep_le e hy

theorem rep_eq {x y : Int} {a b c d : Nat} (hx : Rep x a b) (hy : Rep y c d) :
    (x = y) ↔ a + d = c + b := by
  change x = diff a b at hx
  change y = diff c d at hy
  rw [hx, hy]
  exact ⟨diff_balance_rev, diff_balance⟩

theorem sub_zero (x : Int) : x - 0 = x := Int.add_zero x

theorem zero_add (x : Int) : 0 + x = x :=
  (rep_eq (rep_add (rep_nat 0) (rep_atom x)) (rep_atom x)).mpr
    (by rw [Nat.zero_add, Nat.zero_add])

theorem le_refl (x : Int) : x ≤ x :=
  (rep_le (rep_atom x) (rep_atom x)).mpr (Nat.le_of_eq (Nat.add_comm ..))

theorem le_of_lt {x y : Int} (h : x < y) : x ≤ y := by
  have p := rep_atom x
  have q := rep_atom y
  apply (rep_le p q).mpr
  exact Nat.le_trans (Nat.le_succ _) ((rep_lt p q).mp h)

theorem lt_of_lt_of_le {x y z : Int} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  have px := rep_atom x
  have py := rep_atom y
  have pz := rep_atom z
  have hp := Nat.add_le_add ((rep_lt px py).mp hxy) ((rep_le py pz).mp hyz)
  apply (rep_lt px pz).mpr
  have hpermL : minusPart z + (plusPart x + 1) + (plusPart y + minusPart y) =
        (minusPart y + (plusPart x + 1)) + (minusPart z + plusPart y) := by
          conv => lhs; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          conv => rhs; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hpermR : plusPart z + minusPart x + (plusPart y + minusPart y) =
        (plusPart y + minusPart x) + (plusPart z + minusPart y) := by
          conv => lhs; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          conv => rhs; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  exact cancel_le_right (hpermL ▸ hpermR ▸ hp)

theorem add_congr {a b c d : Nat} (hl : a = b) (hr : c = d) : a + c = b + d := by
  rw [hl, hr]

theorem cast_le {a b c d : Nat} (hl : a = b) (hr : c = d) (h : a ≤ c) : b ≤ d := by
  exact hl ▸ hr ▸ h

theorem cancel_common {a b c l r : Nat} (hl : a + c = l) (hr : b + c = r)
    (h : l ≤ r) : a ≤ b :=
  cancel_le_right (hl.symm ▸ hr.symm ▸ h)

end Marin.Arithmetic
