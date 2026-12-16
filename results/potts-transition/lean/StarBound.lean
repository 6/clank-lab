import EnergyCap

/- Singleton tilt to energy, with the colour
    union paid for only in the regime that needs a pressure estimate. -/
namespace Potts.Pressure
open SliceFinite

variable {α β : Type} {d q : Nat} {t : Odds}

def trigger (d q : Nat) := centreCap d q + d/1000

private theorem tailPrice (_hd : 1000000000 ≤ d) (ha : AtRisk d q t)
    (hr : q * t.v^(2*d) ≤ (t.u+t.v)^(2*d)) :
    5000*q*t.v^(2*d*14) ≤ (t.u+t.v)^(2*d*14) := by
  have hu := blocks (n := 13) (blockGain ha)
  have h := Nat.mul_le_mul hu hr
  rw [show 2*d*14 = 2*d*13+2*d by omega, Nat.pow_add t.v, Nat.pow_add (t.u+t.v)]
  calc
    _ ≤ 2^13*q*(t.v^(2*d*13)*t.v^(2*d)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q (by decide))
    _ = _ := by ac_rfl
    _ ≤ _ := h

private theorem tailRoom (hd : 1000000000 ≤ d) {c : Nat} (hc : trigger d q < c) :
    strength d * centreCap d q + 2*d*14 ≤ strength d * c := by
  unfold trigger at hc
  have h : centreCap d q + 15000 ≤ c := by omega
  have := Nat.mul_le_mul_left (strength d) h
  rw [Nat.mul_add] at this
  unfold strength at *
  omega

theorem sumMono (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem swapSum (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, sum_add, ih]

theorem sumConst (xs : List α) {w : α → Nat} {A B : Nat}
    (h : ∀ x ∈ xs, A * w x ≤ B) :
    A * (xs.map w).sum ≤ xs.length * B := by
  rw [← sum_mul]
  exact Nat.le_trans (sumMono xs (g := fun _ => B) h)
    (Nat.le_of_eq (by rw [List.map_const', List.sum_replicate_nat]))

private theorem sumMember (xs : List α) (f : α → Nat) (x : α) (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with e | he
    · subst y; exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih he) (Nat.le_add_left _ _)

theorem starBound (hq : 0 < q) (hd : 1000000000 ≤ d) (ha : AtRisk d q t)
    (hr : q * t.v^(2*d) ≤ (t.u+t.v)^(2*d))
    (xs : List α) (w : α → Nat) (C : α → Fin q → Nat) (a : α → Fin q)
    (hc : ∀ x, C x (a x) ≤ 2*d)
    (hm : ∀ j, Moment t xs w (fun x => strength d * C x j)
      (strength d * centreCap d q)) :
    5000 * (xs.map fun x => w x * C x (a x)).sum ≤
      (5000 * trigger d q + 2*d) * (xs.map w).sum := by
  let F := fun (x : α) (j : Fin q) => if trigger d q < C x j then w x else 0
  let G := fun x => ((List.finRange q).map (F x)).sum
  have hG : 5000*(xs.map G).sum ≤ (xs.map w).sum := by
    have ht (j : Fin q) (_ : j ∈ List.finRange q) :
        5000*q*(xs.map fun x => F x j).sum ≤ (xs.map w).sum :=
      moment_tail (hm j) (fun x => trigger d q < C x j)
        (fun _ h => tailRoom hd h) (tailPrice hd ha hr)
    have hh := sumConst (List.finRange q) (w := fun j => (xs.map fun x => F x j).sum) ht
    rw [List.length_finRange, ← swapSum xs (List.finRange q) F,
      Nat.mul_comm 5000, Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh hq
  have hpoint (x : α) (_ : x ∈ xs) : w x * C x (a x) ≤
      trigger d q * w x + 2*d * G x := by
    by_cases h : trigger d q < C x (a x)
    · have hg := sumMember (List.finRange q) (F x) (a x) (List.mem_finRange _)
      simp [F,h] at hg
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul (hc x) hg) (Nat.le_add_left _ _)
    · rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_gt h)) (Nat.le_add_right _ _)
  have hh := sumMono xs (f := fun x => w x * C x (a x))
    (g := fun x => trigger d q * w x + 2*d * G x) hpoint
  rw [sum_add, sum_mul, sum_mul] at hh
  refine Nat.le_trans (Nat.mul_le_mul_left 5000 hh) ?_
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 5000 (trigger d q), Nat.mul_left_comm 5000 (2*d)]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hG)

#print axioms starBound
end Potts.Pressure
