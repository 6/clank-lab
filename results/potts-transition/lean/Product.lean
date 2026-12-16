import DisjointTilt
import SliceFinite

/- Cross-multiply at each tilt, so no conditional
   probabilities or choices of a limiting Gibbs measure enter the proof. -/
namespace Potts.FK
open scoped Classical
variable {α X : Type} [DecidableEq α] {ks : List α} {xs : List X}
  {E : X → (α → Bool) → Prop} {h : Nat} {w v : (α → Bool) → Nat}

noncomputable def onEvent (w : (α → Bool) → Nat) (E : (α → Bool) → Prop)
    (a : α → Bool) := if E a then w a else 0

def Lattice (w v : (α → Bool) → Nat) :=
  ∀ a b, w a * v b ≤ w (fun i => a i && b i) * v (fun i => a i || b i)

noncomputable def tipped (w : (α → Bool) → Nat) (E : X → (α → Bool) → Prop)
    (h : Nat) (xs : List X) (a : α → Bool) := w a * tilts xs E h a

theorem total_cons_tilt (x : X) :
    total ks (tipped w E h (x::xs)) = h * total ks (tipped w E h xs) +
      total ks (onEvent (tipped w E h xs) (E x)) := by
  unfold total
  rw [← SliceFinite.sum_mul, ← SliceFinite.sum_add]
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases ha : E x a
  · simp only [tipped, tilts, List.map_cons, List.prod_cons, ite_eq_left ha, onEvent,
      Nat.add_mul, Nat.one_mul, Nat.mul_add]
    ac_rfl
  · simp only [tipped, tilts, List.map_cons, List.prod_cons, ite_eq_right ha, onEvent, Nat.add_zero]
    ac_rfl

def Increasing (E : (α → Bool) → Prop) :=
  ∀ a b, (∀ i, a i = true → b i = true) → E a → E b

theorem product_upper {B : Nat}
    (hinc : ∀ x, Increasing (E x))
    (hdom : ∀ ys, ys.Sublist xs → Lattice (tipped w E h ys) v)
    (hb : ∀ x ∈ xs, total ks (onEvent v (E x)) ≤ B) :
    total ks (tipped w E h xs) * (total ks v)^xs.length ≤
      total ks w * (h * total ks v + B)^xs.length := by
  induction xs with
  | nil => simp [show tipped w E h [] = w from by funext a; simp [tipped, tilts]]
  | cons x xs ih =>
    let u := tipped w E h xs
    have hi := ih (fun ys hy => hdom ys (hy.cons x)) (fun y hy => hb y (by simp [hy]))
    have hg : total ks (onEvent u (E x)) * total ks v ≤ total ks u * B :=
      Nat.le_trans (holley ks u v (hdom xs ((List.Sublist.refl xs).cons x)) (E x) (hinc x))
        (Nat.mul_le_mul_left _ (hb x (by simp)))
    rw [total_cons_tilt, List.length_cons, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (h * total ks u * total ks v + total ks (onEvent u (E x)) * total ks v) *
          (total ks v)^xs.length := by rw [← Nat.add_mul]; unfold u; ac_rfl
      _ ≤ (h * total ks u * total ks v + total ks u * B) * (total ks v)^xs.length :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left hg _)
      _ = total ks u * (total ks v)^xs.length * (h * total ks v + B) := by
          rw [Nat.mul_add, Nat.add_mul]; ac_rfl
      _ ≤ _ := by rw [← Nat.mul_assoc (total ks w)]; exact Nat.mul_le_mul_right _ hi

theorem product_lower {A Z : Nat}
    (hinc : ∀ x, Increasing (E x)) (hw : Lattice w w) (hpos : 0 < total ks w)
    (ha : ∀ x ∈ xs, A * total ks w ≤ Z * total ks (onEvent w (E x))) :
    total ks w * (h*Z + A)^xs.length ≤ total ks (tipped w E h xs) * Z^xs.length := by
  induction xs with
  | nil => simp [show tipped w E h [] = w from by funext a; simp [tipped, tilts]]
  | cons x xs ih =>
    let u := tipped w E h xs
    have hu : Lattice w u := by
      intro a b
      unfold u tipped
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      apply Nat.mul_le_mul (hw a b)
      clear ha ih
      induction xs with
      | nil => exact Nat.le_refl _
      | cons y ys ih =>
        simp only [tilts, List.map_cons, List.prod_cons]
        apply Nat.mul_le_mul _ ih
        split
        · rename_i he
          rw [ite_eq_left (hinc y b _ (by intro i hi; simp [hi]) he)]; omega
        · split <;> omega
    have hg : total ks u * A ≤ Z * total ks (onEvent u (E x)) := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc
        _ = total ks u * (A * total ks w) := by ac_rfl
        _ ≤ total ks u * (Z * total ks (onEvent w (E x))) :=
          Nat.mul_le_mul_left _ (ha x (by simp))
        _ = Z * (total ks (onEvent w (E x)) * total ks u) := by ac_rfl
        _ ≤ Z * (total ks w * total ks (onEvent u (E x))) :=
          Nat.mul_le_mul_left _ (holley ks w u hu (E x) (hinc x))
        _ = _ := by ac_rfl
    specialize ih (fun y hy => ha y (by simp [hy]))
    rw [total_cons_tilt, List.length_cons, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ ih)
    calc
      _ = (total ks u * (h*Z) + total ks u * A) * Z^xs.length := by
        rw [← Nat.mul_add]; unfold u; ac_rfl
      _ ≤ (total ks u * (h*Z) + Z * total ks (onEvent u (E x))) * Z^xs.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left hg _)
      _ = _ := by rw [Nat.add_mul, Nat.add_mul]; unfold u; ac_rfl

theorem total_le (ks : List α) (h : ∀ a, w a ≤ v a) : total ks w ≤ total ks v := by
  unfold total
  induction configs ks with
  | nil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.add_le_add (h a) ih

theorem product_comparison {p : (α → Bool) → Nat} {A B Z C : Nat}
    (hinc : ∀ x, Increasing (E x))
    (hdom : ∀ ys, ys.Sublist xs → Lattice (tipped w E h ys) v)
    (hb : ∀ x ∈ xs, total ks (onEvent v (E x)) ≤ B)
    (hw : Lattice p p) (hp : 0 < total ks p)
    (ha : ∀ x ∈ xs, A * total ks p ≤ Z * total ks (onEvent p (E x)))
    (hle : ∀ a, p a ≤ w a) (hc : total ks w ≤ C * total ks p) :
    ((h*Z+A)*total ks v)^xs.length ≤ C * ((h*total ks v+B)*Z)^xs.length := by
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc]
  calc
    _ ≤ (total ks (tipped p E h xs) * Z^xs.length) * (total ks v)^xs.length :=
        Nat.mul_le_mul_right _ (product_lower hinc hw hp ha)
    _ ≤ (total ks (tipped w E h xs) * Z^xs.length) * (total ks v)^xs.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (total_le ks (fun a => Nat.mul_le_mul_right _ (hle a))))
    _ = (total ks (tipped w E h xs) * (total ks v)^xs.length) * Z^xs.length := by ac_rfl
    _ ≤ (total ks w * (h * total ks v + B)^xs.length) * Z^xs.length :=
        Nat.mul_le_mul_right _ (product_upper hinc hdom hb)
    _ ≤ (C * total ks p * (h * total ks v + B)^xs.length) * Z^xs.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by ac_rfl

end Potts.FK
