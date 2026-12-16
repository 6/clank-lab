import Constant

/- A one-sided second moment needs only a
   conditional upper bound, without independence or identically
   distributed trials. All quantities have cleared denominators. -/
namespace Potts.Reservoir
open Pressure SliceFinite
variable {α : Type}

def excess (D M : Nat) (T : Nat → α → Nat) (i : Nat) (x : α) :=
  D*T i x - M*i

def avg (xs : List α) (w f : α → Nat) := (xs.map fun x => w x*f x).sum

private theorem scale (xs : List α) (w f : α → Nat) (a : Nat) :
    avg xs w (fun x => a*f x) = a*avg xs w f := by
  unfold avg
  simp only [Nat.mul_left_comm (w _) a, sum_mul]

private theorem linear (xs : List α) (w f g : α → Nat) :
    avg xs w (fun x => f x + g x) = avg xs w f + avg xs w g := by
  unfold avg
  simp only [Nat.mul_add, sum_add]

private theorem stepBound (a b M D : Nat) (hM : M ≤ D) (hb : b ≤ D) :
    (a+b-M)^2 + 2*M*a ≤ a^2 + D^2 + 2*a*b := by
  by_cases h : M ≤ a+b
  · obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h
    rw [hc,Nat.add_sub_cancel_left]
    rcases Nat.le_total M b with hmb | hmb
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hmb
      have eq : c^2 + 2*M*a = a^2 + u^2 + 2*a*b := by
        rw [show c = a+u by omega, hu]
        grind
      rw [eq]
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
        (Nat.pow_le_pow_left (by omega) 2)) (Nat.le_refl _)
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hmb
      have eq : c^2 + 2*M*a = a^2 + u^2 + 2*a*b := by
        rw [show a = c+u by omega, hu]
        grind
      rw [eq]
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
        (Nat.pow_le_pow_left (by omega) 2)) (Nat.le_refl _)
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ M)
    have eq : 2*M*a + u^2 = a^2 + M^2 := by rw [hu]; grind
    have h' := Nat.pow_le_pow_left hM 2
    rw [Nat.sub_eq_zero_of_le (by omega)]
    omega

/-- Test the conditional success probability with the previous positive
    excess. Full conditioning on the preceding indicators suffices. -/
structure Control (xs : List α) (w : α → Nat) (D M L : Nat) (T : Nat → α → Nat) : Prop where
  valid : M ≤ D
  start : ∀ x, T 0 x = 0
  next : ∀ i < L, ∀ x, T i x ≤ T (i+1) x ∧ T (i+1) x ≤ T i x + 1
  drift : ∀ i < L,
    avg xs w (fun x => excess D M T i x * (D*(T (i+1) x - T i x))) ≤
    M * avg xs w (excess D M T i)

variable {xs : List α} {w : α → Nat} {D M L : Nat} {T : Nat → α → Nat}

theorem variance (hc : Control xs w D M L T) (i : Nat) (hi : i ≤ L) :
    avg xs w (fun x => (excess D M T i x)^2) ≤ i*(D^2*(xs.map w).sum) := by
  induction i with
  | zero => simp [avg,excess,hc.start,List.map_const',List.sum_replicate_nat]
  | succ i ih =>
    let X := excess D M T i
    let Y := excess D M T (i+1)
    let U := fun x => D*(T (i+1) x - T i x)
    have hi' : i < L := hi
    have hp (x : α) (_ : x ∈ xs) :
        w x * ((Y x)^2 + 2*M*X x) ≤
        w x * ((X x)^2 + D^2 + 2*(X x*U x)) := by
      obtain ⟨hl,hu⟩ := hc.next i hi' x
      have hb : U x ≤ D := Nat.le_trans (Nat.mul_le_mul_left D
        (by omega : T (i+1) x - T i x ≤ 1)) (Nat.le_of_eq (Nat.mul_one _))
      have h : Y x ≤ X x + U x - M := by
        have hh := Nat.mul_le_mul_left D hl
        unfold X Y U excess
        rw [Nat.mul_sub, Nat.mul_succ M]
        omega
      apply Nat.mul_le_mul_left
      rw [← Nat.mul_assoc 2 (X x)]
      exact Nat.le_trans (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.le_refl _))
        (stepBound _ _ _ _ hc.valid hb)
    have h : avg xs w (fun x => (Y x)^2 + 2*M*X x) ≤
        avg xs w (fun x => (X x)^2 + D^2 + 2*(X x*U x)) :=
      sumMono xs hp
    rw [linear,linear,linear,scale,scale,Nat.mul_assoc 2 M] at h
    have ec : avg xs w (fun _ => D^2) = D^2 * (xs.map w).sum := by
      unfold avg
      simp only [Nat.mul_comm _ (D^2),sum_mul]
    rw [ec] at h
    have hd : avg xs w (fun x => X x*U x) ≤ M * avg xs w X := hc.drift i hi'
    have h₀ : avg xs w (fun x => (X x)^2) ≤ i*(D^2*(xs.map w).sum) := ih (by omega)
    change avg xs w (fun x => (Y x)^2) ≤ _
    rw [Nat.succ_mul]
    omega

theorem tail (hc : Control xs w D M L T) (J P : Nat)
    (hj : 0 < J) (hp : P * (L * D^2) ≤ J^2) :
    P * (xs.map fun x => if J ≤ excess D M T L x then w x else 0).sum ≤ (xs.map w).sum := by
  let X := excess D M T L
  let f := fun x => if J ≤ X x then w x else 0
  have hh : J^2 * (xs.map f).sum ≤ avg xs w (fun x => (X x)^2) := by
    rw [← sum_mul]
    apply sumMono
    intro x _
    unfold f
    split
    · rename_i h
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    · simp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hj : 0 < J^2)
  rw [Nat.mul_left_comm]
  have h := Nat.mul_le_mul_left P (Nat.le_trans hh (variance hc L (Nat.le_refl _)))
  refine Nat.le_trans h ?_
  rw [← Nat.mul_assoc L, ← Nat.mul_assoc P]
  exact Nat.mul_le_mul_right _ hp

#print axioms tail
end Potts.Reservoir
