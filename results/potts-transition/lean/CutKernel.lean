import Std

/- Finite rational reflection kernel, no Fourier integral. -/
namespace Potts.Cut

/-- Weighted outer products. No square roots are needed. -/
inductive Gram {α : Type} : (α → α → Rat) → Prop
  | rank (w : Rat) (hw : 0 ≤ w) (f : α → Rat) : Gram (fun x y => w * f x * f y)
  | add {K L} : Gram K → Gram L → Gram (fun x y => K x y + L x y)

variable {α β : Type} {K L : α → α → Rat}

theorem Gram.reindex (h : Gram K) (f : β → α) : Gram (fun x y => K (f x) (f y)) := by
  induction h with
  | rank w hw g => exact .rank w hw (fun x => g (f x))
  | add _ _ ih jh => exact ih.add jh

theorem Gram.scale (h : Gram K) (w : Rat) (hw : 0 ≤ w) (f : α → Rat) :
    Gram (fun x y => K x y * (w * f x * f y)) := by
  induction h with
  | rank v hv g =>
    have he : (fun x y => v * g x * g y * (w * f x * f y)) =
        (fun x y => v*w * (g x*f x) * (g y*f y)) := by funext x y; grind
    rw [he]
    exact .rank _ (Rat.mul_nonneg hv hw) (fun x => g x*f x)
  | @add M N _ _ ih jh =>
    simp only [Rat.add_mul]
    exact ih.add jh

theorem Gram.mul (h : Gram K) (g : Gram L) : Gram (fun x y => K x y * L x y) := by
  induction g with
  | rank w hw f => exact h.scale w hw f
  | add _ _ ih jh =>
    simp only [Rat.mul_add]
    exact ih.add jh

theorem one : Gram (α := α) (fun _ _ => 1) := by
  simpa using Gram.rank 1 (by decide) (fun _ : α => 1)

def acc (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | i+1 => acc f i + f i

theorem acc_add (f g : Nat → Rat) (n : Nat) :
    acc (fun i => f i + g i) n = acc f n + acc g n := by
  induction n with
  | zero => simp [acc]; grind
  | succ n ih => simp only [acc, ih]; grind

theorem acc_right (f : Nat → Rat) (n : Nat) (a : Rat) :
    acc (fun i => f i * a) n = acc f n * a := by
  induction n with
  | zero => simp [acc]
  | succ n ih => simp only [acc, ih]; grind

theorem acc_left (f : Nat → Rat) (n : Nat) (a : Rat) :
    acc (fun i => a * f i) n = a * acc f n := by
  induction n with
  | zero => simp [acc]
  | succ n ih => simp only [acc, ih]; grind

def box (T : Nat → Nat → Rat) (x y : Nat) :=
  acc (fun i => acc (T i) y) x

theorem integral {T : Nat → Nat → Rat} (h : Gram T) : Gram (box T) := by
  induction h with
  | rank w hw f =>
    have he : box (fun x y => w * f x * f y) =
        (fun x y => w * acc f x * acc f y) := by
      funext x y
      simp only [box, acc_left, acc_right]
    rw [he]
    exact .rank w hw (acc f)
  | @add M N _ _ ih jh =>
    have he : box (fun x y => M x y + N x y) =
        (fun x y => box M x y + box N x y) := by
      funext x y
      simp only [box, acc_add]
    rw [he]
    exact ih.add jh

theorem power_add (c : Rat) (m n : Nat) : c^(m+n) = c^m * c^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

private theorem telescope (c : Rat) (T : Nat → Nat → Rat) (x y : Nat)
    (h : ∀ i < x, ∀ j < y, T i j =
      c^((i+1)*(j+1)) - c^((i+1)*j) - (c^(i*(j+1)) - c^(i*j))) :
    1 + box T x y = c^(x*y) := by
  induction x with
  | zero => simp [box, acc]; grind
  | succ x ih =>
    have hx := ih (fun i hi => h i (by omega))
    have aux (n : Nat) (hn : n ≤ y) : acc (T x) n = c^((x+1)*n) - c^(x*n) := by
      induction n with
      | zero => simp [acc]; grind
      | succ n ih' =>
        rw [acc, ih' (by omega), h x (by omega) n hn]
        grind
    unfold box at *
    rw [acc, aux y (by omega)]
    grind

/-- A finite extension on the whole index type avoids boundary subtypes
    in the two partial sums. -/
theorem powers (c : Rat) (hc : 1 ≤ c) (n : Nat) :
    ∃ T : Nat → Nat → Rat, Gram T ∧ ∀ x ≤ n, ∀ y ≤ n, T x y = c^(x*y) := by
  induction n with
  | zero =>
    refine ⟨_, one, ?_⟩
    intro x hx y hy
    simp [show x = 0 by omega]
  | succ n ih =>
    obtain ⟨U,hU,hu⟩ := ih
    let T := fun i j => U i j * (1 * (c^i-1) * (c^j-1)) +
      U i j * ((c-1) * c^i * c^j)
    have ht : Gram T := (hU.scale 1 (by decide) (fun i => c^i-1)).add
      (hU.scale (c-1) (by grind) (fun i => c^i))
    refine ⟨_, one.add (integral ht), ?_⟩
    intro x hx y hy
    apply telescope
    intro i hi j hj
    unfold T
    rw [hu i (by omega) j (by omega), Nat.succ_mul, Nat.succ_mul, Nat.mul_succ]
    simp only [power_add, Rat.pow_succ]
    grind

#print axioms powers
end Potts.Cut
