import CutKernel

/- Pair half sums at a fixed plane. -/
namespace Potts.Cut

def gaussian (b : Rat) (x y : Nat) := (b⁻¹)^((x-y)^2 + (y-x)^2)

private theorem power_mul (b : Rat) (i : Nat) : (b*b)^i = b^(i+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Rat.pow_succ, ih, show i+1+(i+1) = i+i+1+1 by omega,
      Rat.pow_succ b, Rat.pow_succ b]
    grind

private theorem squared (x y : Nat) :
    (x-y)^2 + (y-x)^2 + (x*y+x*y) = x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (by omega : x ≤ x+a), Nat.add_sub_cancel_left]
    grind
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (by omega : y ≤ y+a), Nat.add_sub_cancel_left]
    grind

private theorem diagonal (b : Rat) (hb : 1 ≤ b) (x y : Nat) :
    gaussian b x y = (b*b)^(x*y) * (1 * (b⁻¹)^(x*x) * (b⁻¹)^(y*y)) := by
  have cancel (i : Nat) : b^i * (b⁻¹)^i = 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Rat.pow_succ, Rat.pow_succ]
      have he := Rat.mul_inv_cancel b (by grind)
      calc
        _ = (b^i * (b⁻¹)^i) * (b*b⁻¹) := by grind
        _ = _ := by rw [ih, he, Rat.mul_one]
  unfold gaussian
  rw [power_mul, Rat.one_mul, ← power_add, ← squared, power_add _ (_ + _) (x*y+x*y)]
  rw [← Rat.mul_assoc, Rat.mul_comm (b^_), Rat.mul_assoc, cancel, Rat.mul_one]

variable {α β : Type}

theorem edge (b : Rat) (hb : 1 ≤ b) (n : Nat) (f : α → Fin (n+1)) :
    Gram (fun x y => gaussian b (f x).val (f y).val) := by
  have hc : 1 ≤ b*b := by
    have := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ b by grind)
    grind
  obtain ⟨T,hT,he⟩ := powers _ hc n
  have h := (hT.reindex (fun i => (f i).val)).scale 1 (by decide)
    (fun i => (b⁻¹)^((f i).val*(f i).val))
  have eq : (fun x y => gaussian b (f x).val (f y).val) =
      (fun x y => T (f x).val (f y).val *
        (1 * (b⁻¹)^((f x).val*(f x).val) * (b⁻¹)^((f y).val*(f y).val))) := by
    funext x y
    rw [diagonal b hb, he _ (Nat.le_of_lt_succ (f x).isLt) _ (Nat.le_of_lt_succ (f y).isLt)]
  rw [eq]
  exact h

def seam (b : Rat) {n : Nat} (labels : List (α → Fin (n+1))) (x y : α) :=
  (labels.map fun f => gaussian b (f x).val (f y).val).prod

theorem product (b : Rat) (hb : 1 ≤ b) {n : Nat} (labels : List (α → Fin (n+1))) :
    Gram (seam b labels) := by
  induction labels with
  | nil => exact one
  | cons f fs ih => exact (edge b hb n f).mul ih

def total (xs : List α) (w : α → Rat) := (xs.map w).sum

private theorem times (xs : List α) (f : α → Rat) (b : Rat) :
    total xs (fun x => b * f x) = b * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

private theorem plus (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih]
    grind

def pair (K : α → α → Rat) (xs ys : List α) :=
  total xs fun x => total ys (K x)

private theorem split (K L : α → α → Rat) (xs ys : List α) :
    pair (fun x y => K x y + L x y) xs ys = pair K xs ys + pair L xs ys := by
  simp only [pair, plus]

private theorem outer (w : Rat) (f : α → Rat) (xs ys : List α) :
    pair (fun x y => w*f x*f y) xs ys = w * total xs f * total ys f := by
  unfold pair
  simp only [times]
  have he : (fun x => w * f x * total ys f) = (fun x => w * total ys f * f x) := by
    funext x; grind
  rw [he, times]
  grind

theorem reflect {K : α → α → Rat} (h : Gram K) (xs ys : List α) :
    2 * pair K xs ys ≤ pair K xs xs + pair K ys ys := by
  induction h with
  | rank w hw f =>
    rw [outer, outer, outer]
    let a := total xs f
    let b := total ys f
    have sq : 0 ≤ (a-b)*(a-b) := by
      by_cases hab : b ≤ a
      · exact Rat.mul_nonneg (by grind) (by grind)
      · have := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b-a by grind)
        grind
    have := Rat.mul_nonneg hw sq
    change 2 * (w*a*b) ≤ w*a*a + w*b*b
    grind
  | add _ _ ih jh =>
    rw [split, split, split]
    grind

/-- Sum over plane configurations. Each element of a half list encodes
    a configuration, its internal weight and its displaced cut labels. -/
theorem plane (b : Rat) (hb : 1 ≤ b) {n : Nat} (labels : List (α → Fin (n+1)))
    (w : α → Rat) (planes : List β) (p : β → Rat) (hp : ∀ t, 0 ≤ p t)
    (l r : β → List α) :
    let K := fun x y => seam b labels x y * (1 * w x * w y)
    let Z := fun (u v : β → List α) => total planes fun t => p t * pair K (u t) (v t)
    2 * Z l r ≤ Z l l + Z r r := by
  dsimp only
  have h := (product b hb labels).scale 1 (by decide) w
  induction planes with
  | nil => simp [total]; grind
  | cons t ts ih =>
    have hm := Rat.mul_le_mul_of_nonneg_left (reflect h (l t) (r t)) (hp t)
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    grind

#print axioms plane
end Potts.Cut
