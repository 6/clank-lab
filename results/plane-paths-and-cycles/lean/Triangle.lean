import Mark
import Mathlib.Data.Fintype.Prod

namespace TwoAnchors
open Finset
variable {V : Type}

/-- A choice of initial cut at each vertex. A diagonal entry can be
    completed arbitrarily to make each row a permutation. -/
structure Ranks (V : Type) where
  atV : V → V → ℕ
  inj : ∀ a, Function.Injective (atV a)

def Ranks.earlier (R : Ranks V) (a i j : V) :=
  decide (R.atV a i < R.atV a j)

/-- Comparison at a after moving the cut to b. -/
def Ranks.cmp (R : Ranks V) (a b i j : V) :=
  R.earlier a i j ^^ R.earlier a i b ^^ R.earlier a j b

def Ranks.agree (R : Ranks V) (a b i j : V) :=
  R.cmp a b i j = R.cmp b a i j

def Ranks.flip (R : Ranks V) (a b c i : V) :=
  R.earlier a i b ^^ R.earlier a i c

def Ranks.parity (R : Ranks V) (a b c i : V) :=
  R.flip a b c i ^^ R.flip b a c i ^^ R.flip c a b i

theorem Ranks.reverse (R : Ranks V) (a b : V) {i j : V} (hne : i ≠ j) :
    R.cmp a b j i = !(R.cmp a b i j) := by
  have h : R.earlier a j i = !(R.earlier a i j) := by
    have hn := (R.inj a).ne hne
    unfold Ranks.earlier
    rcases lt_or_gt_of_ne hn with h | h <;> simp [h, h.not_gt]
  unfold Ranks.cmp
  rw [h, Bool.not_xor, Bool.not_xor, Bool.xor_assoc, Bool.xor_assoc,
    Bool.xor_comm (R.earlier a j b)]

theorem Ranks.change_cut (R : Ranks V) (a b c i j : V) :
    (R.cmp a b i j ^^ R.cmp a c i j) = (R.flip a b c i ^^ R.flip a b c j) := by
  unfold Ranks.cmp Ranks.flip
  generalize R.earlier a i j = x
  calc
    _ = ((x ^^ x) ^^ ((R.earlier a i b ^^ R.earlier a i c) ^^
        (R.earlier a j b ^^ R.earlier a j c))) := by simp only [Bool.xor_assoc, Bool.xor_left_comm]
    _ = _ := by simp

theorem Ranks.triangle (R : Ranks V) (a b c i j : V)
    (he : R.parity a b c i = R.parity a b c j) :
    R.agree a b i j ∨ R.agree a c i j ∨ R.agree b c i j := by
  have h : ((R.cmp a b i j ^^ R.cmp a c i j) ^^
      (R.cmp b a i j ^^ R.cmp b c i j) ^^ (R.cmp c a i j ^^ R.cmp c b i j)) = false := by
    rw [R.change_cut, R.change_cut, R.change_cut]
    calc
      _ = (R.parity a b c i ^^ R.parity a b c j) := by unfold Ranks.parity; simp only [Bool.xor_assoc, Bool.xor_left_comm]
      _ = _ := by rw [he, Bool.xor_self]
  unfold Ranks.agree
  by_contra! hh
  obtain ⟨h₁, h₂, h₃⟩ := hh
  rw [Bool.eq_not_of_ne h₁, Bool.eq_not_of_ne h₂, Bool.eq_not_of_ne h₃] at h
  generalize R.cmp b a i j = x, R.cmp c a i j = y, R.cmp c b i j = z at h
  cases x <;> cases y <;> cases z <;> contradiction

/-- Charge an agreeing pair to the first or second end as specified by d. -/
def Ranks.charge (R : Ranks V) (a b : V) (d : Bool) (i j : V) :=
  i ≠ j ∧ R.agree a b i j ∧ R.cmp a b i j = d

theorem Ranks.charged (R : Ranks V) {a b i j : V} (d : Bool) (hne : i ≠ j)
    (ha : R.agree a b i j) : R.charge a b d i j ∨ R.charge a b d j i := by
  by_cases hd : R.cmp a b i j = d
  · exact .inl ⟨hne, ha, hd⟩
  · exact .inr ⟨hne.symm, by
      unfold Ranks.agree
      rw [R.reverse a b hne, R.reverse b a hne, (show R.cmp a b i j = R.cmp b a i j from ha)],
      by rw [R.reverse a b hne, Bool.eq_not_of_ne hd, Bool.not_not]⟩

open scoped Classical in
theorem low_degree {W : Finset V} {t : ℕ} (f g h : V → V → Prop)
    (cover : ∀ i ∈ W, ∀ j ∈ W, i ≠ j →
      (f i j ∨ f j i) ∨ (g i j ∨ g j i) ∨ (h i j ∨ h j i))
    (df : ∀ i ∈ W, (W.filter (f i)).card ≤ t)
    (dg : ∀ i ∈ W, (W.filter (g i)).card ≤ t)
    (dh : ∀ i ∈ W, (W.filter (h i)).card ≤ t) :
    W.card ≤ 6*t+1 := by
  let total := fun p : V → V → Prop => ∑ i ∈ W, (W.filter (p i)).card
  have bound (p : V → V → Prop) (dp : ∀ i ∈ W, (W.filter (p i)).card ≤ t) :
      total p ≤ W.card*t :=
    (sum_le_sum dp).trans (sum_const_nat (f := fun _ => t) (fun _ _ => rfl)).le
  have dbl (p : V → V → Prop) : total (fun i j => p j i) = total p :=
    (incidence W W p).symm
  have row (i) (hi : i ∈ W) : W.card ≤ 1 +
      (W.filter (f i)).card + (W.filter fun j => f j i).card +
      (W.filter (g i)).card + (W.filter fun j => g j i).card +
      (W.filter (h i)).card + (W.filter fun j => h j i).card := by
    have sub : W ⊆ ((((({i} ∪ W.filter (f i)) ∪ W.filter fun j => f j i) ∪
        W.filter (g i)) ∪ W.filter fun j => g j i) ∪ W.filter (h i)) ∪
        W.filter fun j => h j i := by
      intro j hj
      simp only [mem_union, mem_singleton, mem_filter, hj, true_and]
      by_cases hij : i = j
      · simp [hij]
      rcases cover i hi j hj hij with (ha | ha) | (ha | ha) | (ha | ha) <;> simp [ha]
    have uni (A B : Finset V) (k : ℕ) (ha : A.card ≤ k) :
        (A ∪ B).card ≤ k + B.card := (card_union_le _ _).trans (Nat.add_le_add_right ha _)
    exact (card_le_card sub).trans (uni _ _ _ (uni _ _ _ (uni _ _ _ (uni _ _ _
      (uni _ _ _ (uni _ _ _ (card_singleton i).le))))))
  have big := sum_le_sum row
  simp only [sum_add_distrib, sum_const_nat (f := fun _ => W.card) (m := W.card) (fun _ _ => rfl), sum_const_nat (f := fun _ => 1) (m := 1) (fun _ _ => rfl), mul_one] at big
  change W.card * W.card ≤ W.card + total f + total (fun i j => f j i) +
    total g + total (fun i j => g j i) + total h + total (fun i j => h j i) at big
  rw [dbl f, dbl g, dbl h] at big
  have bf := bound f df
  have bg := bound g dg
  have bh := bound h dh
  by_contra! hn
  have hn' : W.card*(6*t+1) < W.card*W.card :=
    Nat.mul_lt_mul_of_pos_left hn (by omega)
  rw [show W.card*(6*t+1) = 6*(W.card*t)+W.card by ring] at hn'
  omega

#print axioms Ranks.triangle
#print axioms low_degree
end TwoAnchors
