import Height
import Staircase
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace TwoAnchors
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

/-- Keep earlier rows for the middle-spoke test and later rows for the other test. -/
def side (v : Bool) (x a : α) : Prop := if v then x < a else a < x

open scoped Classical in
noncomputable def neighbors (S : Finset α) (E : α → β → Prop) (y : β) : Finset α :=
  S.filter fun x => E x y

open scoped Classical in
noncomputable def flank (T : Finset α) (a : α) (v : Bool) : Finset α :=
  T.filter fun x => side v x a

def marked (T : Finset α) (w : ℕ) (a : α) : Prop :=
  a ∈ T ∧ ∀ v, w ≤ (flank T a v).card

theorem few_left (T : Finset α) (w : ℕ) :
    (T.filter fun a => (flank T a true).card < w).card ≤ w := by
  classical
  let S := T.filter fun a => (flank T a true).card < w
  change S.card ≤ w
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨a, ha, greatest⟩ := exists_max_image S id h
  have hs : S ⊆ insert a (flank T a true) := by
    intro x hx
    rcases (show x ≤ a from greatest x hx).eq_or_lt with he | hl
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨(mem_filter.mp hx).1, hl⟩))
  have hz := (mem_filter.mp ha).2
  exact (card_le_card hs).trans ((card_insert_le _ _).trans hz)

theorem few_right (T : Finset α) (w : ℕ) :
    (T.filter fun a => (flank T a false).card < w).card ≤ w :=
  few_left (α := αᵒᵈ) T w

open scoped Classical in
theorem mark_cost (T : Finset α) (w : ℕ) :
    T.card ≤ (T.filter (marked T w)).card + 2*w := by
  let U := T.filter (marked T w)
  let L := T.filter fun a => (flank T a true).card < w
  let R := T.filter fun a => (flank T a false).card < w
  have hs : T ⊆ U ∪ (L ∪ R) := by
    intro x hx
    by_cases h : marked T w x
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx, h⟩))
    have hn : ¬ ∀ v, w ≤ (flank T x v).card := fun hz => h ⟨hx, hz⟩
    obtain ⟨v, hv⟩ := not_forall.mp hn
    apply mem_union.mpr
    right
    apply mem_union.mpr
    cases v
    · right; exact mem_filter.mpr ⟨hx, lt_of_not_ge hv⟩
    · left; exact mem_filter.mpr ⟨hx, lt_of_not_ge hv⟩
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add
      (few_left T w) (few_right T w))) _))

open scoped Classical in
omit [LinearOrder α] [LinearOrder β] in
theorem incidence (S : Finset α) (T : Finset β) (E : α → β → Prop) :
    ∑ x ∈ S, (T.filter (E x)).card = ∑ y ∈ T, (neighbors S E y).card := by
  simp only [neighbors, card_eq_sum_ones, sum_filter]
  exact sum_comm

def spanSize (d k : ℕ) := 4*d*(2*k+1)

open scoped Classical in
omit [LinearOrder β] in
theorem choose_mark {X : Finset α} {T : Finset β} {E : α → β → Prop} {n d k : ℕ}
    (dpos : 0 < d) (ht : T.card ≤ n) (hx : X.card = spanSize d k)
    (hE : ∀ x ∈ X, n ≤ d * (T.filter (E x)).card) :
    ∃ a ∈ X, ∃ Y ⊆ T, n ≤ 2*d*Y.card ∧
      ∀ y ∈ Y, marked (neighbors X E y) (2*k+1) a := by
  let w := 2*k+1
  let F := fun x y => marked (neighbors X E y) w x
  have bound (y : β) : (neighbors X E y).card ≤ (neighbors X F y).card + 2*w := by
    have h : (neighbors X E y).filter (marked (neighbors X E y) w) ⊆ neighbors X F y := by
      intro x hx'
      obtain ⟨hi, hm⟩ := mem_filter.mp hx'
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hm⟩
    exact (mark_cost _ _).trans (Nat.add_le_add_right (card_le_card h) _)
  have total : X.card * n ≤ d * ((∑ x ∈ X, (T.filter (F x)).card) + n * (2*w)) := by
    calc
      X.card * n = ∑ _x ∈ X, n := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ x ∈ X, d * (T.filter (E x)).card := sum_le_sum hE
      _ = d * ∑ y ∈ T, (neighbors X E y).card := by rw [← mul_sum, incidence]
      _ ≤ d * ∑ y ∈ T, ((neighbors X F y).card + 2*w) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun y _ => bound y)
      _ ≤ _ := by
        rw [sum_add_distrib, incidence, sum_const_nat (s := T) (m := 2*w)
          (f := fun _ => 2*w) (fun _ _ => rfl)]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  have half : X.card * n = 2 * (d * (n * (2*w))) := by
    rw [hx]; unfold spanSize w; ring
  have ne : X.Nonempty := card_pos.mp (hx.symm ▸
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) dpos) (Nat.succ_pos (2*k)))
  have avg : ∑ _x ∈ X, n ≤ ∑ x ∈ X, 2*d*(T.filter (F x)).card := by
    rw [sum_const_nat (f := fun _ => n) (m := n) (fun _ _ => rfl), ← mul_sum,
      Nat.mul_assoc]
    rw [Nat.mul_add] at total
    omega
  obtain ⟨a, ha, many⟩ := exists_le_of_sum_le ne avg
  exact ⟨a, ha, T.filter (F a), filter_subset _ _, many, fun _ hy => (mem_filter.mp hy).2⟩

/-- A staircase through the chosen columns, going down either specified flank
    of the marked row. The edge set retains the anchor test on every entry. -/
theorem flank_stair {X : Finset α} {Y : Finset β} {E : α → β → Prop}
    {a : α} {d k l : ℕ} (v b : Bool) (hkl : k ≤ l)
    (dpos : 0 < d) (hx : X.card = spanSize d l) (hy : Y.card = spanSize d k)
    (hm : ∀ y ∈ Y, marked (neighbors X E y) (2*l+1) a) :
    ∃ F : Finset (α × β), Nonempty (Walk F b k) ∧
      ∀ p ∈ F, p.1 ∈ X ∧ p.2 ∈ Y ∧ E p.1 p.2 ∧ E a p.2 ∧ side v p.1 a := by
  classical
  let F := (X ×ˢ Y).filter (fun p => E p.1 p.2 ∧ side v p.1 a)
  have edge (p) (hp : p ∈ F) : p.1 ∈ X ∧ p.2 ∈ Y ∧ E p.1 p.2 ∧ E a p.2 ∧ side v p.1 a := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp hp
    obtain ⟨h₄, h₅⟩ := mem_product.mp h₁
    exact ⟨h₄, h₅, h₂, (mem_filter.mp (hm _ h₅).1).2, h₃⟩
  have lower : Y.card * (2*l+1) ≤ F.card := by
    calc
      _ = ∑ _y ∈ Y, (2*l+1) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ y ∈ Y, (flank (neighbors X E y) a v).card :=
        sum_le_sum (fun y h => (hm y h).2 v)
      _ = _ := by
        simp only [F, flank, neighbors, filter_filter, card_eq_sum_ones, sum_filter,
          sum_product_right]
  have pos : 0 < spanSize d k :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) dpos) (Nat.succ_pos _)
  refine ⟨F, exists_walk X Y k b ?_ ?_, edge⟩
  · intro p hp
    exact ⟨(edge p hp).1, (edge p hp).2.1⟩
  · apply lt_of_lt_of_le _ lower
    rw [hx, hy]
    have mono : spanSize d k ≤ spanSize d l :=
      Nat.mul_le_mul_left _ (by omega)
    have hp : 0 < spanSize d l := pos.trans_le mono
    calc
      _ ≤ k * (spanSize d l + spanSize d l) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left mono _)
      _ = spanSize d l * (2*k) := by ring
      _ < spanSize d l * (2*k+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp
      _ = _ := by unfold spanSize; ring

#print axioms choose_mark
#print axioms flank_stair

end TwoAnchors
