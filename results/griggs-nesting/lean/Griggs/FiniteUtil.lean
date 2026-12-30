/-!
# Finite Counting and Summation Utilities on `Fin n`

Pure Lean 4 core utilities for predicates, cardinalities, sums, double counting,
inclusion-exclusion, injective maps, and pigeonhole on `Fin n`.
-/

namespace Griggs

open Classical

/-- Sum of `f : Fin n → Nat` over all elements of `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

/-- Cardinality of a predicate `S : Fin n → Prop`. -/
noncomputable def cardPred (n : Nat) (S : Fin n → Prop) : Nat :=
  sumFin (fun x : Fin n => if S x then 1 else 0)

/-! ## Basic list sum lemmas -/

theorem list_sum_map_zero {α : Type} (l : List α) :
    (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; omega

theorem list_sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_add]

theorem list_sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_mul]

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem list_sum_map_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  have h1 := list_sum_map_le l f g (fun x hx => Nat.le_of_eq (h x hx))
  have h2 := list_sum_map_le l g f (fun x hx => Nat.le_of_eq (h x hx).symm)
  omega

theorem list_sum_map_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (list_sum_map_zero lb).symm
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← list_sum_map_add]

theorem list_sum_mem_le {α : Type} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    cases hx with
    | head => omega
    | tail _ h =>
      have := ih h
      omega

theorem list_sum_eq_single {α : Type} (l : List α) (hnd : l.Nodup) (f : α → Nat)
    (x : α) (hx : x ∈ l) (hz : ∀ y ∈ l, y ≠ x → f y = 0) :
    (l.map f).sum = f x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    cases hx with
    | head =>
      have ht : (t.map f).sum = 0 := by
        have h0 := list_sum_map_congr t f (fun _ => 0) (fun y hy =>
          hz y (List.mem_cons_of_mem x hy) (fun h => hnd.1 (h ▸ hy)))
        rw [h0, list_sum_map_zero]
      omega
    | tail _ hmem =>
      have ha : f a = 0 := hz a (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hmem))
      have ht := ih hnd.2 hmem (fun y hy hne => hz y (List.mem_cons_of_mem a hy) hne)
      omega

theorem list_sum_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    constructor
    · intro h x hx
      rcases hx with rfl | ht
      · omega
      · exact ih.mp (by omega) x ht
    · intro h
      have ha := h a (Or.inl rfl)
      have ht := ih.mpr (fun x hx => h x (Or.inr hx))
      omega

theorem list_sum_pos_iff {α : Type} (l : List α) (f : α → Nat) :
    0 < (l.map f).sum ↔ ∃ x ∈ l, 0 < f x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hall : ∀ x ∈ l, f x = 0 := by
      intro x hx
      apply Classical.byContradiction
      intro hnz
      exact hne ⟨x, hx, Nat.pos_of_ne_zero hnz⟩
    have := (list_sum_eq_zero_iff l f).mpr hall
    omega
  · rintro ⟨x, hx, hpos⟩
    have := list_sum_mem_le l f hx
    omega

/-! ## `sumFin` lemmas -/

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => 0) = 0 :=
  list_sum_map_zero (List.finRange n)

theorem sumFin_const (n c : Nat) : sumFin (fun _ : Fin n => c) = n * c := by
  unfold sumFin
  rw [list_sum_map_const, List.length_finRange]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun x => f x + g x) = sumFin f + sumFin g :=
  list_sum_map_add (List.finRange n) f g

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun x => c * f x) = c * sumFin f :=
  list_sum_map_mul_left (List.finRange n) c f

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin (fun x => f x * c) = sumFin f * c :=
  list_sum_map_mul_right (List.finRange n) f c

theorem sumFin_le {n : Nat} (f g : Fin n → Nat) (h : ∀ x, f x ≤ g x) :
    sumFin f ≤ sumFin g :=
  list_sum_map_le (List.finRange n) f g (fun x _ => h x)

theorem sumFin_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ x, f x = g x) :
    sumFin f = sumFin g :=
  list_sum_map_congr (List.finRange n) f g (fun x _ => h x)

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun a => sumFin (fun b => f a b)) =
    sumFin (fun b => sumFin (fun a => f a b)) :=
  list_sum_map_swap (List.finRange m) (List.finRange n) f

theorem sumFin_single_le {n : Nat} (f : Fin n → Nat) (x : Fin n) :
    f x ≤ sumFin f :=
  list_sum_mem_le (List.finRange n) f (List.mem_finRange x)

theorem sumFin_eq_single {n : Nat} (f : Fin n → Nat) (x : Fin n)
    (hz : ∀ y, y ≠ x → f y = 0) :
    sumFin f = f x :=
  list_sum_eq_single (List.finRange n) (List.nodup_finRange n) f x
    (List.mem_finRange x) (fun y _ hne => hz y hne)

theorem sumFin_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    sumFin f = 0 ↔ ∀ x, f x = 0 := by
  unfold sumFin
  rw [list_sum_eq_zero_iff]
  exact ⟨fun h x => h x (List.mem_finRange x), fun h x _ => h x⟩

theorem sumFin_pos_iff {n : Nat} (f : Fin n → Nat) :
    0 < sumFin f ↔ ∃ x, 0 < f x := by
  unfold sumFin
  rw [list_sum_pos_iff]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, List.mem_finRange x, h⟩⟩

theorem sumFin_ite_single {n : Nat} (x : Fin n) (v : Nat) :
    sumFin (fun y : Fin n => if y = x then v else 0) = v := by
  rw [sumFin_eq_single _ x (fun y hy => by simp [hy])]
  simp

theorem sumFin_ite_single_symm {n : Nat} (x : Fin n) (v : Nat) :
    sumFin (fun y : Fin n => if x = y then v else 0) = v := by
  rw [sumFin_eq_single _ x (fun y hy => by simp [Ne.symm hy])]
  simp

theorem sumFin_update {n : Nat} (f : Fin n → Nat) (x : Fin n) (v : Nat) :
    sumFin (fun y => if y = x then v else f y) + f x = sumFin f + v := by
  have h1 : sumFin (fun y => (if y = x then v else f y) + (if y = x then f x else 0)) =
            sumFin (fun y => f y + (if y = x then v else 0)) := by
    apply sumFin_congr
    intro y
    by_cases hy : y = x
    · subst hy; simp [Nat.add_comm]
    · simp [hy]
  rw [sumFin_add, sumFin_add, sumFin_ite_single, sumFin_ite_single] at h1
  exact h1

theorem sumFin_split_pred {n : Nat} (P : Fin n → Prop) (f : Fin n → Nat) :
    sumFin (fun x => if P x then f x else 0) + sumFin (fun x => if ¬ P x then f x else 0) =
    sumFin f := by
  rw [← sumFin_add]
  apply sumFin_congr
  intro x
  by_cases hx : P x <;> simp [hx]

/-- Reindexing `sumFin` along a bijection `e : Fin m → Fin n` with inverse `eInv`. -/
theorem sumFin_bijection {m n : Nat} (e : Fin m → Fin n) (eInv : Fin n → Fin m)
    (hl : ∀ x, eInv (e x) = x) (hr : ∀ y, e (eInv y) = y) (f : Fin n → Nat) :
    sumFin (fun x => f (e x)) = sumFin f := by
  calc sumFin (fun x => f (e x))
      = sumFin (fun x => sumFin (fun y => if e x = y then f y else 0)) := by
        apply sumFin_congr; intro x
        rw [sumFin_eq_single _ (e x) (fun y hy => by simp [Ne.symm hy])]
        simp
    _ = sumFin (fun y => sumFin (fun x => if e x = y then f y else 0)) := sumFin_swap _
    _ = sumFin f := by
        apply sumFin_congr; intro y
        rw [sumFin_eq_single _ (eInv y) (fun x hx => by
          have hne : e x ≠ y := fun heq => hx (by rw [← hl x, heq])
          simp [hne])]
        simp [hr y]

/-- Reindexing `sumFin` along an injection `e : Fin m → Fin n` into a subset. -/
theorem sumFin_injection {m n : Nat} (e : Fin m → Fin n)
    (hinj : ∀ x₁ x₂, e x₁ = e x₂ → x₁ = x₂) (f : Fin n → Nat) :
    sumFin (fun x => f (e x)) = sumFin (fun y => if ∃ x, e x = y then f y else 0) := by
  calc sumFin (fun x => f (e x))
      = sumFin (fun x => sumFin (fun y => if e x = y then f y else 0)) := by
        apply sumFin_congr; intro x
        rw [sumFin_eq_single _ (e x) (fun y hy => by simp [Ne.symm hy])]
        simp
    _ = sumFin (fun y => sumFin (fun x => if e x = y then f y else 0)) := sumFin_swap _
    _ = sumFin (fun y => if ∃ x, e x = y then f y else 0) := by
        apply sumFin_congr; intro y
        by_cases hy : ∃ x, e x = y
        · rcases hy with ⟨x₀, hx₀⟩
          simp only [show ∃ x, e x = y from ⟨x₀, hx₀⟩, ite_true]
          rw [sumFin_eq_single _ x₀ (fun x hx => by
            have hne : e x ≠ y := fun heq => hx (hinj x x₀ (heq.trans hx₀.symm))
            simp [hne])]
          simp [hx₀]
        · simp only [hy, ite_false]
          rw [sumFin_eq_zero_iff]
          intro x
          have hne : e x ≠ y := fun heq => hy ⟨x, heq⟩
          simp [hne]

theorem sumFin_prod_le_mul {m n : Nat} (f : Fin m → Fin n → Nat) (c : Nat)
    (h : ∀ a b, f a b ≤ c) :
    sumFin (fun a => sumFin (fun b => f a b)) ≤ m * (n * c) := by
  calc sumFin (fun a => sumFin (fun b => f a b))
      ≤ sumFin (fun _ : Fin m => n * c) := by
        apply sumFin_le; intro a
        calc sumFin (fun b => f a b)
            ≤ sumFin (fun _ : Fin n => c) := sumFin_le _ _ (h a)
          _ = n * c := sumFin_const n c
    _ = m * (n * c) := sumFin_const m (n * c)

/-! ## `cardPred` lemmas -/

theorem cardPred_false (n : Nat) : cardPred n (fun _ => False) = 0 := by
  unfold cardPred
  rw [sumFin_congr _ (fun _ => 0) (fun _ => by simp)]
  exact sumFin_zero n

theorem cardPred_true (n : Nat) : cardPred n (fun _ => True) = n := by
  unfold cardPred
  rw [sumFin_congr _ (fun _ => 1) (fun _ => by simp), sumFin_const, Nat.mul_one]

theorem cardPred_le_n (n : Nat) (S : Fin n → Prop) : cardPred n S ≤ n := by
  calc cardPred n S ≤ cardPred n (fun _ => True) := by
        unfold cardPred; apply sumFin_le; intro x; split <;> simp
    _ = n := cardPred_true n

theorem cardPred_congr {n : Nat} (S T : Fin n → Prop) (h : ∀ x, S x ↔ T x) :
    cardPred n S = cardPred n T := by
  unfold cardPred
  apply sumFin_congr; intro x
  by_cases hx : S x
  · have ht : T x := (h x).mp hx
    simp [hx, ht]
  · have hnt : ¬ T x := fun ht => hx ((h x).mpr ht)
    simp [hx, hnt]

theorem cardPred_mono {n : Nat} (S T : Fin n → Prop) (h : ∀ x, S x → T x) :
    cardPred n S ≤ cardPred n T := by
  unfold cardPred
  apply sumFin_le; intro x
  by_cases hx : S x
  · have ht : T x := h x hx
    simp [hx, ht]
  · simp [hx]

theorem cardPred_compl {n : Nat} (S : Fin n → Prop) :
    cardPred n S + cardPred n (fun x => ¬ S x) = n := by
  unfold cardPred
  rw [← sumFin_add]
  rw [sumFin_congr _ (fun _ => 1) (fun x => by by_cases hx : S x <;> simp [hx])]
  rw [sumFin_const, Nat.mul_one]

theorem cardPred_inter_add_union {n : Nat} (S T : Fin n → Prop) :
    cardPred n (fun x => S x ∧ T x) + cardPred n (fun x => S x ∨ T x) =
    cardPred n S + cardPred n T := by
  unfold cardPred
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro x
  by_cases hs : S x <;> by_cases ht : T x <;> simp [hs, ht]

theorem cardPred_inter_ge {n : Nat} (S T : Fin n → Prop) :
    cardPred n S + cardPred n T ≤ cardPred n (fun x => S x ∧ T x) + n := by
  have h1 := cardPred_inter_add_union S T
  have h2 := cardPred_le_n n (fun x => S x ∨ T x)
  omega

theorem cardPred_union_disjoint {n : Nat} (S T : Fin n → Prop)
    (hdisj : ∀ x, ¬ (S x ∧ T x)) :
    cardPred n (fun x => S x ∨ T x) = cardPred n S + cardPred n T := by
  have h1 := cardPred_inter_add_union S T
  have h0 : cardPred n (fun x => S x ∧ T x) = 0 := by
    rw [cardPred_congr _ (fun _ => False) (fun x => ⟨hdisj x, False.elim⟩)]
    exact cardPred_false n
  omega

theorem cardPred_singleton {n : Nat} (x : Fin n) :
    cardPred n (fun y => y = x) = 1 := by
  unfold cardPred
  rw [sumFin_eq_single _ x (fun y hy => by simp [hy])]
  simp

theorem cardPred_singleton_symm {n : Nat} (x : Fin n) :
    cardPred n (fun y => x = y) = 1 := by
  unfold cardPred
  rw [sumFin_eq_single _ x (fun y hy => by simp [Ne.symm hy])]
  simp

theorem cardPred_pos_iff {n : Nat} (S : Fin n → Prop) :
    0 < cardPred n S ↔ ∃ x, S x := by
  unfold cardPred
  rw [sumFin_pos_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : S x
    · exact ⟨x, h⟩
    · simp [h] at hx
  · rintro ⟨x, hx⟩
    exact ⟨x, by simp [hx]⟩

theorem cardPred_eq_zero_iff {n : Nat} (S : Fin n → Prop) :
    cardPred n S = 0 ↔ ∀ x, ¬ S x := by
  constructor
  · intro h x hx
    have hpos : 0 < cardPred n S := (cardPred_pos_iff S).mpr ⟨x, hx⟩
    omega
  · intro h
    rw [cardPred_congr S (fun _ => False) (fun x => ⟨h x, False.elim⟩)]
    exact cardPred_false n

theorem cardPred_eq_n_iff {n : Nat} (S : Fin n → Prop) :
    cardPred n S = n ↔ ∀ x, S x := by
  have hc := cardPred_compl S
  constructor
  · intro h x
    have h0 : cardPred n (fun y => ¬ S y) = 0 := by omega
    apply Classical.byContradiction
    intro hns
    exact (cardPred_eq_zero_iff _).mp h0 x hns
  · intro h
    rw [cardPred_congr S (fun _ => True) (fun x => ⟨fun _ => trivial, fun _ => h x⟩)]
    exact cardPred_true n

theorem cardPred_lt_of_strict_sub {n : Nat} (S T : Fin n → Prop)
    (hsub : ∀ x, S x → T x) (x : Fin n) (hxT : T x) (hxS : ¬ S x) :
    cardPred n S < cardPred n T := by
  have h1 : cardPred n (fun y => S y ∨ y = x) = cardPred n S + 1 := by
    rw [cardPred_union_disjoint S (fun y => y = x) (fun y ⟨hs, hy⟩ => hxS (hy ▸ hs))]
    rw [cardPred_singleton]
  have h2 : cardPred n (fun y => S y ∨ y = x) ≤ cardPred n T := by
    apply cardPred_mono; intro y hy
    rcases hy with hs | rfl
    · exact hsub y hs
    · exact hxT
  omega

theorem cardPred_insert {n : Nat} (S : Fin n → Prop) (x : Fin n) (hns : ¬ S x) :
    cardPred n (fun y => S y ∨ y = x) = cardPred n S + 1 := by
  rw [cardPred_union_disjoint S (fun y => y = x) (fun y ⟨hs, hy⟩ => hns (hy ▸ hs))]
  rw [cardPred_singleton]

theorem cardPred_erase {n : Nat} (S : Fin n → Prop) (x : Fin n) (hs : S x) :
    cardPred n (fun y => S y ∧ y ≠ x) + 1 = cardPred n S := by
  have h := cardPred_insert (fun y => S y ∧ y ≠ x) x (fun ⟨_, hne⟩ => hne rfl)
  rw [cardPred_congr (fun y => (S y ∧ y ≠ x) ∨ y = x) S (fun y => by
    constructor
    · rintro (⟨hsy, _⟩ | rfl)
      · exact hsy
      · exact hs
    · intro hsy
      by_cases hy : y = x
      · exact Or.inr hy
      · exact Or.inl ⟨hsy, hy⟩)] at h
  exact h.symm

/-- BiUnion cardinality bound: `|⋃_{a ∈ A} F(a)| ≤ ∑_{a ∈ A} |F(a)|`. -/
theorem cardPred_exists_le_sum {m n : Nat} (A : Fin m → Prop) (F : Fin m → Fin n → Prop) :
    cardPred n (fun y => ∃ a, A a ∧ F a y) ≤
    sumFin (fun a => if A a then cardPred n (F a) else 0) := by
  have hstep1 : cardPred n (fun y => ∃ a, A a ∧ F a y) ≤
      sumFin (fun y => sumFin (fun a => if A a ∧ F a y then 1 else 0)) := by
    unfold cardPred
    apply sumFin_le; intro y
    by_cases hy : ∃ a, A a ∧ F a y
    · rcases hy with ⟨a₀, ha₀, hf₀⟩
      simp only [show ∃ a, A a ∧ F a y from ⟨a₀, ha₀, hf₀⟩, ite_true]
      have h1 := sumFin_single_le (fun a => if A a ∧ F a y then 1 else 0) a₀
      simp only [ha₀, hf₀, and_self, ite_true] at h1
      exact h1
    · simp [hy]
  calc cardPred n (fun y => ∃ a, A a ∧ F a y)
      ≤ sumFin (fun y => sumFin (fun a => if A a ∧ F a y then 1 else 0)) := hstep1
    _ = sumFin (fun a => sumFin (fun y => if A a ∧ F a y then 1 else 0)) := sumFin_swap _
    _ = sumFin (fun a => if A a then cardPred n (F a) else 0) := by
        apply sumFin_congr; intro a
        by_cases ha : A a
        · simp only [ha, ite_true]; unfold cardPred
          apply sumFin_congr; intro y
          by_cases hf : F a y <;> simp [hf]
        · simp only [ha, ite_false]
          rw [sumFin_eq_zero_iff]; intro y; simp

/-- Disjoint BiUnion cardinality equality: if `F a` are pairwise disjoint on `A`, then
    `|⋃_{a ∈ A} F(a)| = ∑_{a ∈ A} |F(a)|`. -/
theorem cardPred_exists_eq_sum_disjoint {m n : Nat} (A : Fin m → Prop) (F : Fin m → Fin n → Prop)
    (hdisj : ∀ a₁ a₂ y, A a₁ → A a₂ → F a₁ y → F a₂ y → a₁ = a₂) :
    cardPred n (fun y => ∃ a, A a ∧ F a y) =
    sumFin (fun a => if A a then cardPred n (F a) else 0) := by
  have hstep1 : cardPred n (fun y => ∃ a, A a ∧ F a y) =
      sumFin (fun y => sumFin (fun a => if A a ∧ F a y then 1 else 0)) := by
    unfold cardPred; apply sumFin_congr; intro y
    by_cases hy : ∃ a, A a ∧ F a y
    · rcases hy with ⟨a₀, ha₀, hf₀⟩
      simp only [show ∃ a, A a ∧ F a y from ⟨a₀, ha₀, hf₀⟩, ite_true]
      rw [sumFin_eq_single _ a₀ (fun a hne => by
        have hnot : ¬ (A a ∧ F a y) := fun ⟨ha, hf⟩ => hne (hdisj a a₀ y ha ha₀ hf hf₀)
        simp [hnot])]
      simp [ha₀, hf₀]
    · simp only [hy, ite_false]
      exact ((sumFin_eq_zero_iff _).mpr (fun a => by
        have hnot : ¬ (A a ∧ F a y) := fun h => hy ⟨a, h⟩
        simp [hnot])).symm
  calc cardPred n (fun y => ∃ a, A a ∧ F a y)
      = sumFin (fun y => sumFin (fun a => if A a ∧ F a y then 1 else 0)) := hstep1
    _ = sumFin (fun a => sumFin (fun y => if A a ∧ F a y then 1 else 0)) := sumFin_swap _
    _ = sumFin (fun a => if A a then cardPred n (F a) else 0) := by
        apply sumFin_congr; intro a
        by_cases ha : A a
        · simp only [ha, ite_true]; unfold cardPred
          apply sumFin_congr; intro y
          by_cases hf : F a y <;> simp [hf]
        · simp only [ha, ite_false]
          rw [sumFin_eq_zero_iff]; intro y; simp

/-- Image cardinality of a subset under an injective function equals the subset's cardinality. -/
theorem cardPred_image_inj {m n : Nat} (f : Fin m → Fin n)
    (hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) (S : Fin m → Prop) :
    cardPred n (fun y => ∃ x, S x ∧ f x = y) = cardPred m S := by
  have h := cardPred_exists_eq_sum_disjoint S (fun x y => f x = y)
    (fun a₁ a₂ y _ _ h1 h2 => hinj a₁ a₂ (h1.trans h2.symm))
  rw [h]
  unfold cardPred
  apply sumFin_congr; intro x
  by_cases hx : S x
  · simp only [hx, ite_true]
    exact cardPred_singleton_symm (f x)
  · simp [hx]

/-- Image cardinality of a subset under ANY function is at most the subset's cardinality. -/
theorem cardPred_image_le {m n : Nat} (f : Fin m → Fin n) (S : Fin m → Prop) :
    cardPred n (fun y => ∃ x, S x ∧ f x = y) ≤ cardPred m S := by
  have h := cardPred_exists_le_sum S (fun x y => f x = y)
  calc cardPred n (fun y => ∃ x, S x ∧ f x = y)
      ≤ sumFin (fun x => if S x then cardPred n (fun y => f x = y) else 0) := h
    _ = cardPred m S := by
        unfold cardPred; apply sumFin_congr; intro x
        by_cases hx : S x
        · simp only [hx, ite_true]
          exact cardPred_singleton_symm (f x)
        · simp [hx]

/-- Preimage partition: `∑_{y ∈ Fin n} |{x ∈ S : f x = y}| = |S|`. -/
theorem sumFin_cardPred_fiber {m n : Nat} (f : Fin m → Fin n) (S : Fin m → Prop) :
    sumFin (fun y => cardPred m (fun x => S x ∧ f x = y)) = cardPred m S := by
  unfold cardPred
  rw [sumFin_swap]
  apply sumFin_congr; intro x
  by_cases hx : S x
  · simp only [hx, ite_true]
    rw [sumFin_eq_single _ (f x) (fun y hy => by simp [Ne.symm hy])]
    simp
  · simp only [hx, ite_false]
    rw [sumFin_eq_zero_iff]; intro y; simp

/-- Pigeonhole principle: if `n < m`, any `f : Fin m → Fin n` has two distinct inputs with equal output. -/
theorem pigeonhole {m n : Nat} (f : Fin m → Fin n) (h : n < m) :
    ∃ x₁ x₂ : Fin m, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  apply Classical.byContradiction
  intro hne
  have hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    apply Classical.byContradiction
    intro hdiff
    exact hne ⟨x₁, x₂, hdiff, heq⟩
  have h1 := cardPred_image_inj f hinj (fun _ => True)
  rw [cardPred_true m] at h1
  have h2 := cardPred_le_n n (fun y => ∃ x, True ∧ f x = y)
  omega

/-- Pigeonhole on a predicate `S : Fin m → Prop` mapping into `T : Fin n → Prop`. -/
theorem pigeonhole_pred {m n : Nat} (S : Fin m → Prop) (T : Fin n → Prop)
    (f : Fin m → Fin n) (hmap : ∀ x, S x → T (f x))
    (hlt : cardPred n T < cardPred m S) :
    ∃ x₁ x₂ : Fin m, S x₁ ∧ S x₂ ∧ x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  apply Classical.byContradiction
  intro hne
  have hinj : ∀ y : Fin n, cardPred m (fun x => S x ∧ f x = y) ≤ if T y then 1 else 0 := by
    intro y
    by_cases hy : ∃ x, S x ∧ f x = y
    · rcases hy with ⟨x₀, hx₀, heq₀⟩
      have hty : T y := heq₀ ▸ hmap x₀ hx₀
      simp only [hty, ite_true]
      have hsub : ∀ x, (S x ∧ f x = y) → x = x₀ := by
        intro x ⟨hx, heq⟩
        apply Classical.byContradiction
        intro hdiff
        exact hne ⟨x, x₀, hx, hx₀, hdiff, heq.trans heq₀.symm⟩
      calc cardPred m (fun x => S x ∧ f x = y)
          ≤ cardPred m (fun x => x = x₀) := cardPred_mono _ _ hsub
        _ = 1 := cardPred_singleton x₀
    · rw [(cardPred_eq_zero_iff _).mpr (fun x hx => hy ⟨x, hx⟩)]
      exact Nat.zero_le _
  have hsum := sumFin_cardPred_fiber f S
  have hle : sumFin (fun y => cardPred m (fun x => S x ∧ f x = y)) ≤ cardPred n T :=
    sumFin_le _ _ hinj
  omega

/-- An injective function `Fin n → Fin n` is surjective. -/
theorem inj_imp_surj_fin {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  have h1 := cardPred_image_inj f hinj (fun _ => True)
  rw [cardPred_true n] at h1
  have h2 := (cardPred_eq_n_iff (fun y => ∃ x, True ∧ f x = y)).mp h1
  intro y
  rcases h2 y with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Bounded sum: if `f x ≤ d + 1` for all `x` and `|{x : f x = d + 1}| ≤ s`,
    then for any subset `A` of size `a`, `∑_{x ∈ A} f x ≤ d * a + min a s`. -/
theorem sumFin_le_d_mul_add_min {n : Nat} (f : Fin n → Nat) (d s : Nat)
    (hhi : ∀ x, f x ≤ d + 1)
    (hbig : cardPred n (fun x => f x = d + 1) ≤ s)
    (A : Fin n → Prop) :
    sumFin (fun x => if A x then f x else 0) ≤
    d * cardPred n A + min (cardPred n A) s := by
  have hsplit : sumFin (fun x => if A x then f x else 0) ≤
      d * cardPred n A + cardPred n (fun x => A x ∧ f x = d + 1) := by
    unfold cardPred
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_le; intro x
    have hx := hhi x
    by_cases ha : A x
    · by_cases heq : f x = d + 1
      · simp [ha, heq]
      · simp [ha, heq]; omega
    · simp [ha]
  have h1 : cardPred n (fun x => A x ∧ f x = d + 1) ≤ cardPred n A :=
    cardPred_mono _ _ (fun _ h => h.1)
  have h2 : cardPred n (fun x => A x ∧ f x = d + 1) ≤ s :=
    Nat.le_trans (cardPred_mono _ _ (fun _ h => h.2)) hbig
  omega

/-- Bounded sum lower bound: if `f x ≥ q` for all `x` and `|{x : f x ≥ q + 1}| ≥ ρ`,
    then for any subset `A` of size `a`, `∑_{x ∈ A} f x ≥ q * a + (a + ρ - n)`. -/
theorem sumFin_ge_q_mul_add_excess {n : Nat} (f : Fin n → Nat) (q ρ : Nat)
    (hlo : ∀ x, q ≤ f x)
    (hbig : ρ ≤ cardPred n (fun x => q + 1 ≤ f x))
    (A : Fin n → Prop) :
    q * cardPred n A + (cardPred n A + ρ - n) ≤
    sumFin (fun x => if A x then f x else 0) := by
  have hinter : cardPred n A + ρ ≤ cardPred n (fun x => A x ∧ q + 1 ≤ f x) + n := by
    have h1 := cardPred_inter_ge A (fun x => q + 1 ≤ f x)
    omega
  have hsum : q * cardPred n A + cardPred n (fun x => A x ∧ q + 1 ≤ f x) ≤
      sumFin (fun x => if A x then f x else 0) := by
    unfold cardPred
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_le; intro x
    have hx := hlo x
    by_cases ha : A x
    · by_cases hge : q + 1 ≤ f x
      · simp [ha, hge]
      · simp [ha, hge]; exact hx
    · simp [ha]
  omega

theorem nat_ceil_mul_ge (a b : Nat) (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hcomm : ((a + b - 1) / b) * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
  omega

theorem nat_ceil_le_of_mul_ge (a b k : Nat) (hb : 0 < b) (h : a ≤ k * b) :
    (a + b - 1) / b ≤ k := by
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  have : b * k = k * b := Nat.mul_comm b k
  omega

end Griggs
