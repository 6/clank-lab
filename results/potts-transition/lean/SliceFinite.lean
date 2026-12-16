/- Finite Potts estimates. -/
import Vectors

namespace Potts.SliceFinite
open scoped Classical

noncomputable def setAt {α β : Type} (a : α) (b : β) (f : α → β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem setAt_self {α β : Type} (a : α) (b : β) (f : α → β) :
    setAt a b f a = b := by simp [setAt]

theorem setAt_other {α β : Type} {a x : α} (h : x ≠ a) (b : β) (f : α → β) :
    setAt a b f x = f x := by simp [setAt, h]

/-- Enumerate functions by varying the listed keys of a fixed base function. -/
noncomputable def assignments {α β : Type} (values : List β) (base : α → β) :
    List α → List (α → β)
  | [] => [base]
  | a :: as => values.flatMap fun b => (assignments values base as).map (setAt a b)

theorem agreesOff {α β : Type} {values : List β} {base f : α → β} {keys : List α}
    (hf : f ∈ assignments values base keys) {a : α} (ha : a ∉ keys) : f a = base a := by
  induction keys generalizing f with
  | nil =>
    have : f = base := by simpa [assignments] using hf
    simp [this]
  | cons x xs ih =>
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp (by simpa only [assignments] using hf)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    rw [setAt_other (show a ≠ x from fun e => ha (List.mem_cons.mpr (Or.inl e)))]
    exact ih hg (fun hm => ha (List.mem_cons_of_mem _ hm))

theorem mem_assignments {α β : Type} {values : List β} {base f : α → β} {keys : List α}
    (hall : ∀ b, b ∈ values) :
    f ∈ assignments values base keys ↔ ∀ a, a ∉ keys → f a = base a := by
  refine ⟨fun h _ => agreesOff h, ?_⟩
  intro hf
  induction keys generalizing f with
  | nil =>
    have h : f = base := funext fun a => hf a (by simp)
    simp [assignments, h]
  | cons a as ih =>
    let g := setAt a (base a) f
    have hg : g ∈ assignments values base as := by
      apply ih
      intro x hx
      by_cases h : x = a
      · subst x
        simp [g]
      · rw [show g x = f x from setAt_other h _ _]
        exact hf x (by simp [h, hx])
    rw [assignments, List.mem_flatMap]
    refine ⟨f a, hall _, List.mem_map.mpr ⟨g, hg, ?_⟩⟩
    funext x
    by_cases h : x = a <;> simp [setAt, g, h]

theorem assignments_nodup {α β : Type} {values : List β} {base : α → β}
    {keys : List α} (hv : values.Nodup) (hk : keys.Nodup) :
    (assignments values base keys).Nodup := by
  induction keys with
  | nil => simp [assignments]
  | cons a as ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hk
    change (assignments values base (a :: as)).Pairwise (· ≠ ·)
    rw [assignments, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro b _
      rw [List.pairwise_map]
      apply (ih htail).imp_of_mem
      intro f g hf hg hne h
      apply hne
      funext x
      by_cases hx : x = a
      · subst x
        exact (agreesOff hf ha).trans (agreesOff hg ha).symm
      · simpa only [setAt_other hx] using congrFun h x
    · apply hv.imp
      intro b c hbc f hf g hg heq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
      exact hbc (by simpa only [setAt_self] using congrFun heq a)

theorem sum_flatMap {α β : Type} (xs : List α) (ys : α → List β) (w : β → Nat) :
    ((xs.flatMap ys).map w).sum = (xs.map fun a => ((ys a).map w).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]

theorem sum_mul {α : Type} (xs : List α) (w : α → Nat) (k : Nat) :
    (xs.map fun x => k * w x).sum = k * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

theorem sum_add {α : Type} (xs : List α) (w z : α → Nat) :
    (xs.map fun x => w x + z x).sum = (xs.map w).sum + (xs.map z).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl

theorem sum_prod_assignments {α β : Type} {keys : List α} (hk : keys.Nodup)
    (vs : List β) (base : α → β) (w : α → β → Nat) :
    ((assignments vs base keys).map fun f => (keys.map fun a => w a (f a)).prod).sum =
      (keys.map fun a => (vs.map (w a)).sum).prod := by
  induction keys with
  | nil => simp [assignments]
  | cons a as ih =>
    have ha := (List.nodup_cons.mp hk).1
    specialize ih (List.nodup_cons.mp hk).2
    rw [assignments, sum_flatMap, List.map_cons, List.prod_cons]
    have h (b : β) :
        (((assignments vs base as).map (setAt a b)).map
          fun f => ((a :: as).map fun x => w x (f x)).prod).sum =
          (w a b) * (as.map fun x => (vs.map (w x)).sum).prod := by
      rw [List.map_map, ← ih, ← sum_mul]
      congr 1
      apply List.map_congr_left
      intro f _
      simp only [Function.comp_apply, List.map_cons, List.prod_cons, setAt_self]
      congr 2
      apply List.map_congr_left
      intro x hx
      rw [setAt_other (show x ≠ a from fun he => ha (he ▸ hx))]
    simp only [h]
    simp only [Nat.mul_comm _ ((as.map fun x => (vs.map (w x)).sum).prod)]
    rw [sum_mul, Nat.mul_comm]

theorem prod_flatMap {α β : Type} (xs : List α) (ys : α → List β) (w : β → Nat) :
    ((xs.flatMap ys).map w).prod = (xs.map fun a => ((ys a).map w).prod).prod := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]

theorem prod_indicator {α : Type} (xs : List α) (p : α → Bool) (u v : Nat) :
    (xs.map fun x => if p x then u else v).prod =
      u ^ (xs.filter p).length * v ^ (xs.length - (xs.filter p).length) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have hle := List.length_filter_le p as
    cases hp : p a
    · simp only [List.map_cons, List.prod_cons, hp, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons_of_neg (show ¬ p a = true by simp [hp]), List.length_cons, ih]
      rw [show as.length + 1 - (List.filter p as).length =
        (as.length - (List.filter p as).length) + 1 by omega, Nat.pow_succ]
      ac_rfl
    · simp only [List.map_cons, List.prod_cons, hp, ↓reduceIte,
        List.filter_cons_of_pos hp, List.length_cons, ih, Nat.add_sub_add_right, Nat.pow_succ]
      ac_rfl

theorem sum_color_counts {q : Nat} (xs : List (Fin q)) :
    ((List.finRange q).map fun a => (xs.filter (· == a)).length).sum = xs.length := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons a as ih =>
    have h (b : Fin q) : ((a :: as).filter (· == b)).length =
        (if a = b then 1 else 0) + (as.filter (· == b)).length := by
      by_cases he : a = b <;> simp [he, Nat.add_comm]
    simp only [h, sum_add, ih, List.length_cons]
    rw [Nat.add_comm]
    congr 1
    have hh : ∀ l : List (Fin q), (l.map fun b => if a = b then 1 else 0).sum = l.count a := by
      intro l
      induction l with
      | nil => simp
      | cons b bs ih =>
        by_cases he : a = b
        · subst b
          simp [ih, Nat.add_comm]
        · simp [he, Ne.symm he, ih]
    rw [hh, List.nodup_iff_count_of_mem.mp (List.nodup_finRange _) _ (List.mem_finRange _)]

end Potts.SliceFinite
