import FKCompare

namespace Potts.FK

open scoped Classical

variable {α X : Type} [DecidableEq α]

def factors (ks : List α) (s : Odds) (a : α → Bool) :=
  (ks.map fun i => if a i then s.u else s.v).prod

noncomputable def tilts (xs : List X) (E : X → (α → Bool) → Prop)
    (h : Nat) (a : α → Bool) :=
  (xs.map fun x => if E x a then h+1 else h).prod

omit [DecidableEq α]

private theorem prod_le_prod {ks : List α} {p q : α → Nat}
    (hle : ∀ i ∈ ks, p i ≤ q i) : (ks.map p).prod ≤ (ks.map q).prod := by
  induction ks with
  | nil => simp
  | cons i ks ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (hle i (by simp)) (ih fun j hj => hle j (by simp [hj]))

private theorem prod_le_with_factor {ks : List α} {p q : α → Nat} {l r : Nat}
    (hle : ∀ i ∈ ks, p i ≤ q i)
    (hfactor : l ≤ r ∨ ∃ i ∈ ks, l * p i ≤ r * q i) :
    (ks.map p).prod * l ≤ (ks.map q).prod * r := by
  rcases hfactor with h | ⟨i, hi, h⟩
  · exact Nat.mul_le_mul (prod_le_prod hle) h
  induction ks with
  | nil => simp at hi
  | cons j ks ih =>
    have htail : ∀ k ∈ ks, p k ≤ q k := fun k hk => hle k (by simp [hk])
    rcases List.mem_cons.mp hi with rfl | hi
    · simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        using Nat.mul_le_mul h (prod_le_prod htail)
    · simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        using Nat.mul_le_mul (hle j (by simp)) (ih htail hi)

private theorem prod_filter_split (ks : List α) (P : α → Bool) (f : α → Nat) :
    (ks.map f).prod =
      ((ks.filter P).map f).prod * ((ks.filter fun i => !(P i)).map f).prod := by
  induction ks with
  | nil => simp
  | cons i ks ih =>
    cases hi : P i <;>
      simp [hi, ih, Nat.mul_assoc, Nat.mul_left_comm]

-- Give each tilt the keys in its support and pass the remaining keys to the tail.
private theorem disjoint_prod_le (S : X → α → Prop) (p q : α → Nat) (l r : X → Nat)
    {ks : List α} {xs : List X}
    (hle : ∀ i ∈ ks, p i ≤ q i)
    (hsep : xs.Pairwise fun x y => ∀ i, S x i → ¬ S y i)
    (hlocal : ∀ x ∈ xs, l x ≤ r x ∨ ∃ i ∈ ks, S x i ∧ l x * p i ≤ r x * q i) :
    (ks.map p).prod * (xs.map l).prod ≤ (ks.map q).prod * (xs.map r).prod := by
  induction xs generalizing ks with
  | nil => simpa using prod_le_prod hle
  | cons x xs ih =>
    let P : α → Bool := fun i => decide (S x i)
    let yes := ks.filter P
    let no := ks.filter fun i => !(P i)
    obtain ⟨hdisj, htail⟩ := List.pairwise_cons.mp hsep
    have hx : (yes.map p).prod * l x ≤ (yes.map q).prod * r x := by
      apply prod_le_with_factor
      · intro i hi
        exact hle i (List.mem_filter.mp hi).1
      · rcases hlocal x (by simp) with h | ⟨i, hi, hS, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, List.mem_filter.mpr ⟨hi, by simp [P, hS]⟩, h⟩
    have hxs : (no.map p).prod * (xs.map l).prod ≤ (no.map q).prod * (xs.map r).prod := by
      apply ih (fun i hi => hle i (List.mem_filter.mp hi).1) htail
      intro y hy
      rcases hlocal y (by simp [hy]) with h | ⟨i, hi, hS, h⟩
      · exact Or.inl h
      · have hnot : ¬ S x i := fun hxi => hdisj y hy i hxi hS
        exact Or.inr ⟨i, List.mem_filter.mpr ⟨hi, by simp [P, hnot]⟩, hS, h⟩
    rw [prod_filter_split ks P p, prod_filter_split ks P q]
    change (yes.map p).prod * (no.map p).prod * ((x :: xs).map l).prod ≤
      (yes.map q).prod * (no.map q).prod * ((x :: xs).map r).prod
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      using Nat.mul_le_mul hx hxs

private theorem factors_mul (ks : List α) (s t : Odds) (a b : α → Bool) :
    factors ks s a * factors ks t b =
      (ks.map fun i => (if a i then s.u else s.v) * (if b i then t.u else t.v)).prod := by
  induction ks with
  | nil => simp [factors]
  | cons i ks ih =>
    simp only [factors, List.map_cons, List.prod_cons] at ih ⊢
    rw [← ih]
    ac_rfl

theorem tilt_le {ks : List α} {s t : Odds} {xs : List X}
    {E : X → (α → Bool) → Prop} {h : Nat} (S : X → α → Prop)
    (hh : 0 < h) (hst : (h+1)*(s.u*t.v) ≤ h*(s.v*t.u))
    (hsep : xs.Pairwise fun x y => ∀ i, S x i → ¬ S y i)
    (hdep : ∀ x ∈ xs, ∀ a b, (∀ i, i ∈ ks → S x i → a i = b i) → E x a → E x b)
    (a b : α → Bool) :
    factors ks s a * tilts xs E h a * factors ks t b ≤
      factors ks s (fun i => a i && b i) * tilts xs E h (fun i => a i && b i) *
        factors ks t (fun i => a i || b i) := by
  let c : α → Bool := fun i => a i && b i
  let d : α → Bool := fun i => a i || b i
  let p : α → Nat := fun i => (if a i then s.u else s.v) * (if b i then t.u else t.v)
  let q : α → Nat := fun i => (if c i then s.u else s.v) * (if d i then t.u else t.v)
  let l : X → Nat := fun x => if E x a then h+1 else h
  let r : X → Nat := fun x => if E x c then h+1 else h
  have hswap : s.u*t.v ≤ s.v*t.u := by
    apply Nat.le_of_mul_le_mul_left _ hh
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ h)) hst
  have hle : ∀ i ∈ ks, p i ≤ q i := by
    intro i _
    cases ha : a i <;> cases hb : b i <;> simp [p, q, c, d, ha, hb, hswap]
  have hlocal : ∀ x ∈ xs, l x ≤ r x ∨ ∃ i ∈ ks, S x i ∧ l x * p i ≤ r x * q i := by
    intro x hx
    by_cases hagree : ∀ i, i ∈ ks → S x i → a i = c i
    · left
      by_cases he : E x a
      · simp [l, r, he, hdep x hx a c hagree he]
      · simp [l, r, he]
        split <;> omega
    · right
      obtain ⟨i, hi, hS, hne⟩ : ∃ i ∈ ks, S x i ∧ a i ≠ c i := by
        apply Classical.byContradiction
        intro hn
        apply hagree
        intro i hi hS
        exact Classical.byContradiction fun hne => hn ⟨i, hi, hS, hne⟩
      refine ⟨i, hi, hS, ?_⟩
      have hpay : (h+1) * p i ≤ h * q i := by
        cases ha : a i <;> cases hb : b i <;> simp [c, ha, hb] at hne
        simpa [p, q, c, d, ha, hb] using hst
      have hl : l x ≤ h+1 := by
        dsimp only [l]
        split <;> omega
      have hr : h ≤ r x := by
        dsimp only [r]
        split <;> omega
      exact Nat.le_trans (Nat.mul_le_mul_right _ hl)
        (Nat.le_trans hpay (Nat.mul_le_mul_right _ hr))
  have hprod := disjoint_prod_le S p q l r hle hsep hlocal
  change factors ks s a * tilts xs E h a * factors ks t b ≤
    factors ks s c * tilts xs E h c * factors ks t d
  rw [Nat.mul_right_comm (factors ks s a), Nat.mul_right_comm (factors ks s c),
    factors_mul, factors_mul]
  exact hprod

end Potts.FK
