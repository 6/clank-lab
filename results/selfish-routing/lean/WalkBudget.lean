import Reduction

/-! Payment estimates on a line of profiles. Full service, including on
all ties, lets us work with a single telescoping potential. -/
namespace Traffic.WalkBudget
noncomputable section
open Finset

variable {m : ℕ} {g : Grid}

def z (s : ℝ) (l : ℕ) : ℝ := 1 / 4 + (l : ℝ) * s

/-- The values of u on the initial D sites are ignored. -/
def line (D : ℕ) (s : ℝ) (u : Profile m) (l : ℕ) : Profile m :=
  fun a => if a.val < D then z s l else u a

def bump (i : Fin m) (τ : ℝ) (p : Profile m) : Profile m :=
  fun a => p a + if a = i then τ else 0

def T (Y : Prices m) (p q : Profile m) : ℝ := pay Y p q p

def value (Y : Prices m) (p r : Profile m) : ℝ := ∑ a, p a * Y.price r a

def total (Y : Prices m) (p : Profile m) : ℝ := value Y p p

def front (Y : Prices m) (D : ℕ) (r : Profile m) : ℝ :=
  ∑ a, if a.val < D then Y.price r a else 0

def Weighted (Y : Prices m) (P : ℝ) (r : Profile m) : Prop :=
  (∑ a, |r a * Y.price r a|) ≤ P

lemma T_eq (Y : Prices m) (p q : Profile m) :
    T Y p q = value Y p q - total Y p := by
  simp only [T, pay, value, total, mul_sub, sum_sub_distrib]

lemma total_bound {Y : Prices m} {P : ℝ} {p : Profile m}
    (h : Weighted Y P p) : |total Y p| ≤ P :=
  (abs_sum_le_sum_abs _ _).trans h

lemma front_bound {Y : Prices m} {P : ℝ} {p : Profile m} {D : ℕ}
    (h : Weighted Y P p) (hp : ∀ a : Fin m, a.val < D → 1 / 4 ≤ p a) :
    |front Y D p| ≤ 4 * P := by
  unfold front
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  by_cases ha : a.val < D
  · rw [ite_eq_left ha, abs_mul]
    have hl := (hp a ha).trans (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (Y.price p a))]
  · rw [ite_eq_right ha, abs_zero]
    positivity

lemma full_service {Y : Prices g.m} (h : Tests g Y)
    {p q : Profile g.m} (hp : g.has p) (hq : g.has q)
    (hs : ∀ k, stamp p k ≤ stamp q k) : value Y q p ≤ total Y q := by
  have hc : compatible p q 0 q := by
    intro a
    exact Or.inr ⟨by simpa using sub_nonneg.mpr (hs a.val),
      by simpa using sub_nonneg.mpr (hs (a.val + 1)), rfl⟩
  have hz : ∃ k ≤ g.m, (0:ℝ) = stamp q k - stamp p k :=
    ⟨0, Nat.zero_le _, by simp [stamp]⟩
  have ht := (le_max_left _ _).trans (h.2.2.2 _ _ hp hq 0 le_rfl hz q hc)
  simp only [pay, mul_sub, sum_sub_distrib] at ht
  exact sub_nonneg.mp ht

lemma line_succ (D : ℕ) (s : ℝ) (u : Profile m) (l : ℕ) (a : Fin m) :
    line D s u (l+1) a = line D s u l a + if a.val < D then s else 0 := by
  by_cases ha : a.val < D
  · simp only [line, ha, ite_true, z, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  · simp [line, ha]

lemma value_succ (Y : Prices m) (D : ℕ) (s : ℝ) (u : Profile m) (l : ℕ)
    (r : Profile m) :
    value Y (line D s u (l+1)) r = value Y (line D s u l) r + s * front Y D r := by
  unfold value front
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [line_succ, add_mul]
  by_cases ha : a.val < D <;> simp [ha]

lemma stamp_line (D : ℕ) {s : ℝ} (hs : 0 ≤ s) (u : Profile m) (l k : ℕ) :
    stamp (line D s u l) k ≤ stamp (line D s u (l+1)) k := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro a _
  rw [line_succ]
  split
  · exact le_add_of_nonneg_right (by split <;> simp [hs])
  · exact le_rfl

/-- Before i there is no competing increment. After i both increments
are entirely in the prefix, so that the comparison is a tie. -/
lemma stamp_bump {D : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : Profile m) (l : ℕ)
    (i : Fin m) (hi : D ≤ i.val) (k : ℕ) :
    stamp (bump i (D * s) (line D s u l)) k ≤ stamp (line D s u (l+1)) k := by
  by_cases hik : i.val < k
  · have hd : D ≤ m := hi.trans i.isLt.le
    have he : (∑ a : Fin m, if a.val < D then s else 0) = D * s := by
      rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right hd, nsmul_eq_mul]
    have hb : (∑ a : Fin m, if a = i then (D : ℝ) * s else 0) = D * s := by simp
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hb' : ∀ a : Fin m, (if a.val < k then bump i (D * s) (line D s u l) a else 0) =
        (if a.val < k then line D s u l a else 0) + if a = i then D * s else 0 := by
      intro a
      by_cases h : a = i
      · subst a
        simp [bump, hik]
      · simp [bump, h]
    have he' : ∀ a : Fin m, (if a.val < k then line D s u (l+1) a else 0) =
        (if a.val < k then line D s u l a else 0) + if a.val < D then s else 0 := by
      intro a
      rw [line_succ]
      by_cases h : a.val < D
      · simp [lt_trans (lt_of_lt_of_le h hi) hik]
      · simp [h]
    simp only [hb', he', sum_add_distrib, he, hb, le_refl]
  · refine le_trans ?_ (stamp_line D hs u l k)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro a _
    by_cases h : a = i
    · subst a
      simp [hik]
    · simp [bump, h]

lemma line_front {s : ℝ} (hs : 0 ≤ s) (D : ℕ) (u : Profile m) (l : ℕ) :
    ∀ a : Fin m, a.val < D → 1 / 4 ≤ line D s u l a := by
  intro a ha
  rw [line, ite_eq_left ha, z]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs)

lemma bump_front {s : ℝ} (hs : 0 ≤ s) (D : ℕ) (u : Profile m) (l : ℕ)
    (i : Fin m) (hi : D ≤ i.val) :
    ∀ a : Fin m, a.val < D → 1 / 4 ≤ bump i (D * s) (line D s u l) a := by
  intro a ha
  have hne : a ≠ i := fun e => (lt_of_lt_of_le ha hi).ne (congrArg Fin.val e)
  rw [bump, ite_eq_right hne, add_zero]
  exact line_front hs D u l a ha

variable {Y : Prices g.m} {D L : ℕ} {u : Profile g.m} {P : ℝ}

lemma charge (D : ℕ) (u : Profile g.m) (l : ℕ) (r : Profile g.m)
    (hr : |front Y D r| ≤ 4 * P)
    (hs : value Y (line D g.s u (l+1)) r ≤ total Y (line D g.s u (l+1))) :
    T Y (line D g.s u l) r ≤
      total Y (line D g.s u (l+1)) - total Y (line D g.s u l) + 4 * P * g.s := by
  rw [T_eq]
  rw [value_succ] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left (abs_le.mp hr).1 g.pos.le]

/-- The full-service test from p to q bounds the potential drop.
The charge using the old slopes differs from the potential change
by just the new front price times the mesh. -/
lemma zero_step (h : Tests g Y) (l : ℕ)
    (hp : g.has (line D g.s u l)) (hq : g.has (line D g.s u (l+1)))
    (bp : |front Y D (line D g.s u l)| ≤ 4 * P)
    (bq : |front Y D (line D g.s u (l+1))| ≤ 4 * P) :
    |T Y (line D g.s u l) (line D g.s u (l+1))| ≤
      total Y (line D g.s u (l+1)) - total Y (line D g.s u l) + 12 * P * g.s := by
  have hv := full_service h hp hq (stamp_line D g.pos.le u l)
  rw [value_succ] at hv
  have he := value_succ Y D g.s u l (line D g.s u (l+1))
  rw [T_eq]
  unfold total
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp bp).1 g.pos.le
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp bq).2 g.pos.le
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp bq).1 g.pos.le
  unfold total at hv
  apply abs_le.mpr
  constructor <;> linarith only [ha, hb, hc, he, hv]

lemma site_step (h : Tests g Y) (l : ℕ) (i : Fin g.m) (hi : D ≤ i.val)
    (hr : g.has (bump i (D * g.s) (line D g.s u l)))
    (hq : g.has (line D g.s u (l+1)))
    (br : |front Y D (bump i (D * g.s) (line D g.s u l))| ≤ 4 * P) :
    T Y (line D g.s u l) (bump i (D * g.s) (line D g.s u l)) ≤
      total Y (line D g.s u (l+1)) - total Y (line D g.s u l) + 4 * P * g.s :=
  charge D u l _ br (full_service h hr hq (stamp_bump g.pos.le u l i hi))

lemma average {s : ℝ} (hs : 0 < s) (hL : (L : ℝ) * s = 1 / 4)
    (S F : ℕ → ℝ) (c : ℝ) (h₀ : |S 0| ≤ P) (h₁ : |S L| ≤ P)
    (h : ∀ l < L, F l ≤ S (l+1) - S l + c * P * s) :
    (∑ l ∈ range L, F l) / (L : ℝ) ≤ (8 + c) * P * s := by
  have hpos : (0 : ℝ) < L := by
    by_contra! hn
    linarith only [hL, mul_nonpos_of_nonpos_of_nonneg hn hs.le]
  apply (div_le_iff₀ hpos).mpr
  refine le_trans (sum_le_sum (fun l hl => h l (mem_range.mp hl))) ?_
  rw [sum_add_distrib, sum_range_sub S, sum_const, card_range, nsmul_eq_mul]
  linarith only [(abs_le.mp h₀).1, (abs_le.mp h₁).2, congrArg (fun x => P * x) hL]

/-- Walk bound with endpoint and initial-block bounds separated. -/
theorem zero_budget_of_bounds (h : Tests g Y) (hL : (L : ℝ) * g.s = 1 / 4)
    (hg : ∀ l ≤ L, g.has (line D g.s u l))
    (h₀ : |total Y (line D g.s u 0)| ≤ P)
    (h₁ : |total Y (line D g.s u L)| ≤ P)
    (hb : ∀ l ≤ L, |front Y D (line D g.s u l)| ≤ 4 * P) :
    (∑ l ∈ range L, |T Y (line D g.s u l) (line D g.s u (l+1))|) / (L : ℝ)
      ≤ 20 * P * g.s := by
  have he : (20 : ℝ) = 8 + 12 := by norm_num
  rw [he]
  refine average g.pos hL (fun l => total Y (line D g.s u l)) _ 12 h₀ h₁ ?_
  intro l hl
  exact zero_step h l (hg l hl.le) (hg (l+1) hl) (hb l hl.le) (hb (l+1) hl)

/-- One step at site i. The bumped profile at the right endpoint
is never used. -/
theorem site_budget_of_bounds (h : Tests g Y) (hL : (L : ℝ) * g.s = 1 / 4)
    (i : Fin g.m) (hi : D ≤ i.val)
    (hg : ∀ l ≤ L, g.has (line D g.s u l))
    (hr : ∀ l < L, g.has (bump i (D * g.s) (line D g.s u l)))
    (h₀ : |total Y (line D g.s u 0)| ≤ P)
    (h₁ : |total Y (line D g.s u L)| ≤ P)
    (hb : ∀ l < L, |front Y D (bump i (D * g.s) (line D g.s u l))| ≤ 4 * P) :
    (∑ l ∈ range L, T Y (line D g.s u l) (bump i (D * g.s) (line D g.s u l))) /
      (L : ℝ) ≤ 12 * P * g.s := by
  have he : (12 : ℝ) = 8 + 4 := by norm_num
  rw [he]
  refine average g.pos hL (fun l => total Y (line D g.s u l)) _ 4 h₀ h₁ ?_
  intro l hl
  exact site_step h l i hi (hr l hl) (hg (l+1) hl) (hb l hl)

/-- The absolute z-payment averaged over the L steps, under the
per-site weighted absolute-price bound. -/
theorem zero_budget (h : Tests g Y) (hL : (L : ℝ) * g.s = 1 / 4)
    (hg : ∀ l ≤ L, g.has (line D g.s u l))
    (hb : ∀ l ≤ L, Weighted Y P (line D g.s u l)) :
    (∑ l ∈ range L, |T Y (line D g.s u l) (line D g.s u (l+1))|) / (L : ℝ)
      ≤ 20 * P * g.s :=
  zero_budget_of_bounds h hL hg (total_bound (hb 0 (Nat.zero_le _)))
    (total_bound (hb L le_rfl))
    (fun l hl => front_bound (hb l hl) (line_front g.pos.le D u l))

/-- The signed payment averaged over the L base tables for any fixed
single site at or after D, under the per-site absolute-price bound. -/
theorem site_budget (h : Tests g Y) (hL : (L : ℝ) * g.s = 1 / 4)
    (i : Fin g.m) (hi : D ≤ i.val)
    (hg : ∀ l ≤ L, g.has (line D g.s u l))
    (hr : ∀ l < L, g.has (bump i (D * g.s) (line D g.s u l)))
    (hb : ∀ l ≤ L, Weighted Y P (line D g.s u l))
    (hb' : ∀ l < L, Weighted Y P (bump i (D * g.s) (line D g.s u l))) :
    (∑ l ∈ range L, T Y (line D g.s u l) (bump i (D * g.s) (line D g.s u l))) /
      (L : ℝ) ≤ 12 * P * g.s :=
  site_budget_of_bounds h hL i hi hg hr (total_bound (hb 0 (Nat.zero_le _)))
    (total_bound (hb L le_rfl))
    (fun l hl => front_bound (hb' l hl) (bump_front g.pos.le D u l i hi))

#print axioms Traffic.WalkBudget.zero_budget
#print axioms Traffic.WalkBudget.site_budget

/-- Alternative hypothesis when the initial block is treated as one
coordinate, with common slope w and price equal to the sum of prices. -/
def Grouped (Y : Prices m) (D : ℕ) (P w : ℝ) (p : Profile m) : Prop :=
  |w * front Y D p| + (∑ a, if a.val < D then 0 else |p a * Y.price p a|) ≤ P

lemma grouped_bounds {p : Profile m} {Y : Prices m} {w : ℝ}
    (hw : 1 / 4 ≤ w) (h : Grouped Y D P w p)
    (hp : ∀ a : Fin m, a.val < D → p a = w) :
    |total Y p| ≤ P ∧ |front Y D p| ≤ 4 * P := by
  have he : total Y p =
      w * front Y D p + ∑ a, if a.val < D then 0 else p a * Y.price p a := by
    unfold total value front
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases ha : a.val < D
    · simp [ha, hp a ha]
    · simp [ha]
  unfold Grouped at h
  constructor
  · rw [he]
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) h)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro a _
    by_cases ha : a.val < D <;> simp [ha]
  · have ht : |w * front Y D p| ≤ P :=
      le_trans (le_add_of_nonneg_right (sum_nonneg (by
        intro a _
        split <;> positivity))) h
    rw [abs_mul] at ht
    linarith only [ht, mul_le_mul_of_nonneg_right (hw.trans (le_abs_self _))
        (abs_nonneg (front Y D p))]

lemma grouped_line {l : ℕ} (h : Grouped Y D P (z g.s l) (line D g.s u l)) :
    |total Y (line D g.s u l)| ≤ P ∧ |front Y D (line D g.s u l)| ≤ 4 * P := by
  apply grouped_bounds _ h
  · intro a ha
    simp [line, ha]
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.pos.le)

theorem zero_budget_grouped (h : Tests g Y) (hL : (L : ℝ) * g.s = 1 / 4)
    (hg : ∀ l ≤ L, g.has (line D g.s u l))
    (hb : ∀ l ≤ L, Grouped Y D P (z g.s l) (line D g.s u l)) :
    (∑ l ∈ range L, |T Y (line D g.s u l) (line D g.s u (l+1))|) / (L : ℝ)
      ≤ 20 * P * g.s :=
  zero_budget_of_bounds h hL hg (grouped_line (hb 0 (Nat.zero_le _))).1
    (grouped_line (hb L le_rfl)).1 (fun l hl => (grouped_line (hb l hl)).2)

theorem site_budget_grouped (h : Tests g Y) (hL : (L : ℝ) * g.s = 1 / 4)
    (i : Fin g.m) (hi : D ≤ i.val)
    (hg : ∀ l ≤ L, g.has (line D g.s u l))
    (hr : ∀ l < L, g.has (bump i (D * g.s) (line D g.s u l)))
    (hb : ∀ l ≤ L, Grouped Y D P (z g.s l) (line D g.s u l))
    (hb' : ∀ l < L, Grouped Y D P (z g.s l) (bump i (D * g.s) (line D g.s u l))) :
    (∑ l ∈ range L, T Y (line D g.s u l) (bump i (D * g.s) (line D g.s u l))) /
      (L : ℝ) ≤ 12 * P * g.s := by
  refine site_budget_of_bounds h hL i hi hg hr (grouped_line (hb 0 (Nat.zero_le _))).1
    (grouped_line (hb L le_rfl)).1 ?_
  intro l hl
  have hw : 1 / 4 ≤ z g.s l :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.pos.le)
  refine (grouped_bounds hw (hb' l hl) ?_).2
  intro a ha
  have hne : a ≠ i := fun e => (lt_of_lt_of_le ha hi).ne (congrArg Fin.val e)
  simp [bump, line, ha, hne]

#print axioms Traffic.WalkBudget.zero_budget_grouped
#print axioms Traffic.WalkBudget.site_budget_grouped

end
end Traffic.WalkBudget
