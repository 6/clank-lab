import HuovaSaarelaCounting.Rarity

namespace HuovaSaarela

variable {α : Type}

theorem factorCount_eq_zero_of_lt {u w : List α} (h : w.length < u.length) :
    factorCount u w = 0 := by
  have hb := factorCount_le u w
  omega

theorem factorCount_append_take {h : ℕ} {u : List α} (hu : u.length = h + 1)
    (l r : List α) :
    factorCount u (l ++ r) = factorCount u (l ++ r.take h) + factorCount u r := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    rw [factorCount_eq_zero_of_lt (w := r.take h) (by simp [hu]), zero_add]
  | cons a l ih =>
    have ht : ((a :: l) ++ r).take u.length = ((a :: l) ++ r.take h).take u.length := by
      simp only [List.take_append, List.take_take, List.length_cons, hu]
      rw [min_eq_left (by omega)]
    simp only [List.cons_append] at ht ⊢
    rw [factorCount, factorCount, ht, ih, Nat.add_assoc]

/-- The only occurrences added at a join meet both sides of the join. -/
theorem factorCount_append_seam {h : ℕ} {u : List α} (hu : u.length = h + 1)
    (l r : List α) :
    factorCount u (l ++ r) =
      factorCount u l + factorCount u r + factorCount u (suffix h l ++ r.take h) := by
  induction l with
  | nil =>
    simp only [List.nil_append, factorCount, zero_add, suffix, List.reverse_nil, List.take_nil]
    rw [factorCount_eq_zero_of_lt (w := r.take h) (by simp [hu]), add_zero]
  | cons a l ih =>
    by_cases hl : h ≤ l.length
    · have ht : ((a :: l) ++ r).take u.length = (a :: l).take u.length := by
        rw [List.take_append, Nat.sub_eq_zero_of_le (by simp [hu]; omega),
          List.take_zero, List.append_nil]
      simp only [List.cons_append] at ht ⊢
      rw [factorCount, factorCount, ht, ih, suffix_cons_of_le a l hl]
      omega
    · have hle : (a :: l).length ≤ h := by simp; omega
      rw [suffix_eq_self hle, factorCount_eq_zero_of_lt (w := a :: l) (by omega), zero_add,
        Nat.add_comm, factorCount_append_take hu]

theorem edgeCount_append_seam (h : ℕ) (l r : List α) (e : Edge α h) :
    edgeCount (l ++ r) e =
      edgeCount l e + edgeCount r e + seamCount (r.take h) (suffix h l) e :=
  factorCount_append_seam List.length_ofFn l r

theorem take_append_of_le {h : ℕ} {l : List α} (hl : h ≤ l.length) (r : List α) :
    (l ++ r).take h = l.take h := by
  rw [List.take_append, Nat.sub_eq_zero_of_le hl, List.take_zero, List.append_nil]

theorem suffix_append_of_le {h : ℕ} (l : List α) {r : List α} (hr : h ≤ r.length) :
    suffix h (l ++ r) = suffix h r := by
  have hr' : h ≤ r.reverse.length := by simpa using hr
  simp only [suffix, List.reverse_append, take_append_of_le hr']

theorem wordPower_succ (p : ℕ) (r : List α) :
    wordPower (p + 1) r = r ++ wordPower p r := rfl

theorem take_wordPower {h p : ℕ} {r : List α} (hr : h ≤ r.length) (hp : 0 < p) :
    (wordPower p r).take h = r.take h := by
  cases p with
  | zero => omega
  | succ p => rw [wordPower_succ, take_append_of_le hr]

theorem suffix_wordPower {h p : ℕ} {r : List α} (hr : h ≤ r.length) (hp : 0 < p) :
    suffix h (wordPower p r) = suffix h r := by
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => simp [wordPower]
    | succ p =>
      rw [wordPower_succ, suffix_append_of_le _ (by
        rw [length_wordPower]
        exact hr.trans (Nat.le_mul_of_pos_left _ (by omega))), ih (by omega)]

/-- Each noninitial copy contributes its internal edge counts and one identical seam. -/
theorem edgeCount_wordPower {h p : ℕ} {r : List α} (hr : h ≤ r.length) (hp : 0 < p)
    (e : Edge α h) :
    edgeCount (wordPower p r) e =
      p * edgeCount r e + (p - 1) * seamCount (r.take h) (suffix h r) e := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hzero : p = 0
    · subst p
      simp [wordPower]
    · have hp' : 0 < p := Nat.pos_of_ne_zero hzero
      rw [wordPower_succ, edgeCount_append_seam, take_wordPower hr hp', ih hp',
        Nat.succ_mul, Nat.succ_sub_one]
      have hc : (p - 1) * seamCount (r.take h) (suffix h r) e +
          seamCount (r.take h) (suffix h r) e =
          p * seamCount (r.take h) (suffix h r) e := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega

end HuovaSaarela
