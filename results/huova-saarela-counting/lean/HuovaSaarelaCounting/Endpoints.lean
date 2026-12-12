import HuovaSaarelaCounting.Seam

namespace HuovaSaarela

open scoped BigOperators

variable {α : Type}

open Classical in
theorem factorCount_append_singleton (u w : List α) (a : α) (hu : u ≠ []) :
    factorCount u (w ++ [a]) =
      factorCount u w + (if suffix u.length (w ++ [a]) = u then 1 else 0) := by
  induction w with
  | nil =>
    simp only [List.nil_append, factorCount]
    by_cases h : u.length ≤ 1
    · have hlen : u.length = 1 := by have := List.length_pos_iff.mpr hu; omega
      simp [suffix, hlen]
    · have hne : ([a] : List α) ≠ u := by
        intro he
        have he' := congrArg List.length he
        simp at he'
        omega
      simp [List.take_of_length_le, suffix, show 1 ≤ u.length by omega, hne]
  | cons b w ih =>
    by_cases hsmall : u.length ≤ (b :: w).length
    · have htake := take_append_of_le hsmall [a]
      have hsuf : suffix u.length ((b :: w) ++ [a]) = suffix u.length (w ++ [a]) :=
        suffix_cons_of_le b _ (by simpa using hsmall)
      simp only [List.cons_append] at htake hsuf ⊢
      rw [factorCount, factorCount, htake, ih, Nat.add_assoc]
      simp only [hsuf]
    · have hlong : (b :: w).length < u.length := Nat.lt_of_not_ge hsmall
      rw [factorCount_eq_zero_of_lt hlong, zero_add]
      by_cases hfit : u.length = ((b :: w) ++ [a]).length
      · have htail : (w ++ [a]).length < u.length := by simp at hfit ⊢; omega
        have hsuf := suffix_eq_self (w := (b :: w) ++ [a]) hfit.ge
        have htake := List.take_of_length_le (l := (b :: w) ++ [a]) hfit.ge
        rw [hsuf]
        simp only [List.cons_append] at htake ⊢
        rw [factorCount, htake, factorCount_eq_zero_of_lt htail, add_zero]
      · have hshort : ((b :: w) ++ [a]).length < u.length := by
          simp at hfit hlong ⊢
          omega
        rw [factorCount_eq_zero_of_lt hshort, suffix_eq_self hshort.le]
        have hne : (b :: w) ++ [a] ≠ u := fun he => hfit (congrArg List.length he).symm
        simp only [List.cons_append, ite_eq_right (show b :: (w ++ [a]) ≠ u from hne)]

theorem factorCount_reverse (u w : List α) (hu : u ≠ []) :
    factorCount u.reverse w.reverse = factorCount u w := by
  classical
  have hru : u.reverse ≠ [] := by simpa
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, factorCount_append_singleton _ _ _ hru, ih, factorCount]
    simp only [List.length_reverse, suffix, ← List.reverse_cons, List.reverse_reverse,
      List.reverse_inj]
    omega

open Classical in
theorem factorCount_left_extension [Fintype α] (u w : List α) (hu : u ≠ []) :
    factorCount u w =
      (∑ a : α, factorCount (a :: u) w) + (if w.take u.length = u then 1 else 0) := by
  induction w with
  | nil => simp [factorCount, hu.symm]
  | cons b w ih =>
    have hstep (a : α) :
        factorCount (a :: u) (b :: w) =
          (if a = b then (if w.take u.length = u then 1 else 0) else 0) +
            factorCount (a :: u) w := by
      rw [factorCount]
      by_cases hb : a = b <;> by_cases he : w.take u.length = u <;>
        simp [List.take_succ_cons, hb, Ne.symm, he, eq_comm]
    have hsum : (∑ a : α, factorCount (a :: u) (b :: w)) =
        (if w.take u.length = u then 1 else 0) + ∑ a : α, factorCount (a :: u) w := by
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [factorCount, hsum, ih]
    omega

open Classical in
theorem factorCount_right_extension [Fintype α] (u w : List α) (hu : u ≠ []) :
    factorCount u w =
      (∑ a : α, factorCount (u ++ [a]) w) + (if suffix u.length w = u then 1 else 0) := by
  have hru : u.reverse ≠ [] := by simpa
  have hl := factorCount_left_extension u.reverse w.reverse hru
  have hsum (a : α) : factorCount (a :: u.reverse) w.reverse = factorCount (u ++ [a]) w := by
    rw [← factorCount_reverse (u ++ [a]) w (by simp), List.reverse_append]
    rfl
  rw [factorCount_reverse u w hu] at hl
  simpa only [hsum, List.length_reverse, suffix, List.reverse_eq_iff] using hl

/-- Equivalence fixes both length-`h` endpoints, including the empty endpoints at `h=0`. -/
theorem endpoints_of_equivalent [Fintype α] {h : ℕ} {w v : List α}
    (hw : h ≤ w.length) (H : AbelianEquivalent (h + 1) w v) :
    w.take h = v.take h ∧ suffix h w = suffix h v := by
  classical
  rcases h with _ | h
  · simp [suffix]
  · have hend (u : List α) (hu : u.length = h + 1) :
        (w.take (h + 1) = u ↔ v.take (h + 1) = u) ∧
        (suffix (h + 1) w = u ↔ suffix (h + 1) v = u) := by
      have hne : u ≠ [] := by intro he; simp [he] at hu
      have hbase := H u (by omega) (by omega)
      have hl (a : α) := H (a :: u) (by simp) (by simp [hu])
      have hr (a : α) := H (u ++ [a]) (by simp) (by simp [hu])
      have hwl := factorCount_left_extension u w hne
      have hvl := factorCount_left_extension u v hne
      have hwr := factorCount_right_extension u w hne
      have hvr := factorCount_right_extension u v hne
      simp only [hu, hl, hr] at hwl hvl hwr hvr
      constructor
      · by_cases hws : w.take (h + 1) = u <;> by_cases hvs : v.take (h + 1) = u <;>
          simp_all
      · by_cases hws : suffix (h + 1) w = u <;> by_cases hvs : suffix (h + 1) v = u <;>
          simp_all
    exact ⟨((hend _ (by simp [min_eq_left hw])).1.mp rfl).symm,
      ((hend _ (by simp [min_eq_left hw])).2.mp rfl).symm⟩

theorem length_eq_of_equivalent [Fintype α] {k : ℕ} {w v : List α} (hk : 0 < k)
    (H : AbelianEquivalent k w v) : w.length = v.length := by
  classical
  have hlen (u : List α) : (∑ a : α, factorCount [a] u) = u.length := by
    induction u with
    | nil => simp [factorCount]
    | cons b u ih =>
      have hstep (a : α) : factorCount [a] (b :: u) =
          (if a = b then 1 else 0) + factorCount [a] u := by
        rw [factorCount]
        change (if [b] = [a] then 1 else 0) + factorCount [a] u = _
        simp [eq_comm]
      rw [List.length_cons, show (∑ a, factorCount [a] (b :: u)) =
        (∑ a : α, if a = b then (1 : ℕ) else 0) + ∑ a : α, factorCount [a] u by
          simp only [hstep, Finset.sum_add_distrib]]
      simp [ih, Nat.add_comm]
  rw [← hlen w, ← hlen v]
  exact Finset.sum_congr rfl (fun a _ => H [a] (by simp) (by simpa using Nat.succ_le_of_lt hk))

/-- Endpoints and counts of maximal factors suffice for literal equivalence. -/
theorem equivalent_of_suffix_and_edgeCount [Fintype α] {h : ℕ} {w v : List α}
    (ht : suffix h w = suffix h v) (HE : ∀ e : Edge α h, edgeCount w e = edgeCount v e) :
    AbelianEquivalent (h + 1) w v := by
  classical
  have halt (d : ℕ) (hd : d ≤ h) :
      ∀ u : List α, 0 < u.length → u.length + d = h + 1 →
        factorCount u w = factorCount u v := by
    induction d with
    | zero =>
      intro u _ hu
      simp only [Nat.add_zero] at hu
      let e : Edge α h := fun i => u.get (Fin.cast hu.symm i)
      have he : List.ofFn e = u := by
        apply List.ext_getElem
        · simpa using hu.symm
        · intro i hi hj
          rw [List.getElem_ofFn]
          rfl
      simpa only [edgeCount, he] using HE e
    | succ d ih =>
      intro u hu hd'
      have hne : u ≠ [] := by intro he; simp [he] at hu
      have hf (a : α) : factorCount (u ++ [a]) w = factorCount (u ++ [a]) v :=
        ih (by omega) _ (by simp) (by simp; omega)
      have hs : suffix u.length w = suffix u.length v := by
        have hle : u.length ≤ h := by omega
        have htrim (z : List α) : suffix u.length (suffix h z) = suffix u.length z := by
          simp [suffix, List.take_take, min_eq_left hle]
        rw [← htrim w, ht, htrim v]
      rw [factorCount_right_extension u w hne, factorCount_right_extension u v hne, hs]
      simp only [hf]
  intro u hu hk
  exact halt (h + 1 - u.length) (by omega) u hu (by omega)

end HuovaSaarela
