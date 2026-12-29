import GridGraph

/-!
Small applications of the exact graph statement. At order 105 the
admissible list meets the bounds for 3 and 15 simultaneously. A change
of one entry breaks the bound for 3.
-/

namespace BacherPrimePower.Restate

example : Realizes 1 0 0 := by
  apply (PP_iff (n := 0) rfl 0 rfl (by simp)).mpr
  intro d hd
  have : d = 1 := Nat.eq_one_of_dvd_one hd
  subst d
  decide

private def lengths (last : ℕ) : Multiset ℕ :=
  last ::ₘ (Multiset.replicate 45 15 + Multiset.replicate 6 21)

example : Realizes 105 52 (lengths 7) := by
  apply (PP_iff (n := 52) rfl (lengths 7) (by decide) (by decide)).mpr
  have h : ∀ d ∈ Nat.divisors 105, 2 * ((lengths 7).filter (d ∣ ·)).card + d ≤ 105 := by
    decide
  exact fun d hd => h d (Nat.mem_divisors.mpr ⟨hd, by decide⟩)

example : ¬ Realizes 105 52 (lengths 3) := by
  intro h
  have ha := (PP_iff (n := 52) rfl (lengths 3) (by decide) (by decide)).mp h
  exact absurd (ha 3 (by decide)) (by decide)

end BacherPrimePower.Restate

namespace BacherPrimePower

/-- The nine-seat example leaves only zero unused and attains the bound for 3. -/
theorem nine_seats :
    let pairs : List (ZMod 9 × ZMod 9) := [(1,4), (2,5), (3,6), (7,8)]
    let lengths := pairs.map fun p => zmodDist 9 p.1 p.2
    (∀ z : ZMod 9, (pairs.flatMap fun p => [p.1, p.2]).count z = if z = 0 then 0 else 1) ∧
    lengths = [3,3,3,1] ∧ (lengths.filter (3 ∣ ·)).length = (9 - 3) / 2 := by
  decide

lemma dvd_complement {e v r : ℕ} (he : e ∣ v) (hr : r ≤ v) :
    e ∣ r ↔ e ∣ v - r :=
  (Nat.dvd_sub_iff_right hr he).symm

/-- The two directed differences have complementary representatives. -/
lemma orient_iff {v : ℕ} [NeZero v] {x y : ZMod v} (hxy : x ≠ y) (r : ZMod v) :
    zmodDist v x y = min r.val (v - r.val) ↔ x - y = r ∨ y - x = r := by
  have : NeZero (x - y) := ⟨sub_ne_zero.mpr hxy⟩
  have h : (y - x).val = v - (x - y).val := by
    rw [← neg_sub x y, ZMod.val_neg_of_ne_zero]
  rw [zmodDist, ← (ZMod.val_injective v).eq_iff (a := x - y),
    ← (ZMod.val_injective v).eq_iff (a := y - x)]
  have := ZMod.val_lt (x - y)
  have := ZMod.val_lt r
  omega

/-- Kovács's difference formulation, with one directed difference per index. -/
theorem kovacs_iff {v n : ℕ} (hv : v = 2*n+1)
    (R : Fin n → ZMod v) (hr : ∀ i, R i ≠ 0) :
    (∃ e : (Fin n ⊕ Fin n) ≃ {z : ZMod v // z ≠ 0}, ∀ i,
      (e (.inl i)).val - (e (.inr i)).val = R i) ↔
    ∀ d : ℕ, d ∣ v → (Finset.univ.filter fun i => d ∣ (R i).val).card ≤ (v - d) / 2 := by
  subst v
  let L (i : Fin n) := min (R i).val (2*n+1 - (R i).val)
  have hL (i) : 1 ≤ L i ∧ L i ≤ n := by
    have := ZMod.val_pos.mpr (hr i)
    have := ZMod.val_lt (R i)
    unfold L
    omega
  have counts (d : ℕ) (hd : d ∣ 2*n+1) :
      (Finset.univ.filter fun i => d ∣ L i) =
      (Finset.univ.filter fun i => d ∣ (R i).val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
    rcases le_total (R i).val (2*n+1 - (R i).val) with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h, ← dvd_complement hd (ZMod.val_lt (R i)).le]
  have orient (e : (Fin n ⊕ Fin n) ≃ {z : ZMod (2*n+1) // z ≠ 0}) (i : Fin n) :=
    orient_iff (x := (e (.inl i)).val) (y := (e (.inr i)).val)
      (fun h => Sum.inl_ne_inr (e.injective (Subtype.ext h))) (R i)
  have pp := pasotti_pellegrini_iff rfl L hL 0
  constructor
  · rintro ⟨e, h⟩ d hd
    rw [← counts d hd]
    exact pp.mp ⟨e, fun i => (orient e i).mpr (.inl (h i))⟩ d hd
  intro ha
  obtain ⟨e, he⟩ := pp.mpr (fun d hd => by rw [counts d hd]; exact ha d hd)
  -- Swap just the two copies of each index whose first orientation is wrong.
  classical
  let keep (i : Fin n) := (e (.inl i)).val - (e (.inr i)).val = R i
  let f : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
    Sum.elim (fun i => if keep i then .inl i else .inr i)
             (fun i => if keep i then .inr i else .inl i)
  have hf : Function.Involutive f := by
    rintro (i | i) <;> by_cases h : keep i <;> simp [f, h]
  refine ⟨hf.toPerm.trans e, fun i => ?_⟩
  change (e (f (.inl i))).val - (e (f (.inr i))).val = R i
  by_cases h : keep i
  · simpa only [f, Sum.elim_inl, Sum.elim_inr, ite_eq_left h] using h
  simpa only [f, Sum.elim_inl, Sum.elim_inr, ite_eq_right h] using
    ((orient e i).mp (he i)).resolve_left h

end BacherPrimePower
