import CyclicResultants.Centre

/-! The sum at the distinguished point fixes every square-root sign. -/
noncomputable section
namespace SZ.Local

variable {K E : Type} [Field K] [Field E] {g : ℕ} {S : Fin g → Finset K} {a : Fin g → K}
  {j : K →+* E} {O : ValuationSubring E} {w v : Fin g → E} {t : E}

lemma find_sign (h : Good S a) (he : Same (liftSets j S) (j ∘ a) w v)
    (i : Fin g) : ∃ s : ℤ, s ≤ 1 ∧
    v i * U j S a v i = j (s : K) * (w i * U j S a w i) := by
  have hi := (he.2 i).symm
  rw [factor h, factor h] at hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hp | hp
  · exact ⟨1, le_rfl, by simpa using hp⟩
  · exact ⟨-1, by decide, by simpa using hp⟩

lemma close_sign (h : Good S a) (hj : ∀ x, j x ∈ O)
    (hw : ∀ i, w i ∈ O.nonunits) (hv : ∀ i, v i ∈ O.nonunits)
    (ht : ∀ i, w i / t - 1 ∈ O.nonunits)
    (i : Fin g) (s : K)
    (hp : v i * U j S a v i = j s * (w i * U j S a w i)) :
    v i / t - j s ∈ O.nonunits := by
  obtain ⟨hne, hu⟩ := unit_U h hj hv i
  have hc : U j S a w i - U j S a v i ∈ O.nonunits := by
    simpa using O.nonunits.sub_mem (u_close hj hw S a i) (u_close hj hv S a i)
  have hx := O.nonunits.add_mem (small_mul (ht i) (int_U hj hw S a i)) hc
  have hy := small_mul (mul_small (hj s) hx) hu
  convert hy using 1
  apply mul_right_cancel₀ hne
  rw [inv_mul_cancel_right₀ hne]
  rw [sub_mul, div_mul_eq_mul_div, hp]
  ring

lemma all_positive [CharZero K] (hj : ∀ x, j x ∈ O)
    (he : (∑ i, w i) = ∑ i, v i) (ht : ∀ i, w i / t - 1 ∈ O.nonunits)
    (s : Fin g → ℤ) (hs : ∀ i, s i ≤ 1) (hv : ∀ i, v i / t - j (s i : K) ∈ O.nonunits) :
    ∀ i, s i = 1 := by
  have hx : (∑ i, (v i / t - j (s i : K))) ∈ O.nonunits :=
    O.nonunits.sum_mem (fun i _ => hv i)
  have hy : (∑ i, (w i / t - 1)) ∈ O.nonunits :=
    O.nonunits.sum_mem (fun i _ => ht i)
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, he] at hx hy
  have hd : j (((∑ i, s i : ℤ) : K) - ↑(∑ _i : Fin g, (1 : ℤ))) ∈ O.nonunits := by
    simpa only [Int.cast_sum, map_sub, map_sum, Int.cast_one, map_one, sub_sub_sub_cancel_left]
      using O.nonunits.sub_mem hy hx
  have hsum : (∑ i, s i) = ∑ _i : Fin g, (1 : ℤ) :=
    Int.cast_injective (α := K) (sub_eq_zero.mp (tiny_const hj hd))
  exact fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hs i)).mp hsum i (Finset.mem_univ _)

lemma unsigned [CharZero K] (h : Good S a) (hj : ∀ x, j x ∈ O)
    (hw : ∀ i, w i ∈ O.nonunits) (hv : ∀ i, v i ∈ O.nonunits)
    (ht : ∀ i, w i / t - 1 ∈ O.nonunits) (he : Same (liftSets j S) (j ∘ a) w v)
    (i : Fin g) : v i * U j S a v i = w i * U j S a w i := by
  choose s hs hp using find_sign h he
  have hi := all_positive hj he.1 ht s hs (fun k => close_sign h hj hw hv ht k _ (hp k))
  simpa [hi] using hp i

end SZ.Local
