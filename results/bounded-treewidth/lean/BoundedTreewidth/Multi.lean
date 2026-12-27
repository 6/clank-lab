import BoundedTreewidth.Transfer

/-!
# Counting multisets

If `T` has `c d` elements of size `d` and there are `g n` multisets of total size `n`, then
`n * g n = ∑ s k * g (n - k)` with `s k = ∑_{d ∣ k} d * c d`.
-/

namespace BTW

open scoped ENNReal

theorem card_eq_tsum {α : Type} (p : α → Prop) [DecidablePred p] [Finite {a // p a}] :
    ((Nat.card {a // p a} : ℕ) : ℝ≥0∞) = ∑' a, if p a then 1 else 0 := by
  have := Fintype.ofFinite {a // p a}
  have h1 : ∑' a : {a // p a}, (1 : ℝ≥0∞) = ∑' a, if p a then 1 else 0 := by
    refine (tsum_subtype {a | p a} fun _ => (1 : ℝ≥0∞)).trans (tsum_congr fun a => ?_)
    simp [Set.indicator]
  rw [← h1, tsum_fintype]
  simp

section
variable {T : Type} (size : T → ℕ)

/-- The total size. -/
def wtot (M : Multiset T) : ℕ := (M.map size).sum

theorem wtot_add (M N : Multiset T) : wtot size (M + N) = wtot size M + wtot size N := by
  simp [wtot]

theorem wtot_replicate (j : ℕ) (a : T) : wtot size (Multiset.replicate j a) = j * size a := by
  simp [wtot]

theorem tsum_lt (n : ℕ) : ∑' j : ℕ, (if j < n then (1 : ℝ≥0∞) else 0) = n := by
  rw [tsum_eq_sum (s := Finset.range n) fun j hj => by
    rw [ite_eq_right]; simpa using hj, Finset.sum_ite_of_true fun j hj => Finset.mem_range.1 hj]
  simp

open Classical in
theorem wtot_eq (M : Multiset T) :
    (wtot size M : ℝ≥0∞) = ∑' a, (size a : ℝ≥0∞) * ∑' j : ℕ, if j < M.count a then 1 else 0 := by
  simp only [tsum_lt]
  induction M using Multiset.induction_on with
  | empty => simp [wtot]
  | cons b M ih =>
    have h1 : ∀ a, (size a : ℝ≥0∞) * ((b ::ₘ M).count a : ℕ) =
        (size a : ℝ≥0∞) * (M.count a : ℕ) + if a = b then (size a : ℝ≥0∞) else 0 := fun a => by
      rw [Multiset.count_cons]
      split_ifs <;> push_cast <;> ring
    rw [tsum_congr h1, ENNReal.tsum_add, ← ih, tsum_ite_eq]
    simp [wtot, add_comm]

open Classical in
theorem count_shift (n : ℕ) (a : T) (j : ℕ) :
    ∑' M : Multiset T, (if wtot size M = n then (1 : ℝ≥0∞) else 0) *
        (if j < M.count a then 1 else 0) =
      ∑' M : Multiset T, if wtot size M + (j + 1) * size a = n then 1 else 0 := by
  let f : Multiset T → Multiset T := fun M => M + Multiset.replicate (j + 1) a
  have hf : Function.Injective f := fun M N h => add_right_cancel h
  rw [← hf.tsum_eq]
  · refine tsum_congr fun M => ?_
    simp only [f, wtot_add, wtot_replicate, Multiset.count_add, Multiset.count_replicate_self]
    rw [ite_eq_left (show j < M.count a + (j + 1) by omega), mul_one]
  · intro M hM
    have h1 : j < M.count a := by
      by_contra h
      simp [h] at hM
    refine ⟨M - Multiset.replicate (j + 1) a, Multiset.sub_add_cancel ?_⟩
    exact Multiset.le_count_iff_replicate_le.1 h1

open Classical in
theorem multiset_identity {c g : ℕ → ℕ}
    (hc : ∀ d, Finite {a // size a = d} ∧ Nat.card {a // size a = d} = c d)
    (hg : ∀ n, Finite {M // wtot size M = n} ∧ Nat.card {M // wtot size M = n} = g n)
    (h0 : ∀ a, 0 < size a) (n : ℕ) :
    n * g n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, sdiv c p.1 * g p.2 := by
  have hc' : ∀ d, (c d : ℝ≥0∞) = ∑' a, if size a = d then 1 else 0 := fun d => by
    have := (hc d).1; rw [← (hc d).2, card_eq_tsum]
  have hg' : ∀ n, (g n : ℝ≥0∞) = ∑' M, if wtot size M = n then 1 else 0 := fun n => by
    have := (hg n).1; rw [← (hg n).2, card_eq_tsum]
  have hs : ∀ k, (sdiv c k : ℝ≥0∞) =
      ∑' a, (size a : ℝ≥0∞) * if size a ∈ k.divisors then 1 else 0 := fun k => by
    simp only [sdiv]
    push_cast
    simp only [hc', ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun a => ?_
    by_cases h : size a ∈ k.divisors
    · rw [ite_eq_left h, Finset.sum_eq_single_of_mem _ h fun d _ hd => by simp [hd.symm]]
      simp
    · rw [ite_eq_right h, mul_zero]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [ite_eq_right, mul_zero]
      rintro rfl; exact h hd
  have key : (n : ℝ≥0∞) * g n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (sdiv c p.1 : ℝ≥0∞) * g p.2 := by
    calc (n : ℝ≥0∞) * g n
        = ∑' M : Multiset T, (if wtot size M = n then 1 else 0) * (wtot size M : ℝ≥0∞) := by
          rw [hg', ← ENNReal.tsum_mul_left]
          refine tsum_congr fun M => ?_
          split_ifs with h <;> simp [h]
      _ = ∑' a, ∑' j : ℕ, (size a : ℝ≥0∞) *
            ∑' M : Multiset T, if wtot size M + (j + 1) * size a = n then 1 else 0 := by
          simp only [wtot_eq, ← count_shift, ← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun a => ?_
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun j => tsum_congr fun M => ?_
          ring
      _ = ∑' a, ∑' M : Multiset T, (size a : ℝ≥0∞) *
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              (if size a ∈ p.1.divisors then 1 else 0) * if wtot size M = p.2 then 1 else 0 := by
          refine tsum_congr fun a => ?_
          simp only [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun M => ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          by_cases h : ∃ j, wtot size M + (j + 1) * size a = n
          · obtain ⟨j, hj⟩ := h
            rw [tsum_eq_single j fun i hi => ?_, ite_eq_left hj,
              Finset.sum_eq_single_of_mem ((j + 1) * size a, wtot size M) (by simp; omega) ?_]
            · have : size a ∈ ((j + 1) * size a).divisors :=
                Nat.mem_divisors.2 ⟨dvd_mul_left _ _, (Nat.mul_pos j.succ_pos (h0 a)).ne'⟩
              simp only [this, ite_true, mul_one]
            · rintro ⟨x, y⟩ hp hne
              by_cases h2 : wtot size M = y
              · refine (hne ?_).elim
                have : x + y = n := by simpa using hp
                subst h2
                ext <;> simp; omega
              · simp [h2]
            · rw [ite_eq_right]
              intro h
              have : (i + 1) * size a = (j + 1) * size a := by omega
              exact hi (by simpa using Nat.eq_of_mul_eq_mul_right (h0 a) this)
          · rw [ENNReal.tsum_eq_zero.2 fun j => ite_eq_right fun hj => h ⟨j, hj⟩]
            refine (Finset.sum_eq_zero ?_).symm
            rintro ⟨x, y⟩ hp
            have hp' : x + y = n := by simpa using hp
            by_cases h2 : wtot size M = y
            · rw [ite_eq_right, zero_mul]
              intro h3
              obtain ⟨⟨q, hq⟩, hx⟩ := Nat.mem_divisors.1 h3
              rcases q with _ | q
              · exact hx (by simpa using hq)
              · refine h ⟨q, ?_⟩
                simp only at hq
                rw [h2, mul_comm, ← hq]; omega
            · simp [h2]
      _ = _ := by
          have h1 : ∀ p : ℕ × ℕ, (sdiv c p.1 : ℝ≥0∞) * g p.2 = ∑' a, ∑' M : Multiset T,
              (size a : ℝ≥0∞) * ((if size a ∈ p.1.divisors then 1 else 0) *
                if wtot size M = p.2 then 1 else 0) := fun p => by
            rw [hs, hg', ← ENNReal.tsum_mul_right]
            refine tsum_congr fun a => ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun M => mul_assoc _ _ _
          simp only [h1]
          rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          refine tsum_congr fun a => ?_
          rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact tsum_congr fun M => Finset.mul_sum _ _ _
  exact_mod_cast key

end

/-- Two families with the same multiset of values differ by a bijection of the index sets. -/
theorem exists_equiv_of_map_eq {α β T : Type} [Fintype α] [Fintype β] {f : α → T} {g : β → T}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ σ : α ≃ β, ∀ a, g (σ a) = f a := by
  classical
  have h1 : ∀ x, Nonempty ({a // f a = x} ≃ {b // g b = x}) := fun x => by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have := congrArg (Multiset.count x) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using this
  let σ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun x => (h1 x).some).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨σ, fun a => ((h1 (f a)).some ⟨a, rfl⟩).2⟩

end BTW
