import Upper

/-! Sum over all slots. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

variable {r w : ℕ → ℝ}

theorem slot_pos (i : ℕ) : 1 ≤ slot r i := by unfold slot; omega

/-- The parity algorithm holds the heaviest job of each slot. -/
theorem always_value (hw : ∀ i, 0 ≤ w i) (n s : ℕ) :
    high r w n s ≤ ∑ i ∈ (Finset.range n).filter (fun i => slot r i = s),
      w i * coin.real (always r w n i) := by
  have nn : ∀ i ∈ (Finset.range n).filter (fun i => slot r i = s),
      0 ≤ w i * coin.real (always r w n i) := fun i _ => mul_nonneg (hw i) measureReal_nonneg
  rcases (high_nonneg (r := r) (w := w) n s).eq_or_lt with h | h
  · rw [← h]; exact Finset.sum_nonneg nn
  obtain ⟨i, hi, hs, -, h2⟩ := crossing h le_rfl
  obtain ⟨k, hk, hks, hb, hik⟩ := exists_best (r := r) (w := w) (on := fun _ => True) hi trivial
  have e : always r w n k = univ := eq_univ_of_forall fun _ => hb
  calc _ ≤ w k := h2.trans hik
    _ = w k * coin.real (always r w n k) := by rw [e, probReal_univ, mul_one]
    _ ≤ _ := Finset.single_le_sum (f := fun i => w i * coin.real (always r w n i)) nn
      (by simp [hk, hks, hs])

theorem total (hw : ∀ i, 0 ≤ w i) {n : ℕ} (O : Ordered r n) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < n) (hd : ∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j) :
    ∑ i ∈ I, w i ≤ 29258/15279 *
      ∑ i ∈ Finset.range n, w i * mass (5/11) (5/33) r w (4950/14629) n i := by
  let N := (Finset.range n).sup (slot r) + 1
  have hN : ∀ i < n, slot r i < N := fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f := slot r) (Finset.mem_range.2 hi))
  let y : ℕ → ℝ := fun s => ∑ i ∈ I.filter (fun i => slot r i = s), w i
  have ycase : ∀ s, y s = 0 ∨ ∃ i ∈ I, slot r i = s ∧ w i = y s := by
    intro s
    rcases (I.filter fun i => slot r i = s).eq_empty_or_nonempty with h | ⟨i, hi⟩
    · left; simp only [y, h, Finset.sum_empty]
    · right
      have hi' := Finset.mem_filter.1 hi
      have : I.filter (fun i => slot r i = s) = {i} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
        have hj' := Finset.mem_filter.1 hj
        rcases lt_trichotomy i j with c | c | c
        · have := slot_lt (O.nonneg i) (hd i hi'.1 j hj'.1 c); omega
        · exact c.symm
        · have := slot_lt (O.nonneg j) (hd j hj'.1 i hi'.1 c); omega
      exact ⟨i, hi'.1, hi'.2, by simp only [y, this, Finset.sum_singleton]⟩
  have y0 : ∀ s, 0 ≤ y s := fun s => Finset.sum_nonneg fun i _ => hw i
  have yh : ∀ s, y s ≤ high r w n s := by
    intro s
    rcases ycase s with h | ⟨i, hi, hs, h⟩
    · rw [h]; exact high_nonneg n s
    · rw [← h]; exact le_top (hI i hi) hs
  have hpair := fun s => pair_value (a := 5/11) (l := 5/33) (r := r) (w := w) (by norm_num)
    (by norm_num) (by norm_num) hw O (y0 (s+1)) (yh s) (by
      rcases ycase (s+1) with h | ⟨k, hk, hs, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨k, hI k hk, hs, h, ?_⟩
        rcases ycase s with h' | ⟨i, hi, hs', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨i, hI i hi, hs', h',
            hd i hi k hk (lt_of_slot O.mono (hI i hi) (by omega))⟩)
  have shift : ∀ f : ℕ → ℝ, f 0 = 0 → f N = 0 →
      ∑ s ∈ Finset.range N, f (s+1) = ∑ s ∈ Finset.range N, f s := by
    intro f h0 h1
    have a1 := Finset.sum_range_succ f N
    have a2 := Finset.sum_range_succ' f N
    linarith
  have none : ∀ s, (∀ i < n, slot r i ≠ s) → high r w n s = 0 := fun s h =>
    le_antisymm (top_le le_rfl fun k hk c => absurd c (h k hk)) (high_nonneg n s)
  have h0 : high r w n 0 = 0 := none 0 fun i _ => by have := slot_pos (r := r) i; omega
  have h1 : high r w n N = 0 := none N fun i hi => (hN i hi).ne
  have s1 := shift (high r w n) h0 h1
  have s2 := shift y (le_antisymm ((yh 0).trans_eq h0) (y0 0)) (le_antisymm ((yh N).trans_eq h1) (y0 N))
  have s3 : ∑ s ∈ Finset.range N, y s = ∑ i ∈ I, w i :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2 (hN i (hI i hi))) _
  have s4 : ∀ f : ℕ → ℝ, ∑ s ∈ Finset.range N, ∑ i ∈ (Finset.range n).filter
      (fun i => slot r i = s), f i = ∑ i ∈ Finset.range n, f i := fun f =>
    Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_range.2 (hN i (Finset.mem_range.1 hi))) _
  have s5 : ∀ f : ℕ → ℝ, ∑ s ∈ Finset.range N, ∑ i ∈ (Finset.range n).filter
      (fun i => slot r i = s + 1), f i = ∑ i ∈ Finset.range n, f i := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range n) (t := Finset.range N)
      (g := fun i => slot r i - 1) (fun i hi => Finset.mem_range.2 (by
        have := hN i (Finset.mem_range.1 hi); omega)) f]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr (Finset.filter_congr fun i _ => ?_)
      fun _ _ => rfl
    have := slot_pos (r := r) i; omega
  have P := Finset.sum_le_sum fun s (_ : s ∈ Finset.range N) => hpair s
  have A := Finset.sum_le_sum fun s (_ : s ∈ Finset.range N) => always_value (r := r) hw n s
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    s4, s5, s1, s2, s3] at P A
  have e : ∑ i ∈ Finset.range n, w i * mass (5/11) (5/33) r w (4950/14629) n i =
      4950/14629 * ((∑ i ∈ Finset.range n, w i * coin.real (firstSet (5/11) (5/33) r w n i) +
        ∑ i ∈ Finset.range n, w i * coin.real (secondSet (5/11) (5/33) r w n i)) / 3) +
      (1 - 4950/14629) * ((∑ i ∈ Finset.range n, w i * coin.real (always r w n i)) / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold mass; ring
  rw [e]
  generalize ∑ i ∈ Finset.range n, w i * coin.real (firstSet (5/11) (5/33) r w n i) = F at P ⊢
  generalize ∑ i ∈ Finset.range n, w i * coin.real (secondSet (5/11) (5/33) r w n i) = G at P ⊢
  generalize ∑ i ∈ Finset.range n, w i * coin.real (always r w n i) = E at A ⊢
  generalize ∑ i ∈ Finset.range N, high r w n i = B at P A
  generalize ∑ i ∈ I, w i = Y at P ⊢
  norm_num at P ⊢
  linarith

/-- There is a randomized algorithm of ratio less than 1.915. -/
theorem upper : Competitive Input (29258/15279) :=
  competitive_of_table (table (a := 5/11) (l := 5/33) (t := 4950/14629) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)) (by norm_num) fun _ H I hI =>
      total H.weight_nonneg H.ordered I hI.1 hI.2

end
end IntervalScheduling

