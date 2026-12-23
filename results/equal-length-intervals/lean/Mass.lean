import Slots

/-! The holding probabilities of the algorithm, and why they form a table. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

variable (a l : ℝ) (r w : ℕ → ℝ)

/-- Largest weight in slot `s` among the first `n` jobs. -/
def high (n s : ℕ) : ℝ := top w (fun k => slot r k = s) n

/-- Largest weight in the slot after that of job `i`, released before job `i` ends. -/
def rival (n i : ℕ) : ℝ := top w (fun k => slot r k = slot r i + 1 ∧ r k < r i + 1) n

/-- Job `i` is the first in its slot to reach the level `B(1 - a p^2)`, and no rival has
reached `p B / l`. -/
def firstSet (n i : ℕ) : Set ℝ :=
  {p | high r w i (slot r i) < high r w n (slot r i) * (1 - a*p^2) ∧
    high r w n (slot r i) * (1 - a*p^2) ≤ w i ∧ l * rival r w n i < p * high r w n (slot r i)}

/-- After the release of job `k`, a job of the slot before is still held. -/
def Busy (p : ℝ) (k : ℕ) : Prop :=
  ∃ i < k, slot r i + 1 = slot r k ∧ p ∈ firstSet a l r w (k+1) i ∧ r k < r i + 1

def bestSet (on : ℝ → ℕ → Prop) (n k : ℕ) : Set ℝ := {p | Best r w (on p) n k}

def secondSet : ℕ → ℕ → Set ℝ := bestSet r w fun p k => ¬ Busy a l r w p k
def always : ℕ → ℕ → Set ℝ := bestSet r w fun _ _ => True

/-- One third for each phase of the pairs, mixed with the parity algorithm. -/
def mass (t : ℝ) (n i : ℕ) : ℝ :=
  t * ((coin.real (firstSet a l r w n i) + coin.real (secondSet a l r w n i)) / 3) +
    (1 - t) * (coin.real (always r w n i) / 2)

variable {a l r w}

theorem high_nonneg (n s : ℕ) : 0 ≤ high r w n s := top_nonneg n
theorem rival_nonneg (n i : ℕ) : 0 ≤ rival r w n i := top_nonneg n

theorem measurable_first (n i : ℕ) : MeasurableSet (firstSet a l r w n i) := by
  have h1 : MeasurableSet {p : ℝ | high r w i (slot r i) < high r w n (slot r i) * (1 - a*p^2)} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {p : ℝ | high r w n (slot r i) * (1 - a*p^2) ≤ w i} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h3 : MeasurableSet {p : ℝ | l * rival r w n i < p * high r w n (slot r i)} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem measurable_busy (k : ℕ) : MeasurableSet {p | Busy a l r w p k} := by
  have : {p | Busy a l r w p k} = ⋃ i, ⋃ (_ : i < k ∧ slot r i + 1 = slot r k ∧ r k < r i + 1),
      firstSet a l r w (k+1) i := by
    ext p
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, h1, h2, h3, h4⟩ => ⟨i, ⟨h1, h2, h4⟩, h3⟩,
      fun ⟨i, ⟨h1, h2, h4⟩, h3⟩ => ⟨i, h1, h2, h3, h4⟩⟩
  rw [this]
  exact .iUnion fun i => .iUnion fun _ => measurable_first _ _

theorem measurable_best {on : ℝ → ℕ → Prop} (h : ∀ k, MeasurableSet {p | on p k}) (n k : ℕ) :
    MeasurableSet (bestSet r w on n k) := by
  have : bestSet r w on n k = {p | on p k} ∩
      ((⋂ i, {p | on p i}ᶜ ∪ {_p : ℝ | i < k → slot r i = slot r k → w i < w k}) ∩
        ⋂ i, {p | on p i}ᶜ ∪ {_p : ℝ | i < n → k < i → slot r i = slot r k → w i ≤ w k}) := by
    ext p
    simp only [bestSet, Best, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)) <;>
      tauto
  rw [this]
  exact (h k).inter ((MeasurableSet.iInter fun i => (h i).compl.union (.const _)).inter
    (MeasurableSet.iInter fun i => (h i).compl.union (.const _)))

theorem measurable_second (n k : ℕ) : MeasurableSet (secondSet a l r w n k) :=
  measurable_best (fun k => (measurable_busy k).compl) n k

theorem measurable_always (n k : ℕ) : MeasurableSet (always r w n k) :=
  measurable_best (fun _ => .const _) n k

/-- The jobs `i < n` are in order of release. -/
structure Ordered (r : ℕ → ℝ) (n : ℕ) : Prop where
  nonneg : ∀ i, 0 ≤ r i
  mono : ∀ i j, i ≤ j → j < n → r i ≤ r j

theorem high_eq {n k s : ℕ} (O : Ordered r n) (hk : k < n) (h : s < slot r k) :
    high r w n s = high r w k s :=
  le_antisymm
    (top_le_top fun _ hj c => ⟨lt_of_slot O.mono hj (by rw [c]; exact h), c⟩)
    (top_mono hk.le)

theorem bestSet_anti {on : ℝ → ℕ → Prop} {n i : ℕ} :
    bestSet r w on (n+1) i ⊆ bestSet r w on n i := fun _ h => Best.anti h

theorem firstSet_disjoint {n i j : ℕ} (hij : i < j) (s : slot r i = slot r j) :
    Disjoint (firstSet a l r w n i) (firstSet a l r w n j) := by
  refine Set.disjoint_left.2 fun p h h' => ?_
  have h1 : w i ≤ high r w j (slot r j) := le_top hij s
  have h2 := h.2.1
  have h3 := h'.1
  rw [s] at h2; linarith

theorem bestSet_disjoint {on : ℝ → ℕ → Prop} {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (s : slot r i = slot r j) : Disjoint (bestSet r w on n i) (bestSet r w on n j) :=
  Set.disjoint_left.2 fun _ h h' => hij (h.unique h' hi hj s)

/-- While a job of one slot is held, no job of the next slot is. -/
theorem first_second_disjoint (hl : 0 < l) {n i k : ℕ} (O : Ordered r (n+1)) (hk : k < n+1)
    (hi : i < n+1) (s : slot r i + 1 = slot r k) (live : r n < r i + 1) :
    Disjoint (firstSet a l r w (n+1) i) (secondSet a l r w (n+1) k) := by
  refine Set.disjoint_left.2 fun p h h' => h'.1 ?_
  have hik : i < k := lt_of_slot O.mono hi (by omega)
  have hkn : r k ≤ r n := O.mono k n (by omega) (by omega)
  have e1 : high r w (n+1) (slot r i) = high r w k (slot r i) := high_eq O hk (by omega)
  have e2 : high r w (k+1) (slot r i) = high r w k (slot r i) :=
    high_eq ⟨O.nonneg, fun i j h hj => O.mono i j h (by omega)⟩ (by omega) (by omega)
  refine ⟨i, hik, s, ?_, by linarith⟩
  obtain ⟨h1, h2, h3⟩ := h
  rw [e1] at h1 h2 h3
  refine ⟨by rwa [e2], by rwa [e2], ?_⟩
  rw [e2]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (top_mono (by omega)) hl.le) h3

theorem sum_le_one {ι : Type} (S : Finset ι) {A : ι → Set ℝ} (hm : ∀ i ∈ S, MeasurableSet (A i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (A i) (A j)) : ∑ i ∈ S, coin.real (A i) ≤ 1 := by
  rw [← measureReal_biUnion_finset (fun i hi j hj h => hd i hi j hj h) hm]
  exact measureReal_le_one

theorem sum_first_le (S : Finset ℕ) (n s : ℕ) (hS : ∀ i ∈ S, slot r i = s) :
    ∑ i ∈ S, coin.real (firstSet a l r w n i) ≤ 1 := by
  refine sum_le_one S (fun i _ => measurable_first n i) fun i hi j hj h => ?_
  rcases Nat.lt_or_gt_of_ne h with c | c
  · exact firstSet_disjoint c ((hS i hi).trans (hS j hj).symm)
  · exact (firstSet_disjoint c ((hS j hj).trans (hS i hi).symm)).symm

theorem sum_best_le {on : ℝ → ℕ → Prop} (h : ∀ k, MeasurableSet {p | on p k}) (S : Finset ℕ)
    (n s : ℕ) (hS : ∀ i ∈ S, slot r i = s ∧ i < n) :
    ∑ i ∈ S, coin.real (bestSet r w on n i) ≤ 1 :=
  sum_le_one S (fun i _ => measurable_best h n i) fun i hi j hj hij =>
    bestSet_disjoint (hS i hi).2 (hS j hj).2 hij ((hS i hi).1.trans (hS j hj).1.symm)

/-- At most one machine is used. -/
theorem mass_cap (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {n : ℕ} (O : Ordered r (n+1)) :
    ∑ i ∈ (Finset.range (n+1)).filter (fun i => r n < r i + 1), mass a l r w t (n+1) i ≤ 1 := by
  set S := (Finset.range (n+1)).filter (fun i => r n < r i + 1)
  have hS : ∀ i ∈ S, i < n+1 ∧ r n < r i + 1 := fun i hi => by simpa [S] using hi
  let P := S.filter fun i => slot r i = slot r n
  let Q := S.filter fun i => ¬ slot r i = slot r n
  have hP : ∀ i ∈ P, slot r i = slot r n ∧ i < n+1 ∧ r n < r i + 1 := fun i hi => by
    obtain ⟨h, h'⟩ := Finset.mem_filter.1 hi; exact ⟨h', hS i h⟩
  have hQ : ∀ i ∈ Q, slot r i + 1 = slot r n ∧ i < n+1 ∧ r n < r i + 1 := fun i hi => by
    obtain ⟨h, h'⟩ := Finset.mem_filter.1 hi
    obtain ⟨h1, h2⟩ := hS i h
    have a1 := slot_mono (O.mono i n (by omega) (by omega))
    have a2 := slot_le_succ (O.nonneg i) h2
    exact ⟨by omega, h1, h2⟩
  have split : ∀ f : ℕ → ℝ, ∑ i ∈ S, f i = ∑ i ∈ P, f i + ∑ i ∈ Q, f i := fun f =>
    (Finset.sum_filter_add_sum_filter_not S _ f).symm
  have mb := fun k => (measurable_busy (a := a) (l := l) (r := r) (w := w) k).compl
  have h1 : ∑ i ∈ P, coin.real (firstSet a l r w (n+1) i) ≤ 1 :=
    sum_first_le P _ _ fun i hi => (hP i hi).1
  have h2 : ∑ i ∈ Q, coin.real (secondSet a l r w (n+1) i) ≤ 1 :=
    sum_best_le mb Q _ (slot r n - 1) fun i hi => ⟨by have := (hQ i hi).1; omega, (hQ i hi).2.1⟩
  have h3 : ∑ i ∈ P, coin.real (always r w (n+1) i) ≤ 1 :=
    sum_best_le (fun _ => .const _) P _ _ fun i hi => ⟨(hP i hi).1, (hP i hi).2.1⟩
  have h4 : ∑ i ∈ Q, coin.real (always r w (n+1) i) ≤ 1 :=
    sum_best_le (fun _ => .const _) Q _ (slot r n - 1) fun i hi =>
      ⟨by have := (hQ i hi).1; omega, (hQ i hi).2.1⟩
  have h5 : ∑ i ∈ P, coin.real (secondSet a l r w (n+1) i) +
      ∑ i ∈ Q, coin.real (firstSet a l r w (n+1) i) ≤ 1 := by
    have := sum_le_one (P.disjSum Q)
      (A := Sum.elim (secondSet a l r w (n+1)) (firstSet a l r w (n+1))) ?_ ?_
    · rwa [Finset.sum_disjSum] at this
    · rintro (i | i) _
      · exact measurable_second _ _
      · exact measurable_first _ _
    · rintro (i | i) hi (j | j) hj hij
      · have hi := hP i (Finset.inl_mem_disjSum.1 hi)
        have hj := hP j (Finset.inl_mem_disjSum.1 hj)
        exact bestSet_disjoint (on := fun p k => ¬ Busy a l r w p k) hi.2.1 hj.2.1
          (fun h => hij (by rw [h])) (hi.1.trans hj.1.symm)
      · have hi := hP i (Finset.inl_mem_disjSum.1 hi)
        have hj := hQ j (Finset.inr_mem_disjSum.1 hj)
        exact (first_second_disjoint hl O hi.2.1 hj.2.1 (hj.1.trans hi.1.symm) hj.2.2).symm
      · have hi := hQ i (Finset.inr_mem_disjSum.1 hi)
        have hj := hP j (Finset.inl_mem_disjSum.1 hj)
        exact first_second_disjoint hl O hj.2.1 hi.2.1 (hi.1.trans hj.1.symm) hi.2.2
      · have hi := hQ i (Finset.inr_mem_disjSum.1 hi)
        have hj := hQ j (Finset.inr_mem_disjSum.1 hj)
        have s : slot r i = slot r j := by omega
        rcases Nat.lt_or_gt_of_ne (fun h => hij (by rw [h]) : i ≠ j) with c | c
        · exact firstSet_disjoint c s
        · exact (firstSet_disjoint c s.symm).symm
  have key : ∑ i ∈ S, mass a l r w t (n+1) i =
      t * ((∑ i ∈ P, coin.real (firstSet a l r w (n+1) i) +
        ∑ i ∈ Q, coin.real (secondSet a l r w (n+1) i) +
        (∑ i ∈ P, coin.real (secondSet a l r w (n+1) i) +
          ∑ i ∈ Q, coin.real (firstSet a l r w (n+1) i))) / 3) +
      (1 - t) * ((∑ i ∈ P, coin.real (always r w (n+1) i) +
        ∑ i ∈ Q, coin.real (always r w (n+1) i)) / 2) := by
    simp only [mass]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, Finset.sum_add_distrib, split, split, split]
    ring
  rw [key]
  have b1 : t * ((∑ i ∈ P, coin.real (firstSet a l r w (n+1) i) +
        ∑ i ∈ Q, coin.real (secondSet a l r w (n+1) i) +
        (∑ i ∈ P, coin.real (secondSet a l r w (n+1) i) +
          ∑ i ∈ Q, coin.real (firstSet a l r w (n+1) i))) / 3) ≤ t * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have b2 : (1 - t) * ((∑ i ∈ P, coin.real (always r w (n+1) i) +
        ∑ i ∈ Q, coin.real (always r w (n+1) i)) / 2) ≤ (1 - t) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

theorem first_anti (ha : 0 < a) (hl : 0 < l) {n i : ℕ} (O : Ordered r (n+1))
    (hi : i < n) :
    coin.real (firstSet a l r w (n+1) i) ≤ coin.real (firstSet a l r w n i) := by
  by_cases s : slot r n = slot r i
  · have none : ∀ m ≤ n+1, rival r w m i = 0 := fun m hm =>
      le_antisymm (top_le le_rfl fun k hk c => by
        have := slot_mono (O.mono k n (by omega) (by omega)); omega) (rival_nonneg m i)
    have := cross_anti (m := high r w i (slot r i)) (v := w i) (B := high r w n (slot r i))
      (B' := high r w (n+1) (slot r i)) ha (high_nonneg _ _) (high_nonneg _ _)
      (le_top hi rfl) (top_mono (by omega))
    simpa only [firstSet, none n (by omega), none (n+1) le_rfl, mul_zero] using this
  · have e : high r w (n+1) (slot r i) = high r w n (slot r i) := by
      simp only [high, top, s, ite_false]
    refine measureReal_mono fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hp
    rw [e] at h1 h2 h3
    exact ⟨h1, h2, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (top_mono (by omega)) hl.le) h3⟩

theorem mass_anti (ha : 0 < a) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {n i : ℕ} (O : Ordered r (n+1)) (hi : i < n) :
    mass a l r w t (n+1) i ≤ mass a l r w t n i := by
  have h1 := first_anti (w := w) ha hl O hi
  have h2 : coin.real (secondSet a l r w (n+1) i) ≤ coin.real (secondSet a l r w n i) :=
    measureReal_mono bestSet_anti
  have h3 : coin.real (always r w (n+1) i) ≤ coin.real (always r w n i) :=
    measureReal_mono bestSet_anti
  unfold mass
  have : 0 ≤ 1 - t := by linarith
  gcongr

section congr
variable {r' w' : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, r k = r' k ∧ w k = w' k)
include h

theorem slot_congr {k : ℕ} (hk : k < n) : slot r k = slot r' k := by simp [slot, (h k hk).1]

theorem firstSet_congr {m i : ℕ} (hm : m ≤ n) (hi : i < n) :
    firstSet a l r w m i = firstSet a l r' w' m i := by
  have e0 := slot_congr h hi
  have e1 : ∀ m ≤ n, high r w m (slot r i) = high r' w' m (slot r' i) := fun m hm =>
    top_congr fun k hk => ⟨(h k (by omega)).2, by rw [slot_congr h (by omega), e0]⟩
  have e2 : rival r w m i = rival r' w' m i :=
    top_congr fun k hk => ⟨(h k (by omega)).2, by
      rw [slot_congr h (by omega), e0, (h k (by omega)).1, (h i hi).1]⟩
  simp only [firstSet, e1 m hm, e1 i hi.le, e2, (h i hi).2]

theorem busy_congr {k : ℕ} (hk : k < n) (p : ℝ) : Busy a l r w p k ↔ Busy a l r' w' p k := by
  unfold Busy
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [slot_congr h (by omega : i < n), slot_congr h hk, firstSet_congr h hk (by omega : i < n),
    (h k hk).1, (h i (by omega)).1]

theorem bestSet_congr {on on' : ℝ → ℕ → Prop} (ho : ∀ k < n, ∀ p, on p k ↔ on' p k) {i : ℕ}
    (hi : i < n) : bestSet r w on n i = bestSet r' w' on' n i := by
  ext p
  refine and_congr (ho i hi p) (and_congr ?_ ?_)
  · refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [slot_congr h (by omega : k < n), slot_congr h hi, ho k (by omega) p,
      (h k (by omega)).2, (h i hi).2]
  · refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [slot_congr h (by omega : k < n), slot_congr h hi, ho k (by omega) p,
      (h k (by omega)).2, (h i hi).2]

theorem mass_congr {t : ℝ} {i : ℕ} (hi : i < n) : mass a l r w t n i = mass a l r' w' t n i := by
  unfold mass secondSet always
  rw [firstSet_congr h le_rfl hi,
    bestSet_congr (on := fun _ _ => True) h (fun _ _ _ => Iff.rfl) hi,
    bestSet_congr h (fun k hk p => not_congr (busy_congr h hk p)) hi]

end congr

theorem Input.ordered {h : List Job} (H : Input h) : Ordered (release h) h.length := by
  constructor
  · intro i; unfold release
    rcases Nat.lt_or_ge i h.length with hi | hi
    · simpa [List.getElem?_eq_getElem hi] using (H.2 _ (List.getElem_mem hi)).1
    · simp [List.getElem?_eq_none hi]
  · intro i j hij hj
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · simpa [release, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hij.trans hj)]
        using List.pairwise_iff_getElem.1 H.1 i j (hij.trans hj) hj hij

theorem table (ha : 0 < a) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Table fun h i => mass a l (release h) (weight h) t h.length i where
  nonneg h i := by
    have : 0 ≤ 1 - t := by linarith
    unfold mass; positivity
  anti h j H i hi := by
    have O := H.ordered
    have e : mass a l (release h) (weight h) t h.length i =
        mass a l (release (h ++ [j])) (weight (h ++ [j])) t h.length i :=
      mass_congr (fun k hk => ⟨(release_append hk).symm, (weight_append hk).symm⟩) hi
    rw [List.length_append, List.length_singleton] at O ⊢
    rw [e]
    exact mass_anti ha hl ht ht' O hi
  cap h j H := by
    have O := H.ordered
    rw [List.length_append, List.length_singleton] at O ⊢
    have := mass_cap (a := a) (w := weight (h ++ [j])) hl ht ht' O
    rw [release_last] at this
    refine le_trans (le_of_eq ?_) this
    rw [Finset.range_add_one, Finset.filter_insert, release_last, ite_eq_left (by linarith),
      Finset.sum_insert (by simp), add_comm]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun i hi => ?_) fun _ _ => rfl
    rw [release_append (Finset.mem_range.1 hi)]

end
end IntervalScheduling
