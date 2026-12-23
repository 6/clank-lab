import Model

/-! A table of holding probabilities which never increase is realized by a randomized
algorithm. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section

/-- A uniform random number. -/
abbrev coin : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure coin := ⟨by simp [coin]⟩

theorem exists_part {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (h0 : 0 ≤ b)
    (hb : b ≤ coin.real S) : ∃ T ⊆ S, MeasurableSet T ∧ coin.real T = b := by
  let f : ℝ → ℝ := fun t => coin.real (S ∩ Iic t)
  have lip : ∀ s t, s ≤ t → f t ≤ f s + (t - s) := by
    intro s t hst
    have h1 : S ∩ Iic t ⊆ (S ∩ Iic s) ∪ Ioc s t := by
      rintro x ⟨hx, hxt⟩
      by_cases h : x ≤ s
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨not_le.1 h, hxt⟩
    have h2 : coin.real (Ioc s t) ≤ t - s := by
      have : coin.real (Ioc s t) ≤ volume.real (Ioc s t) :=
        ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
      simpa [Real.volume_real_Ioc_of_le hst] using this
    calc f t ≤ coin.real ((S ∩ Iic s) ∪ Ioc s t) := measureReal_mono h1
      _ ≤ f s + coin.real (Ioc s t) := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have mono : Monotone f := fun s t hst =>
    measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hst))
  have cont : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 (mono h)),
        abs_of_nonneg (sub_nonneg.2 h)]
      linarith [lip s t h]
    · rw [abs_of_nonneg (sub_nonneg.2 (mono h)), abs_of_nonneg (sub_nonneg.2 h)]
      linarith [lip t s h]
  have lo : f (-1) = 0 := by
    have : coin (S ∩ Iic (-1)) = 0 := by
      refine measure_mono_null inter_subset_right ?_
      rw [Measure.restrict_apply measurableSet_Iic]
      have : Iic (-1:ℝ) ∩ Icc 0 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨h, h', -⟩; linarith
      simp [this]
    change (coin (S ∩ Iic (-1))).toReal = 0
    rw [this]; rfl
  have hi : f 1 = coin.real S := by
    have : coin (S ∩ Iic 1) = coin S := by
      rw [Measure.restrict_apply (hS.inter measurableSet_Iic), Measure.restrict_apply hS]
      congr 1; ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]; tauto
    change (coin (S ∩ Iic 1)).toReal = (coin S).toReal
    rw [this]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) cont.continuousOn
    (show b ∈ Icc (f (-1)) (f 1) from ⟨by rw [lo]; exact h0, by rw [hi]; exact hb⟩)
  exact ⟨S ∩ Iic t, inter_subset_left, hS.inter measurableSet_Iic, ht⟩

theorem release_append {h : List Job} {j : Job} {i : ℕ} (hi : i < h.length) :
    release (h ++ [j]) i = release h i := by simp [release, List.getElem?_append_left hi]
theorem weight_append {h : List Job} {j : Job} {i : ℕ} (hi : i < h.length) :
    weight (h ++ [j]) i = weight h i := by simp [weight, List.getElem?_append_left hi]
theorem release_last (h : List Job) (j : Job) : release (h ++ [j]) h.length = j.release := by
  simp [release]
theorem weight_last (h : List Job) (j : Job) : weight (h ++ [j]) h.length = j.weight := by
  simp [weight]

theorem Input.init {h : List Job} {j : Job} (H : Input (h ++ [j])) : Input h :=
  ⟨(List.pairwise_append.1 H.1).1, fun a ha => H.2 a (by simp [ha])⟩

/-- `M h i` is the probability that job `i` is running or has been completed after the
last job of `h` was released. -/
structure Table (M : List Job → ℕ → ℝ) : Prop where
  nonneg : ∀ h i, 0 ≤ M h i
  anti : ∀ h j, Input (h ++ [j]) → ∀ i < h.length, M (h ++ [j]) i ≤ M h i
  cap : ∀ h j, Input (h ++ [j]) →
    (∑ i ∈ (Finset.range h.length).filter (fun i => j.release < release h i + 1),
      M (h ++ [j]) i) + M (h ++ [j]) h.length ≤ 1

variable {M : List Job → ℕ → ℝ}

def Good (M : List Job → ℕ → ℝ) (h : List Job) (S : ℕ → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (S i)) ∧ (Input h → ∀ i < h.length, coin.real (S i) = M h i)

def Next (h : List Job) (j : Job) (S S' : ℕ → Set ℝ) : Prop :=
  Input (h ++ [j]) → (∀ i < h.length, S' i ⊆ S i) ∧
    ∀ i < h.length, j.release < release h i + 1 → Disjoint (S' i) (S' h.length)

theorem next_exists (T : Table M) (h : List Job) (j : Job) (S : ℕ → Set ℝ) (G : Good M h S) :
    ∃ S', Good M (h ++ [j]) S' ∧ Next h j S S' := by
  classical
  by_cases H : Input (h ++ [j])
  swap
  · exact ⟨fun _ => ∅, ⟨fun _ => .empty, fun h => absurd h H⟩, fun h => absurd h H⟩
  have old : ∀ i, ∃ A ⊆ S i, MeasurableSet A ∧ (i < h.length → coin.real A = M (h ++ [j]) i) := by
    intro i
    by_cases hi : i < h.length
    · obtain ⟨A, h1, h2, h3⟩ := exists_part (G.1 i) (T.nonneg (h ++ [j]) i)
        ((T.anti h j H i hi).trans_eq (G.2 H.init i hi).symm)
      exact ⟨A, h1, h2, fun _ => h3⟩
    · exact ⟨∅, empty_subset _, .empty, fun h => absurd h hi⟩
  choose A sub meas mass using old
  let F := (Finset.range h.length).filter (fun i => j.release < release h i + 1)
  let U : Set ℝ := ⋃ i ∈ F, A i
  have hU : MeasurableSet U := Finset.measurableSet_biUnion F fun i _ => meas i
  have hm : coin.real U ≤ ∑ i ∈ F, M (h ++ [j]) i := by
    refine (measureReal_biUnion_finset_le F A).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (mass i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)).le
  obtain ⟨B, hB, hBm, hBv⟩ := exists_part hU.compl (T.nonneg (h ++ [j]) h.length) (by
    rw [probReal_compl_eq_one_sub hU]; linarith [T.cap h j H])
  refine ⟨fun i => if i < h.length then A i else B, ⟨fun i => ?_, fun _ i hi => ?_⟩, fun _ => ⟨fun i hi => ?_, fun i hi hl => ?_⟩⟩
  · dsimp only; split_ifs <;> simp [meas, hBm]
  · dsimp only; split_ifs with hi'
    · exact mass i hi'
    · have : i = h.length := by simp at hi; omega
      rw [this, hBv]
  · simp only [hi, ite_true]; exact sub i
  · simp only [hi, ite_true, lt_irrefl, ite_false]
    refine Set.disjoint_left.2 fun x hx hxB => hB hxB ?_
    exact mem_biUnion (show i ∈ (F : Set ℕ) by simp [F, hi, hl]) hx

/-- The sets on which each job is held, by recursion on the reversed history. -/
def heldRev (T : Table M) : (t : List Job) → {S : ℕ → Set ℝ // Good M t.reverse S}
  | [] => ⟨fun _ => ∅, fun _ => .empty, fun _ i hi => by simp at hi⟩
  | j :: t =>
    let e := next_exists T t.reverse j _ (heldRev T t).2
    ⟨e.choose, by rw [List.reverse_cons]; exact e.choose_spec.1⟩

def held (T : Table M) (h : List Job) : ℕ → Set ℝ := (heldRev T h.reverse).1

theorem held_good (T : Table M) (h : List Job) : Good M h (held T h) := by
  have key : ∀ t h, t.reverse = h → Good M h (heldRev T t).1 := by
    rintro t _ rfl; exact (heldRev T t).2
  exact key _ _ h.reverse_reverse

theorem held_next (T : Table M) (h : List Job) (j : Job) :
    Next h j (held T h) (held T (h ++ [j])) := by
  have key : ∀ t h, t.reverse = h → Next h j (heldRev T t).1 (heldRev T (j :: t)).1 := by
    rintro t _ rfl
    exact (next_exists T t.reverse j _ (heldRev T t).2).choose_spec.2
  unfold held
  rw [List.reverse_append]
  exact key _ _ h.reverse_reverse

/-- The algorithm with random number `x`. -/
def run (T : Table M) (x : ℝ) : Algorithm := fun h => x ∈ held T h (h.length - 1)

theorem completes_append {A : Algorithm} {h : List Job} {j : Job} {i : ℕ} (hi : i < h.length) :
    Completes A (h ++ [j]) i ↔
      Completes A h i ∧ (j.release < release h i + 1 → ¬ A (h ++ [j])) := by
  have tk : ∀ k < h.length, (h ++ [j]).take (k+1) = h.take (k+1) := fun k hk =>
    List.take_append_of_le_length hk
  constructor
  · rintro ⟨-, h2, h3⟩
    rw [tk i hi] at h2
    refine ⟨⟨hi, h2, fun k hk hik hr => ?_⟩, fun hr => ?_⟩
    · have := h3 k (by simp; omega) hik (by rwa [release_append hk, release_append hi])
      rwa [tk k hk] at this
    · have := h3 h.length (by simp) hi (by rwa [release_last, release_append hi])
      rwa [List.take_of_length_le (by simp)] at this
  · rintro ⟨⟨-, h2, h3⟩, h4⟩
    refine ⟨by simp; omega, by rwa [tk i hi], fun k hk hik hr => ?_⟩
    rw [release_append hi] at hr
    rcases Nat.lt_or_ge k h.length with hk' | hk'
    · rw [tk k hk']; exact h3 k hk' hik (by rwa [release_append hk'] at hr)
    · have : k = h.length := by simp at hk; omega
      subst this
      rw [List.take_of_length_le (by simp)]
      exact h4 (by rwa [release_last] at hr)

theorem completes_last {A : Algorithm} {h : List Job} {j : Job} :
    Completes A (h ++ [j]) h.length ↔ A (h ++ [j]) := by
  unfold Completes
  rw [List.take_of_length_le (by simp)]
  refine ⟨fun H => H.2.1, fun H => ⟨by simp, H, fun k hk hk' => ?_⟩⟩
  simp at hk; omega

theorem held_completes (T : Table M) (h : List Job) : Input h → ∀ i < h.length,
    ∀ x ∈ held T h i, Completes (run T x) h i := by
  induction h using List.reverseRecOn with
  | nil => intro _ i hi; simp at hi
  | append_singleton h j ih =>
    intro H i hi x hx
    have N := held_next T h j H
    have start : run T x (h ++ [j]) ↔ x ∈ held T (h ++ [j]) h.length := by simp [run]
    rcases Nat.lt_or_ge i h.length with hi' | hi'
    · rw [completes_append hi']
      refine ⟨ih H.init i hi' x (N.1 i hi' hx), fun hr hs => ?_⟩
      exact Set.disjoint_left.1 (N.2 i hi' hr) hx (start.1 hs)
    · have : i = h.length := by simp at hi; omega
      subst this
      exact completes_last.2 (start.2 hx)

theorem measurable_completes {Ω : Type} [MeasurableSpace Ω] {A : Ω → Algorithm}
    (hA : ∀ h, MeasurableSet {ω | A ω h}) (h : List Job) (i : ℕ) :
    MeasurableSet {ω | Completes (A ω) h i} := by
  unfold Completes
  have : ∀ j, MeasurableSet {ω | j < h.length → i < j → release h j < release h i + 1 →
      ¬ A ω (h.take (j+1))} := by
    intro j
    by_cases c : j < h.length ∧ i < j ∧ release h j < release h i + 1
    · have e : {ω | j < h.length → i < j → release h j < release h i + 1 →
          ¬ A ω (h.take (j+1))} = {ω | A ω (h.take (j+1))}ᶜ := by
        ext ω; exact ⟨fun H => H c.1 c.2.1 c.2.2, fun H _ _ _ => H⟩
      rw [e]; exact (hA _).compl
    · have : {ω | j < h.length → i < j → release h j < release h i + 1 →
          ¬ A ω (h.take (j+1))} = univ := by
        ext ω; exact ⟨fun _ => trivial, fun _ a b d => absurd ⟨a, b, d⟩ c⟩
      rw [this]; exact .univ
  refine (MeasurableSet.const _).inter ((hA _).inter ?_)
  have e : {ω | ∀ j < h.length, i < j → release h j < release h i + 1 →
      ¬ A ω (h.take (j+1))} = ⋂ j, {ω | j < h.length → i < j →
        release h j < release h i + 1 → ¬ A ω (h.take (j+1))} := by
    ext ω; simp only [mem_iInter]; exact Iff.rfl
  exact (congrArg MeasurableSet e).mpr (MeasurableSet.iInter this)

theorem integral_value {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Algorithm} (hA : ∀ h, MeasurableSet {ω | A ω h}) (h : List Job) :
    ∫ ω, value (A ω) h ∂μ =
      ∑ i ∈ Finset.range h.length, weight h i * μ.real {ω | Completes (A ω) h i} := by
  classical
  have e : ∀ i, (fun ω => if Completes (A ω) h i then weight h i else 0) =
      {ω | Completes (A ω) h i}.indicator (fun _ => weight h i) := by
    intro i; ext ω; simp [indicator]
  have hm := measurable_completes hA h
  unfold value
  have : ∀ ω, (∑ i ∈ Finset.range h.length,
      @ite ℝ (Completes (A ω) h i) (Classical.propDecidable _) (weight h i) 0) =
      ∑ i ∈ Finset.range h.length,
        {ω | Completes (A ω) h i}.indicator (fun _ => weight h i) ω := by
    intro ω; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [indicator, mem_ofPred_eq]
  simp_rw [this]
  rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hm i), smul_eq_mul, mul_comm]

theorem Input.weight_nonneg {h : List Job} (H : Input h) (i : ℕ) : 0 ≤ weight h i := by
  unfold weight
  rcases Nat.lt_or_ge i h.length with hi | hi
  · simpa [List.getElem?_eq_getElem hi] using (H.2 _ (List.getElem_mem hi)).2
  · simp [List.getElem?_eq_none hi]

/-- A table that covers every schedule up to the factor `c` gives a competitive algorithm. -/
theorem competitive_of_table (T : Table M) {c : ℝ} (hc : 0 ≤ c)
    (cover : ∀ h, Input h → ∀ I, Schedule h I →
      ∑ i ∈ I, weight h i ≤ c * ∑ i ∈ Finset.range h.length, weight h i * M h i) :
    Competitive Input c := by
  have hA : ∀ h, MeasurableSet {x | run T x h} := fun h => (held_good T h).1 _
  refine ⟨ℝ, inferInstance, coin, run T, inferInstance, hA, fun h H I hI => ?_⟩
  refine (cover h H I hI).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [integral_value hA]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg i)
  rw [← (held_good T h).2 H i (Finset.mem_range.1 hi)]
  exact measureReal_mono fun x hx => held_completes T h H i (Finset.mem_range.1 hi) x hx

end
end IntervalScheduling
