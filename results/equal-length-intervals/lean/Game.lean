import Total

/-! What every competitive algorithm satisfies: the scaled completion probabilities. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

/-- The first `n` jobs with releases `r` and weights `w`. -/
def pre (r w : ℕ → ℝ) (n : ℕ) : List Job := (List.range n).map fun i => ⟨r i, w i⟩

/-- `M r w n i` is `c` times the probability that job `i` is completed if the input
consists of the first `n` jobs. -/
abbrev Masses := (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℕ → ℝ

/-- The jobs `i < n` have distinct release times and are in order of release. -/
structure Strict (r : ℕ → ℝ) (n : ℕ) : Prop where
  nonneg : ∀ i, 0 ≤ r i
  strict : ∀ i j, i < j → j < n → r i < r j

theorem Strict.mono {r : ℕ → ℝ} {n : ℕ} (O : Strict r n) (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    r i ≤ r j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (O.strict i j h hj).le

structure Game (c : ℝ) (M : Masses) : Prop where
  congr : ∀ {r w r' w' n}, (∀ k < n, r k = r' k ∧ w k = w' k) → M r w n = M r' w' n
  nonneg : ∀ r w n i, 0 ≤ M r w n i
  frozen : ∀ {r w n n' i}, i < n → n ≤ n' → (∀ j, n ≤ j → j < n' → r i + 1 ≤ r j) →
    M r w n' i = M r w n i
  anti : ∀ {r w n n' i}, i < n → n ≤ n' → M r w n' i ≤ M r w n i
  cap : ∀ {r w n} (S : Finset ℕ), (∀ i ∈ S, i < n) → (∀ i ∈ S, ∀ j < n, r j < r i + 1) →
    ∑ i ∈ S, M r w n i ≤ c
  cover : ∀ {r w n}, Strict r n → (∀ i, 0 ≤ w i) → ∀ I : Finset ℕ, (∀ i ∈ I, i < n) →
    (∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j) →
      ∑ i ∈ I, w i ≤ ∑ i ∈ Finset.range n, w i * M r w n i

theorem pre_take {r w : ℕ → ℝ} {n k : ℕ} (h : k ≤ n) : (pre r w n).take k = pre r w k := by
  simp [pre, ← List.map_take, List.take_range, h]

theorem pre_length {r w : ℕ → ℝ} {n : ℕ} : (pre r w n).length = n := by simp [pre]

theorem pre_release {r w : ℕ → ℝ} {n i : ℕ} (h : i < n) : release (pre r w n) i = r i := by
  simp [release, pre, h]

theorem pre_weight {r w : ℕ → ℝ} {n i : ℕ} (h : i < n) : weight (pre r w n) i = w i := by
  simp [weight, pre, h]

theorem pre_input {r w : ℕ → ℝ} {n : ℕ} (O : Strict r n) (hw : ∀ i, 0 ≤ w i) :
    Distinct (pre r w n) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  rotate_left 2
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [pre_length] at hi hj
    simpa [pre] using O.strict i j hij hj
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [pre_length] at hi hj
    simpa [pre] using O.mono i j hij.le hj
  · intro a ha
    simp only [pre, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact ⟨O.nonneg i, hw i⟩

theorem completes_pre {A : Algorithm} {r w : ℕ → ℝ} {n i : ℕ} :
    Completes A (pre r w n) i ↔ i < n ∧ A (pre r w (i+1)) ∧
      ∀ j < n, i < j → r j < r i + 1 → ¬ A (pre r w (j+1)) := by
  unfold Completes
  rw [pre_length]
  refine and_congr_right fun hi => ?_
  rw [pre_take hi]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [pre_take hj, pre_release hi, pre_release hj]

theorem Competitive.pos {c : ℝ} (h : Competitive Distinct c) : 0 < c := by
  obtain ⟨Ω, _, μ, A, hμ, hA, H⟩ := h
  have O : Strict (fun _ => (0:ℝ)) 1 := ⟨fun _ => le_rfl, fun _ _ _ _ => by omega⟩
  have k := H (pre (fun _ => 0) (fun _ => 1) 1) (pre_input O fun _ => zero_le_one) {0}
    ⟨by simp [pre_length], by simp⟩
  rw [Finset.sum_singleton, pre_weight one_pos, integral_value hA] at k
  have : 0 ≤ ∑ i ∈ Finset.range (pre (fun _ => (0:ℝ)) (fun _ => 1) 1).length,
      weight (pre (fun _ => 0) (fun _ => 1) 1) i *
        μ.real {ω | Completes (A ω) (pre (fun _ => 0) (fun _ => 1) 1) i} :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      ((pre_input O fun _ => zero_le_one).1.weight_nonneg i) measureReal_nonneg
  by_contra! hc
  nlinarith

theorem Competitive.game {c : ℝ} (h : Competitive Distinct c) : ∃ M, Game c M := by
  have hc := h.pos
  obtain ⟨Ω, _, μ, A, hμ, hA, H⟩ := h
  refine ⟨fun r w n i => c * μ.real {ω | Completes (A ω) (pre r w n) i}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r w r' w' n h
    have : pre r w n = pre r' w' n := by
      unfold pre
      refine List.map_congr_left fun k hk => ?_
      rw [(h k (List.mem_range.1 hk)).1, (h k (List.mem_range.1 hk)).2]
    simp only [this]
  · intro r w n i; positivity
  · intro r w n n' i hi hn hf
    have : ∀ ω, Completes (A ω) (pre r w n') i ↔ Completes (A ω) (pre r w n) i := by
      intro ω
      rw [completes_pre, completes_pre]
      refine ⟨fun ⟨_, h1, h2⟩ => ⟨hi, h1, fun j hj => h2 j (by omega)⟩,
        fun ⟨_, h1, h2⟩ => ⟨by omega, h1, fun j hj hij hr => ?_⟩⟩
      rcases Nat.lt_or_ge j n with c | c
      · exact h2 j c hij hr
      · exact absurd (hf j c hj) (not_le.2 hr)
    simp only [this]
  · intro r w n n' i hi hn
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω h => ?_) hc.le
    obtain ⟨-, h1, h2⟩ := completes_pre.1 h
    exact completes_pre.2 ⟨hi, h1, fun j hj => h2 j (by omega)⟩
  · intro r w n S hS hr
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans_eq (mul_one c)
    rw [← measureReal_biUnion_finset]
    · exact measureReal_le_one
    · intro i hi j hj hij
      refine Set.disjoint_left.2 fun ω h h' => ?_
      have h := completes_pre.1 h
      have h' := completes_pre.1 h'
      rcases Nat.lt_or_gt_of_ne hij with c | c
      · exact h.2.2 j h'.1 c (hr i hi j h'.1) h'.2.1
      · exact h'.2.2 i h.1 c (hr j hj i h.1) h.2.1
    · exact fun i _ => measurable_completes hA _ i
  · intro r w n O hw I hI hd
    have k := H _ (pre_input O hw) I ⟨fun i hi => by rw [pre_length]; exact hI i hi,
      fun i hi j hj hij => by
        rw [pre_release (hI i hi), pre_release (hI j hj)]; exact hd i hi j hj hij⟩
    rw [integral_value hA, pre_length, Finset.mul_sum] at k
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_)
      (k.trans_eq (Finset.sum_congr rfl fun i hi => ?_))
    · rw [pre_weight (hI i hi)]
    · rw [pre_weight (Finset.mem_range.1 hi)]; ring

/-- Weight completed by time `τ`, scaled by `c`. -/
def done (M : Masses) (r w : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i => r i + 1 ≤ τ), w i * M r w n i

/-- At time `τ`, with every job still running of weight at most `x`, the completed value
is short of a schedule of finished jobs by at most `s x`. -/
def Short (M : Masses) (s : ℝ) : Prop :=
  ∀ {r w : ℕ → ℝ} {n : ℕ}, Strict r n → (∀ i, 0 ≤ w i) → ∀ {τ : ℝ}, 0 ≤ τ →
    (∀ i < n, r i ≤ τ) → ∀ I : Finset ℕ, (∀ i ∈ I, i < n ∧ r i + 1 ≤ τ) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j) →
        ∀ {x : ℝ}, 0 ≤ x → (∀ i < n, τ < r i + 1 → w i ≤ x) →
          ∑ i ∈ I, w i - done M r w n τ ≤ s * x

theorem done_add (M : Masses) (r w : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    done M r w n τ + ∑ i ∈ (Finset.range n).filter (fun i => τ < r i + 1), w i * M r w n i =
      ∑ i ∈ Finset.range n, w i * M r w n i := by
  unfold done
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => r i + 1 ≤ τ)]
  simp only [not_le]

variable {c : ℝ} {M : Masses}

theorem Game.short (G : Game c M) : Short M c := by
  intro r w n O hw τ h0 hτ I hI hd x hx hl
  have k := G.cover O hw I (fun i hi => (hI i hi).1) hd
  rw [← done_add M r w n τ] at k
  have mem : ∀ i ∈ (Finset.range n).filter (fun i => τ < r i + 1), i < n ∧ τ < r i + 1 :=
    fun i hi => by simpa using hi
  have a1 : ∑ i ∈ (Finset.range n).filter (fun i => τ < r i + 1), w i * M r w n i ≤
      x * ∑ i ∈ (Finset.range n).filter (fun i => τ < r i + 1), M r w n i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hl i (mem i hi).1 (mem i hi).2) (G.nonneg r w n i)
  have a2 := G.cap (r := r) (w := w) (n := n) _ (fun i hi => (mem i hi).1)
    fun i hi j hj => (hτ j hj).trans_lt (mem i hi).2
  nlinarith [mul_le_mul_of_nonneg_left a2 hx]

theorem Short.nonneg {s : ℝ} (h : Short M s) : 0 ≤ s := by
  have := @h (fun _ => 0) (fun _ => 0) 0 ⟨fun _ => le_rfl, fun _ _ _ _ => by omega⟩
    (fun _ => le_rfl) 0 le_rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) ∅ (by simp) (by simp)
    1 zero_le_one (fun i hi => absurd hi (Nat.not_lt_zero i))
  simpa [done] using this

/-- There is a least `s`. -/
theorem Game.least (G : Game c M) : ∃ s, Short M s ∧ ∀ s' < s, ¬ Short M s' := by
  let S := {s | Short M s}
  have ne : S.Nonempty := ⟨c, G.short⟩
  have bd : BddBelow S := ⟨0, fun s hs => Short.nonneg hs⟩
  refine ⟨sInf S, ?_, fun s' h h' => absurd (csInf_le bd h') (not_le.2 h)⟩
  intro r w n O hw τ h0 hτ I hI hd x hx hl
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hx1 : 0 < x + 1 := by linarith
  obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + ε/(x+1) by linarith [div_pos hε hx1])
  have k := @hs r w n O hw τ h0 hτ I hI hd x hx hl
  have : ε/(x+1) * x ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hx1]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hlt.le hx]

/-- Weights in other units. -/
def scale (u : ℝ) (M : Masses) : Masses := fun r w => M r fun i => u * w i

theorem Game.scale (G : Game c M) {u : ℝ} (hu : 0 < u) : Game c (scale u M) where
  congr h := G.congr fun k hk => ⟨(h k hk).1, by rw [(h k hk).2]⟩
  nonneg r w n i := G.nonneg _ _ _ _
  frozen hi hn h := G.frozen hi hn h
  anti hi hn := G.anti hi hn
  cap S hS h := G.cap S hS h
  cover O hw I hI hd := by
    have := G.cover O (fun i => mul_nonneg hu.le (hw i)) I hI hd
    simp only [mul_assoc, ← Finset.mul_sum] at this
    exact le_of_mul_le_mul_left this hu

theorem done_scale (u : ℝ) (r w : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    done M r (fun i => u * w i) n τ = u * done (scale u M) r w n τ := by
  simp only [done, scale, mul_assoc, ← Finset.mul_sum]

theorem Short.scale {s : ℝ} (h : Short M s) {u : ℝ} (hu : 0 < u) : Short (scale u M) s := by
  intro r w n O hw τ h0 hτ I hI hd x hx hl
  have := h O (fun i => mul_nonneg hu.le (hw i)) h0 hτ I hI hd (mul_nonneg hu.le hx)
    fun i hi hr => mul_le_mul_of_nonneg_left (hl i hi hr) hu.le
  rw [done_scale, ← Finset.mul_sum, ← mul_sub, mul_left_comm] at this
  exact le_of_mul_le_mul_left this hu

/-- A moment at which the shortfall is within `e` of the least `s`, with the running jobs
of weight at most `m`. -/
theorem near {s : ℝ} (G : Game c M) (h : Short M s) (hs : ∀ s' < s, ¬ Short M s') {e m : ℝ}
    (he : 0 < e) (hm : 0 < m) :
    ∃ M', Game c M' ∧ Short M' s ∧ ∃ (r w : ℕ → ℝ) (n : ℕ) (τ : ℝ) (I : Finset ℕ),
      Strict r n ∧ (∀ i, 0 ≤ w i) ∧ 0 ≤ τ ∧ (∀ i < n, r i ≤ τ) ∧
      (∀ i ∈ I, i < n ∧ r i + 1 ≤ τ) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j) ∧ (∀ i < n, τ < r i + 1 → w i ≤ m) ∧
      (s - e) * m ≤ ∑ i ∈ I, w i - done M' r w n τ := by
  have := hs (s - e) (by linarith)
  unfold Short at this
  push Not at this
  obtain ⟨r, w, n, O, hw, τ, h0, hτ, I, hI, hd, x, hx, hl, hlt⟩ := this
  have k := h O hw h0 hτ I hI hd hx hl
  have hx0 : 0 < x := by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0] at k hlt; linarith
    · exact h0
  have hu : 0 < x / m := div_pos hx0 hm
  have hw' : (fun i => x / m * (w i / (x / m))) = w := by
    funext i; field_simp
  refine ⟨scale (x/m) M, G.scale hu, h.scale hu, r, fun i => w i / (x/m), n, τ, I, O,
    fun i => div_nonneg (hw i) hu.le, h0, hτ, hI, hd, fun i hi hr => ?_, ?_⟩
  · rw [div_le_iff₀ hu]
    have := hl i hi hr
    field_simp; linarith
  · have d := done_scale (M := M) (x/m) r (fun i => w i / (x/m)) n τ
    rw [hw'] at d
    rw [d] at hlt
    have : ∑ i ∈ I, w i = x/m * ∑ i ∈ I, w i / (x/m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, ← mul_sub] at hlt
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ hlt.le) hu
    field_simp

end
end IntervalScheduling
