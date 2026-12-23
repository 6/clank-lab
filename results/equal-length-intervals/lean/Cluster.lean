import Area

/-! Tests of an algorithm at one input, and the first cluster of the adversary. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

variable {c s : ℝ} {M : Masses} {r w : ℕ → ℝ} {n : ℕ}

/-- Jobs of the first `n` that end after `τ`. -/
def live (r : ℕ → ℝ) (n : ℕ) (τ : ℝ) : Finset ℕ :=
  (Finset.range n).filter fun i => τ < r i + 1

theorem mem_live {τ : ℝ} {i : ℕ} : i ∈ live r n τ ↔ i < n ∧ τ < r i + 1 := by simp [live]

theorem done_ext (G : Game c M) {r' w' : ℕ → ℝ} {n' : ℕ} {τ : ℝ} (hn : n ≤ n')
    (h : ∀ k < n, r k = r' k ∧ w k = w' k) (late : ∀ j, n ≤ j → j < n' → τ ≤ r' j) :
    done M r' w' n' τ = done M r w n τ := by
  unfold done
  have e : (Finset.range n').filter (fun i => r' i + 1 ≤ τ) =
      (Finset.range n).filter (fun i => r i + 1 ≤ τ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge i n with c | c
      · exact ⟨c, by rw [(h i c).1]; exact h2⟩
      · linarith [late i c h1]
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by rw [← (h i h1).1]; exact h2⟩
  rw [e]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  rw [G.congr h, G.frozen hi.1 hn fun j h1 h2 => by
    rw [← (h i hi.1).1]; exact hi.2.trans (late j h1 h2), (h i hi.1).2]

theorem Game.done_congr (G : Game c M) {r' w' : ℕ → ℝ} {τ : ℝ}
    (h : ∀ k < n, r k = r' k ∧ w k = w' k) : done M r w n τ = done M r' w' n τ :=
  (done_ext G le_rfl h fun _ h1 h2 => absurd h2 (not_lt.2 h1)).symm

/-- Completed value at the end of job `k`, from that at time `τ`. -/
theorem done_le (G : Game c M) (hw : ∀ i, 0 ≤ w i) {τ z : ℝ} {k : ℕ}
    (hz : ∀ i < n, τ < r i + 1 → r i ≤ r k → w i ≤ z) :
    done M r w n (r k + 1) ≤ done M r w n τ + below (live r n τ) w (M r w n) z := by
  have nn : ∀ i, 0 ≤ w i * M r w n i := fun i => mul_nonneg (hw i) (G.nonneg _ _ _ _)
  unfold done below
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.range n).filter fun i => r i + 1 ≤ r k + 1) (fun i => r i + 1 ≤ τ)]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => nn i
    simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => nn i
    simp only [Finset.mem_filter, Finset.mem_range, not_le] at hi
    exact Finset.mem_filter.2 ⟨mem_live.2 ⟨hi.1.1, hi.2⟩,
      hz i hi.1.1 hi.2 (by linarith [hi.1.2])⟩

theorem insert_schedule (O : Strict r n) {I : Finset ℕ} {k : ℕ} (_hk : k < n)
    (hI : ∀ i ∈ I, i < n ∧ r i + 1 ≤ r k) (hd : ∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j) :
    k ∉ I ∧ ∀ i ∈ insert k I, ∀ j ∈ insert k I, i < j → r i + 1 ≤ r j := by
  refine ⟨fun h => by linarith [(hI k h).2], fun i hi j hj hij => ?_⟩
  rcases Finset.mem_insert.1 hi with hi' | hi' <;> rcases Finset.mem_insert.1 hj with hj' | hj'
  · omega
  · have := O.mono i j hij.le (hI j hj').1
    rw [hi'] at this; linarith [(hI j hj').2]
  · rw [hj']; exact (hI i hi').2
  · exact hd i hi' j hj' hij

/-- The shortfall test at the end of job `k`. -/
theorem cut (G : Game c M) (h : Short M s) (O : Strict r n) (hw : ∀ i, 0 ≤ w i) {τ x z : ℝ}
    {I : Finset ℕ} {k : ℕ} (hk : k < n) (hr : ∀ i < n, r i ≤ r k + 1)
    (hI : ∀ i ∈ I, i < n ∧ r i + 1 ≤ r k) (hd : ∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j)
    (hx : 0 ≤ x) (hl : ∀ i < n, r k < r i → w i ≤ x)
    (hz : ∀ i < n, τ < r i + 1 → r i ≤ r k → w i ≤ z) :
    ∑ i ∈ I, w i + w k - done M r w n τ - s * x ≤ below (live r n τ) w (M r w n) z := by
  obtain ⟨h1, h2⟩ := insert_schedule O hk hI hd
  have k1 := h O hw (τ := r k + 1) (by linarith [O.nonneg k]) hr (insert k I) (fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨hk, le_rfl⟩
    · exact ⟨(hI i hi).1, by linarith [(hI i hi).2]⟩) h2 hx
    fun i hi hc => hl i hi (by linarith)
  rw [Finset.sum_insert h1] at k1
  linarith [done_le G hw hz]

/-- The stopping test after the last release. -/
theorem stop (G : Game c M) (O : Strict r n) (hw : ∀ i, 0 ≤ w i) {τ : ℝ}
    {I : Finset ℕ} {k : ℕ} (hk : k < n) (hI : ∀ i ∈ I, i < n ∧ r i + 1 ≤ r k)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j) :
    ∑ i ∈ I, w i + w k - done M r w n τ ≤ ∑ i ∈ live r n τ, w i * M r w n i := by
  obtain ⟨h1, h2⟩ := insert_schedule O hk hI hd
  have k1 := G.cover O hw (insert k I) (fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hk
    · exact (hI i hi).1) h2
  rw [Finset.sum_insert h1, ← done_add M r w n τ] at k1
  unfold live; linarith

/-- Release times after `τ`, increasing, before `τ + δ`. -/
def after (τ δ : ℝ) (j : ℕ) : ℝ := τ + δ * (1 - 1/((j:ℝ)+2))

theorem after_mem {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) : τ < after τ δ j ∧ after τ δ j < τ + δ := by
  have h1 : 0 < 1/((j:ℝ)+2) := by positivity
  have h2 : 1/((j:ℝ)+2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold after
  constructor <;> nlinarith

theorem after_strict {τ δ : ℝ} (hδ : 0 < δ) : StrictMono (after τ δ) := by
  intro i j h
  have : 1/((j:ℝ)+2) < 1/((i:ℝ)+2) :=
    one_div_lt_one_div_of_lt (by positivity) (by have : (i:ℝ) < j := by exact_mod_cast h
                                                 linarith)
  unfold after
  nlinarith

theorem room (r : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i < n, τ < r i + 1 → τ + δ ≤ r i + 1 := by
  induction n with
  | zero => exact ⟨1, one_pos, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨δ, h1, h2, h3⟩ := ih
    by_cases hc : τ < r n + 1
    · refine ⟨min δ (r n + 1 - τ), lt_min h1 (by linarith), (min_le_left _ _).trans h2,
        fun i hi hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · linarith [h3 i c hr, min_le_left δ (r n + 1 - τ)]
      · linarith [min_le_right δ (r i + 1 - τ)]
    · refine ⟨δ, h1, h2, fun i hi hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · exact h3 i c hr
      · exact absurd hr hc

/-- Release more jobs just after `τ`, before any running job ends. -/
theorem extend (O : Strict r n) (hw : ∀ i, 0 ≤ w i) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : ∀ i < n, r i ≤ τ)
    {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) : ∃ r' w' : ℕ → ℝ, (∀ K, Strict r' K) ∧
      (∀ i, 0 ≤ w' i) ∧ (∀ i < n, r i = r' i ∧ w i = w' i) ∧
      (∀ j, τ < r' (n+j) ∧ r' (n+j) < τ + 1) ∧ (∀ i j, i < j → r' (n+i) < r' (n+j)) ∧
      (∀ i < n, τ < r' i + 1 → ∀ j, r' (n+j) < r' i + 1) ∧ ∀ j, w' (n+j) = f j := by
  obtain ⟨δ, h1, h2, h3⟩ := room r n τ
  let r' : ℕ → ℝ := fun i => if i < n then r i else after τ δ (i-n)
  let w' : ℕ → ℝ := fun i => if i < n then w i else f (i-n)
  have e1 : ∀ i < n, r' i = r i := fun i hi => by simp [r', hi]
  have e2 : ∀ j, r' (n+j) = after τ δ j := fun j => by simp [r']
  have e3 : ∀ i, n ≤ i → r' i = after τ δ (i-n) := fun i hi => by simp [r', not_lt.2 hi]
  refine ⟨r', w', fun K => ⟨fun i => ?_, fun i j hij hj => ?_⟩, fun i => ?_,
    fun i hi => ⟨(e1 i hi).symm, by simp [w', hi]⟩, fun j => ?_, fun i j hij => ?_,
    fun i hi hr j => ?_, fun j => by simp [w']⟩
  · rcases Nat.lt_or_ge i n with c | c
    · rw [e1 i c]; exact O.nonneg i
    · rw [e3 i c]; linarith [(after_mem (τ := τ) h1 (i-n)).1]
  · rcases Nat.lt_or_ge j n with c | c
    · rw [e1 i (by omega), e1 j c]; exact O.strict i j hij c
    · rcases Nat.lt_or_ge i n with c' | c'
      · rw [e1 i c', e3 j c]; linarith [hτ i c', (after_mem (τ := τ) h1 (j-n)).1]
      · rw [e3 i c', e3 j c]; exact after_strict h1 (by omega)
  · dsimp only [w']; split_ifs
    · exact hw i
    · exact hf _
  · rw [e2]; have := after_mem (τ := τ) h1 j; exact ⟨this.1, by linarith⟩
  · rw [e2, e2]; exact after_strict h1 hij
  · rw [e1 i hi] at hr ⊢
    rw [e2]; linarith [h3 i hi hr, (after_mem (τ := τ) h1 j).2]

/-- A mesh of weights from `p` to `q`. -/
def grid (p q : ℝ) (N j : ℕ) : ℝ := p + (q - p) * j / N

theorem grid_mono {p q : ℝ} (h : p ≤ q) (N : ℕ) : Monotone (grid p q N) := by
  intro i j hij
  have : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold grid
  have : 0 ≤ q - p := by linarith
  gcongr

theorem grid_top {p q : ℝ} {N : ℕ} (hN : 0 < N) : grid p q N N = q := by
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold grid; field_simp; ring

theorem grid_find {p q : ℝ} (h : p < q) (hq : q - p ≤ 1) {N : ℕ} (hN : (10:ℝ)^9 ≤ N) {z : ℝ}
    (h1 : p ≤ z) (h2 : z < q) : ∃ j < N, grid p q N j ≤ z ∧ z - 1/10^9 ≤ grid p q N j := by
  have N0 : (0:ℝ) < N := by linarith [show (0:ℝ) < 10^9 by norm_num]
  have d : 0 < q - p := by linarith
  have a0 : 0 ≤ (z - p) * N / (q - p) := by
    have : 0 ≤ z - p := by linarith
    positivity
  have f1 := Nat.floor_le a0
  have f2 := Nat.lt_floor_add_one ((z - p) * N / (q - p))
  rw [le_div_iff₀ d] at f1
  rw [div_lt_iff₀ d] at f2
  refine ⟨⌊(z - p) * N / (q - p)⌋₊, ?_, ?_, ?_⟩
  · have : (⌊(z - p) * N / (q - p)⌋₊ : ℝ) < N := by
      by_contra! hc
      nlinarith [mul_le_mul_of_nonneg_right hc d.le]
    exact_mod_cast this
  · unfold grid
    have : (q - p) * (⌊(z - p) * N / (q - p)⌋₊:ℝ) / N ≤ z - p := by
      rw [div_le_iff₀ N0]; linarith
    linarith
  · unfold grid
    have : z - p - 1/10^9 ≤ (q - p) * (⌊(z - p) * N / (q - p)⌋₊:ℝ) / N := by
      rw [le_div_iff₀ N0]
      have : 1 ≤ 1/10^9 * (N:ℝ) := by
        have := mul_le_mul_of_nonneg_left hN (show (0:ℝ) ≤ 1/10^9 by positivity)
        norm_num at this ⊢; linarith
      nlinarith
    linarith

/-- All jobs of `live` run together, so they use at most `c`. -/
theorem use_le (G : Game c M) {τ B m : ℝ} (hw : ∀ i, 0 ≤ w i) (hm : 0 < m) (hB : m ≤ B)
    (ht : ∀ i < n, τ < r i + 1 → ∀ j < n, r j < r i + 1) (hW : ∀ i < n, τ < r i + 1 → w i ≤ B) :
    (∑ i ∈ live r n τ, w i * M r w n i) / B +
      ∫ z in m..B, below (live r n τ) w (M r w n) z * (z^2)⁻¹ ≤ c :=
  (area hm hB (G.nonneg r w n) fun i hi =>
    ⟨hw i, hW i (mem_live.1 hi).1 (mem_live.1 hi).2⟩).trans
    (G.cap _ (fun _ hi => (mem_live.1 hi).1) fun _ hi => ht _ (mem_live.1 hi).1 (mem_live.1 hi).2)

theorem live_mono (G : Game c M) (hw : ∀ i, 0 ≤ w i) (τ : ℝ) :
    Monotone (below (live r n τ) w (M r w n)) :=
  below_mono fun i _ => mul_nonneg (hw i) (G.nonneg _ _ _ _)

/-- Everything about the first cluster. -/
theorem first (G : Game c M) (h : Short M s) (hs : ∀ s' < s, ¬ Short M s') {m : ℝ}
    (hm : 0.4 ≤ m) (hm1 : m < 1) {N : ℕ} (hN : (10:ℝ)^9 ≤ N) :
    ∃ M', Game c M' ∧ Short M' s ∧ ∃ (r w : ℕ → ℝ) (n : ℕ) (τ : ℝ) (I : Finset ℕ),
      (∀ K, Strict r K) ∧ (∀ i, 0 ≤ w i) ∧ 0 ≤ τ ∧ (∀ i < n, r i ≤ τ) ∧
      (∀ i ∈ I, i < n ∧ r i + 1 ≤ τ) ∧ (∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j) ∧
      (∀ j, τ < r (n+j) ∧ r (n+j) < τ + 1) ∧ (∀ i j, i < j → r (n+i) < r (n+j)) ∧
      (∀ j, w (n+j) = grid m 1 N j) ∧
      let L := below (live r (n+N+1) τ) w (M' r w (n+N+1))
      let D := ∑ i ∈ I, w i - done M' r w (n+N+1) τ
      Monotone L ∧ s*m - 1/10^9 ≤ D ∧ (∀ z, m ≤ z → z < 1 → D + z - 1/10^9 - s ≤ L z) ∧
      D + 1 + ∫ z in m..1, L z * (z^2)⁻¹ ≤ c ∧
      ∀ j ≤ N, ∀ z, m ≤ z → grid m 1 N j ≤ z →
        done M' r w (n+N+1) (r (n+j) + 1) ≤ done M' r w (n+N+1) τ + L z := by
  have hm0 : 0 < m := by linarith
  have N0 : 0 < N := by
    have : (0:ℝ) < N := by linarith [show (0:ℝ) < 10^9 by norm_num]
    exact_mod_cast this
  obtain ⟨M', G', h', r0, w0, n, τ, I, O0, hw0, h0, hτ, hI, hd, hl, hD⟩ :=
    near G h hs (e := 1/10^9) (by norm_num) hm0
  have gm := grid_mono (p := m) (q := 1) hm1.le N
  obtain ⟨r, w, O, hw, ag, t1, t2, t3, hf⟩ := extend O0 hw0 h0 hτ (f := grid m 1 N)
    fun j => by
      have : 0 ≤ 1 - m := by linarith
      unfold grid; positivity
  have old : ∀ i < n, r i ≤ τ := fun i hi => (ag i hi).1 ▸ hτ i hi
  have hI' : ∀ i ∈ I, i < n ∧ r i + 1 ≤ τ := fun i hi =>
    ⟨(hI i hi).1, (ag i (hI i hi).1).1 ▸ (hI i hi).2⟩
  have hd' : ∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j := fun i hi j hj hij => by
    rw [← (ag i (hI i hi).1).1, ← (ag j (hI j hj).1).1]; exact hd i hi j hj hij
  have cases : ∀ i < n+N+1, i < n ∨ ∃ j ≤ N, i = n+j := fun i hi => by
    rcases Nat.lt_or_ge i n with c | c
    · exact Or.inl c
    · exact Or.inr ⟨i-n, by omega, by omega⟩
  have hl' : ∀ i < n, τ < r i + 1 → w i ≤ m := fun i hi hr => by
    rw [← (ag i hi).2]; exact hl i hi (by rw [(ag i hi).1]; exact hr)
  have eD : ∑ i ∈ I, w i - done M' r w (n+N+1) τ = ∑ i ∈ I, w0 i - done M' r0 w0 n τ := by
    rw [done_ext G' (by omega : n ≤ n+N+1) ag fun j h1 _ => by
      have := (t1 (j-n)).1
      rw [show n + (j-n) = j by omega] at this; exact this.le]
    congr 1
    exact Finset.sum_congr rfl fun i hi => (ag i (hI i hi).1).2.symm
  have hz : ∀ j ≤ N, ∀ z, m ≤ z → grid m 1 N j ≤ z →
      ∀ i < n+N+1, τ < r i + 1 → r i ≤ r (n+j) → w i ≤ z := by
    intro j _ z h1 h2 i hi hr hk
    rcases cases i hi with c | ⟨j', -, rfl⟩
    · exact (hl' i c hr).trans h1
    · rw [hf]
      refine (gm ?_).trans h2
      by_contra! hc
      linarith [t2 j j' hc]
  have w1 : ∀ i < n+N+1, τ < r i + 1 → w i ≤ 1 := by
    intro i hi hr
    rcases cases i hi with c | ⟨j, hj, rfl⟩
    · linarith [hl' i c hr]
    · rw [hf]; exact (gm hj).trans_eq (grid_top N0)
  refine ⟨M', G', h', r, w, n, τ, I, O, hw, h0, old, hI', hd', t1, t2, hf, live_mono G' hw τ,
    ?_, fun z h1 h2 => ?_, ?_, fun j hj z h1 h2 => done_le G' hw (hz j hj z h1 h2)⟩
  · rw [eD]; nlinarith
  · obtain ⟨j, hj, g1, g2⟩ := grid_find hm1 (by linarith) hN h1 h2
    have k := cut G' h' (O (n+N+1)) hw (τ := τ) (x := 1) (z := z) (I := I) (k := n+j) (by omega)
      (fun i hi => by
        rcases cases i hi with c | ⟨j', -, rfl⟩
        · linarith [old i c, (t1 j).1]
        · linarith [(t1 j').2, (t1 j).1])
      (fun i hi => ⟨by have := (hI' i hi).1; omega, by linarith [(hI' i hi).2, (t1 j).1]⟩) hd'
      zero_le_one (fun i hi hr => w1 i hi (by linarith [(t1 j).1])) (hz j hj.le z h1 g1)
    rw [hf] at k
    linarith
  · have k1 := stop G' (O (n+N+1)) hw (τ := τ) (I := I) (k := n+N) (by omega)
      (fun i hi => ⟨by have := (hI' i hi).1; omega, by linarith [(hI' i hi).2, (t1 N).1]⟩) hd'
    rw [hf, grid_top N0] at k1
    have k2 := use_le G' (r := r) (w := w) (n := n+N+1) (τ := τ) (B := 1) hw hm0 hm1.le
      (fun i hi hr j hj => by
        rcases cases j hj with c | ⟨j', -, rfl⟩
        · linarith [old j c]
        · rcases cases i hi with c' | ⟨i', -, rfl⟩
          · exact t3 i c' hr j'
          · linarith [(t1 j').2, (t1 i').1]) w1
    rw [div_one] at k2
    linarith

/-- The weight 0.8 is on the mesh, after every weight up to 0.501. -/
theorem grid_eight {N K : ℕ} (hK : N = 10*K) (hN : (10:ℝ)^9 ≤ N) :
    grid 0.5 1 N (6*K) = 0.8 ∧ ∀ y, grid 0.5 1 N y ≤ 0.501 → y < 6*K := by
  have e : (N:ℝ) = 10*K := by rw [hK]; push_cast; ring
  have hK0 : (K:ℝ) ≠ 0 := by
    rintro h; rw [e, h] at hN; norm_num at hN
  have g8 : grid 0.5 1 N (6*K) = 0.8 := by
    unfold grid; rw [e]; push_cast; field_simp; norm_num
  refine ⟨g8, fun y hy => ?_⟩
  by_contra! hcon
  have := (grid_mono (p := 0.5) (q := 1) (by norm_num) N hcon).trans hy
  rw [g8] at this; norm_num at this

end
end IntervalScheduling
