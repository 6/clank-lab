import Program

/-! An online filter that passes few jobs, with integer weights in a bounded range. -/

namespace IntervalScheduling
noncomputable section
open Classical

variable (r : ℕ → ℝ) (m : ℕ → ℕ)

/-- Jobs of `v` that have ended by time `t`. -/
def dead (t : ℝ) (v : List ℕ) : List ℕ := v.filter fun j => decide (r j + 1 ≤ t)

/-- The word of a list of jobs, the newest first. -/
def word : List ℕ → Word
  | [] => []
  | i :: v => ((dead r (r i) v).length, m i) :: word v

variable {r m}

theorem word_length : ∀ v : List ℕ, (word r m v).length = v.length
  | [] => rfl
  | i :: v => by simp [word, word_length v]

theorem dead_sub {t : ℝ} {v : List ℕ} {j : ℕ} : j ∈ dead r t v ↔ j ∈ v ∧ r j + 1 ≤ t := by
  simp [dead]

theorem dead_length (t : ℝ) (v : List ℕ) : (dead r t v).length ≤ v.length :=
  List.length_filter_le _ _

/-- Newest first, and in order of release. -/
def Sorted (r : ℕ → ℝ) (v : List ℕ) : Prop := v.Pairwise fun i j => j < i ∧ r j ≤ r i

theorem Sorted.tail {i : ℕ} {v : List ℕ} (h : Sorted r (i :: v)) : Sorted r v :=
  (List.pairwise_cons.1 h).2

theorem dead_all {t : ℝ} {v : List ℕ} (h : ∀ j ∈ v, r j + 1 ≤ t) : dead r t v = v :=
  List.filter_eq_self.2 fun j hj => by simpa using h j hj

/-- The jobs that have ended are the oldest ones. -/
theorem dead_drop {t : ℝ} : ∀ {v : List ℕ}, Sorted r v →
    dead r t v = v.drop (v.length - (dead r t v).length)
  | [], _ => rfl
  | i :: v, h => by
    by_cases c : r i + 1 ≤ t
    · have : dead r t (i :: v) = i :: v := dead_all fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact c
        · linarith [((List.pairwise_cons.1 h).1 j hj).2]
      rw [this]; simp
    · have e : dead r t (i :: v) = dead r t v := by simp [dead, c]
      have l := dead_length (r := r) t v
      rw [e, List.length_cons, show v.length + 1 - (dead r t v).length =
        (v.length - (dead r t v).length) + 1 by omega, List.drop_succ_cons]
      exact dead_drop h.tail

theorem word_drop : ∀ (v : List ℕ) (k : ℕ), word r m (v.drop k) = (word r m v).drop k
  | _, 0 => rfl
  | [], _+1 => rfl
  | _ :: v, k+1 => word_drop v k

theorem word_dead {t : ℝ} {v : List ℕ} (h : Sorted r v) :
    word r m (dead r t v) = (word r m v).drop (v.length - (dead r t v).length) := by
  conv_lhs => rw [dead_drop h]
  exact word_drop _ _

/-- The optimum of the passed jobs. -/
def best (r : ℕ → ℝ) (m : ℕ → ℕ) (v : List ℕ) : ℕ := opt (word r m v)

theorem best_nil : best r m [] = 0 := by simp [best, word, opt]

theorem best_cons {i : ℕ} {v : List ℕ} (h : Sorted r (i :: v)) :
    best r m (i :: v) = max (best r m v) (best r m (dead r (r i) v) + m i) := by
  unfold best
  rw [word_dead h.tail]
  simp only [word]
  rw [opt, word_length]

theorem best_one (i : ℕ) : best r m [i] = m i := by
  rw [best_cons (List.pairwise_singleton _ _)]
  simp [dead, best_nil]

theorem Sorted.dead {t : ℝ} {v : List ℕ} (h : Sorted r v) : Sorted r (dead r t v) :=
  List.Pairwise.sublist List.filter_sublist h

theorem best_le_cons {i : ℕ} {v : List ℕ} (h : Sorted r (i :: v)) :
    best r m v ≤ best r m (i :: v) := by rw [best_cons h]; exact le_max_left _ _

theorem best_dead {t : ℝ} : ∀ {v : List ℕ}, Sorted r v → best r m (dead r t v) ≤ best r m v
  | [], _ => le_rfl
  | i :: v, h => by
    by_cases c : r i + 1 ≤ t
    · rw [dead_all fun j hj => ?_]
      rcases List.mem_cons.1 hj with rfl | hj
      · exact c
      · linarith [((List.pairwise_cons.1 h).1 j hj).2]
    · have e : dead r t (i :: v) = dead r t v := by simp [dead, c]
      rw [e]; exact (best_dead h.tail).trans (best_le_cons h)

theorem best_dead_cons {t : ℝ} {i : ℕ} {v : List ℕ} (h : Sorted r (i :: v)) :
    best r m (dead r t v) ≤ best r m (dead r t (i :: v)) := by
  by_cases c : r i + 1 ≤ t
  · have e : dead r t (i :: v) = i :: dead r t v := by simp [dead, c]
    have : Sorted r (i :: dead r t v) := e ▸ h.dead
    rw [e]; exact best_le_cons this
  · have e : dead r t (i :: v) = dead r t v := by simp [dead, c]
    rw [e]

/-- The jobs of `J` can all be completed. -/
def Apart (r : ℕ → ℝ) (J : Finset ℕ) : Prop := ∀ i ∈ J, ∀ j ∈ J, i < j → r i + 1 ≤ r j

theorem Apart.sub {J J' : Finset ℕ} (h : Apart r J) (hs : J' ⊆ J) : Apart r J' :=
  fun i hi j hj => h i (hs hi) j (hs hj)

/-- The optimum is attained. -/
theorem best_attained : ∀ (n : ℕ) (v : List ℕ), v.length = n → Sorted r v →
    ∃ J : Finset ℕ, (∀ i ∈ J, i ∈ v) ∧ Apart r J ∧ ∑ i ∈ J, m i = best r m v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn h
    match v with
    | [] => exact ⟨∅, by simp, by intro i hi; simp at hi, by simp [best_nil]⟩
    | i :: v =>
      rw [List.length_cons] at hn
      rw [best_cons h]
      rcases le_total (best r m (dead r (r i) v) + m i) (best r m v) with c | c
      · rw [max_eq_left c]
        obtain ⟨J, a1, a2, a3⟩ := ih v.length (by omega) v rfl h.tail
        exact ⟨J, fun j hj => List.mem_cons_of_mem _ (a1 j hj), a2, a3⟩
      · rw [max_eq_right c]
        obtain ⟨J, a1, a2, a3⟩ := ih (dead r (r i) v).length
          (by have := dead_length (r := r) (r i) v; omega) _ rfl h.tail.dead
        have lt : ∀ j ∈ J, j < i := fun j hj =>
          ((List.pairwise_cons.1 h).1 j (dead_sub.1 (a1 j hj)).1).1
        refine ⟨insert i J, fun j hj => ?_, fun j hj k hk hjk => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hj with rfl | hj
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (dead_sub.1 (a1 j hj)).1
        · rcases Finset.mem_insert.1 hj with hj' | hj' <;>
            rcases Finset.mem_insert.1 hk with hk' | hk'
          · omega
          · have := lt k hk'; omega
          · rw [hk']; exact (dead_sub.1 (a1 j hj')).2
          · exact a2 j hj' k hk' hjk
        · rw [Finset.sum_insert fun h => lt_irrefl _ (lt i h), a3, add_comm]

/-- Which jobs are kept, and the block, the band and the rounded weight of each. A job of
band `b` has weight about `m` times `g b`. -/
structure Sieve (r w : ℕ → ℝ) (q B : ℕ) where
  K : ℕ → Prop
  β : ℕ → ℕ
  b : ℕ → ℤ
  m : ℕ → ℕ
  g : ℤ → ℝ
  q_pos : 0 < q
  block_mono : ∀ i j, r i ≤ r j → β i ≤ β j
  block_apart : ∀ i j, K i → K j → β i < β j → r i + 1 ≤ r j
  block_few : ∀ J : Finset ℕ, Apart r J → (∀ i ∈ J, ∀ j ∈ J, β i = β j) → (∀ i ∈ J, K i) →
    J.card ≤ q
  m_low : ∀ i, K i → q^3 ≤ m i
  m_high : ∀ i, K i → m i ≤ B
  g_pos : ∀ z, 0 < g z
  w_low : ∀ i, K i → m i * g (b i) ≤ w i
  w_high : ∀ i, K i → w i ≤ (m i + 1) * g (b i)
  w_band : ∀ i j, K i → K j → b i < b j → w i ≤ q * g (b j)

variable {w : ℕ → ℝ} {q B : ℕ} (S : Sieve r w q B)

namespace Sieve

/-- Start afresh: a new block or a higher band. -/
def Fresh (n : ℕ) (v : List ℕ) : Prop := ∀ j ∈ v, S.β j ≠ S.β n ∨ S.b j < S.b n

/-- The job raises the optimum by a factor of more than `1 + 1/q^2`. -/
def Pass (n : ℕ) (v : List ℕ) : Prop :=
  (∀ j ∈ v, S.b j = S.b n) ∧
    (q^2 + 1) * best r S.m v < q^2 * (best r S.m (dead r (r n) v) + S.m n)

/-- The jobs passed since the last fresh start. -/
def run : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    if S.K n then
      if S.Fresh n (run n) then [n]
      else if S.Pass n (run n) then n :: run n else run n
    else run n

/-- What holds after the first `n` jobs. -/
structure Inv (n : ℕ) (v : List ℕ) : Prop where
  mem : ∀ j ∈ v, j < n ∧ S.K j
  sorted : Sorted r v
  same : ∀ i ∈ v, ∀ j ∈ v, S.β i = S.β j ∧ S.b i = S.b j
  last : ∀ i < n, S.K i → ∃ j ∈ v, S.β i < S.β j ∨ S.β i = S.β j ∧ S.b i ≤ S.b j
  tele : ∀ t, ∀ J : Finset ℕ, Apart r J →
    (∀ i ∈ J, i < n ∧ S.K i ∧ r i + 1 ≤ t ∧ ∀ j ∈ v, S.β i = S.β j ∧ S.b i = S.b j) →
    q^2 * ∑ i ∈ J, S.m i ≤ q^2 * best r S.m (dead r t v) + J.card * best r S.m v
  growth : v ≠ [] → (1 + 1/(q:ℝ)^2)^(v.length - 1) ≤ best r S.m v
  large : v ≠ [] → q^3 ≤ best r S.m v
  legal : Legal B (word r S.m v)

theorem inv_step {n : ℕ} {v : List ℕ} (O : Ordered r (n+1)) (I : S.Inv n v) (hK : S.K n) :
    S.Inv (n+1) (if S.Fresh n v then [n] else if S.Pass n v then n :: v else v) := by
  have rn : ∀ j < n, r j ≤ r n := fun j hj => O.mono j n hj.le (by omega)
  have qp : 0 < q := S.q_pos
  split_ifs with hF hP
  · -- a fresh start
    refine ⟨fun j hj => ?_, List.pairwise_singleton _ _, fun i hi j hj => ?_, fun i hi hi' => ?_,
      fun t J hJ h => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
    · rw [List.mem_singleton] at hj; subst hj; exact ⟨by omega, hK⟩
    · rw [List.mem_singleton] at hi hj; subst hi; subst hj; exact ⟨rfl, rfl⟩
    · refine ⟨n, List.mem_singleton_self n, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · obtain ⟨j, hj, h⟩ := I.last i c hi'
        have := S.block_mono j n (rn j (I.mem j hj).1)
        rcases hF j hj with h' | h'
        · left; omega
        · rcases h with h | ⟨h, h2⟩
          · left; omega
          · rcases (h.trans_le this).eq_or_lt with h3 | h3
            · right; exact ⟨h3, by omega⟩
            · left; exact h3
      · right; exact ⟨rfl, le_rfl⟩
    · -- only the new job is of this block and band
      have only : ∀ i ∈ J, i = n := by
        intro i hi
        obtain ⟨h1, h2, -, h4⟩ := h i hi
        obtain ⟨e1, e2⟩ := h4 n (List.mem_singleton_self n)
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with c | c
        · exfalso
          obtain ⟨j, hj, h⟩ := I.last i c h2
          have := S.block_mono j n (rn j (I.mem j hj).1)
          rcases hF j hj with h' | h' <;> rcases h with h | ⟨h, h2⟩ <;> omega
        · exact c
      rcases J.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · have hn := only i hi; subst hn
        have : J = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, only⟩
        rw [this, Finset.sum_singleton, dead_all fun j hj => ?_, best_one]
        · exact Nat.le_add_right _ _
        · rw [List.mem_singleton] at hj; subst hj; exact (h j hi).2.2.1
    · rw [best_one]
      have : 1 ≤ S.m n := le_trans (Nat.one_le_pow _ _ qp) (S.m_low n hK)
      simpa using (by exact_mod_cast this : (1:ℝ) ≤ S.m n)
    · rw [best_one]; exact S.m_low n hK
    · exact ⟨trivial, Nat.zero_le _, by simp [dead, word],
        le_trans (Nat.one_le_pow _ _ qp) (S.m_low n hK), S.m_high n hK⟩
  · -- the job passes
    have hv : ∃ j ∈ v, S.β j = S.β n := by
      unfold Fresh at hF; push Not at hF
      obtain ⟨j, hj, h, -⟩ := hF; exact ⟨j, hj, h⟩
    obtain ⟨j0, hj0, hβ0⟩ := hv
    have ne : v ≠ [] := List.ne_nil_of_mem hj0
    have hsame : ∀ j ∈ v, S.β j = S.β n ∧ S.b j = S.b n := fun j hj =>
      ⟨(I.same j hj j0 hj0).1.trans hβ0, hP.1 j hj⟩
    have so : Sorted r (n :: v) := List.pairwise_cons.2
      ⟨fun j hj => ⟨(I.mem j hj).1, rn j (I.mem j hj).1⟩, I.sorted⟩
    have up := best_le_cons (m := S.m) so
    have new : best r S.m (dead r (r n) v) + S.m n ≤ best r S.m (n :: v) := by
      rw [best_cons so]; exact le_max_right _ _
    refine ⟨fun j hj => ?_, so, fun i hi j hj => ?_, fun i hi hi' => ?_, fun t J hJ h => ?_,
      fun _ => ?_, fun _ => (I.large ne).trans up, ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨by omega, hK⟩
      · exact ⟨by have := (I.mem j hj).1; omega, (I.mem j hj).2⟩
    · have a : ∀ i ∈ n :: v, S.β i = S.β n ∧ S.b i = S.b n := fun i hi => by
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨rfl, rfl⟩
        · exact hsame i hi
      exact ⟨(a i hi).1.trans (a j hj).1.symm, (a i hi).2.trans (a j hj).2.symm⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · obtain ⟨j, hj, h⟩ := I.last i c hi'
        exact ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · exact ⟨i, List.mem_cons_self, Or.inr ⟨rfl, le_rfl⟩⟩
    · by_cases hn : n ∈ J
      · have hJ0 := I.tele (r n) (J.erase n) (hJ.sub (Finset.erase_subset _ _)) fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
          obtain ⟨h3, h4, -, h6⟩ := h i h2
          have lt : i < n := by omega
          exact ⟨lt, h4, hJ i h2 n hn lt, fun j hj => h6 j (List.mem_cons_of_mem _ hj)⟩
        rw [dead_all fun j hj => by
          have := (h n hn).2.2.1
          rcases List.mem_cons.1 hj with rfl | hj
          · exact this
          · linarith [rn j (I.mem j hj).1], ← Finset.sum_erase_add J _ hn]
        have cd : J.card = (J.erase n).card + 1 := (Finset.card_erase_add_one hn).symm
        rw [cd]
        nlinarith [Nat.mul_le_mul_left (q^2) new, Nat.mul_le_mul_left (J.erase n).card up]
      · have := I.tele t J hJ fun i hi => by
          obtain ⟨h1, h2, h3, h4⟩ := h i hi
          have : i ≠ n := fun c => hn (c ▸ hi)
          exact ⟨by omega, h2, h3, fun j hj => h4 j (List.mem_cons_of_mem _ hj)⟩
        exact this.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (best_dead_cons so))
          (Nat.mul_le_mul_left _ up))
    · have g := I.growth ne
      have l1 : v.length ≠ 0 := by simpa using ne
      have e : (n :: v).length - 1 = (v.length - 1) + 1 := by simp; omega
      have q0 : (0:ℝ) < (q:ℝ)^2 := by positivity
      have p : ((q:ℝ)^2 + 1) * best r S.m v ≤ (q:ℝ)^2 * best r S.m (n :: v) := by
        exact_mod_cast hP.2.le.trans (Nat.mul_le_mul_left _ new)
      rw [e, pow_succ]
      calc _ ≤ (best r S.m v : ℝ) * (1 + 1/(q:ℝ)^2) := by gcongr
        _ = ((q:ℝ)^2 + 1) * best r S.m v / (q:ℝ)^2 := by field_simp
        _ ≤ _ := by rw [div_le_iff₀ q0]; linarith
    · refine ⟨I.legal, ?_, ?_, le_trans (Nat.one_le_pow _ _ qp) (S.m_low n hK), S.m_high n hK⟩
      · match v, I with
        | [], _ => exact Nat.zero_le _
        | j :: v, I =>
          have : r j ≤ r n := rn j (I.mem j List.mem_cons_self).1
          have l1 : (dead r (r j) v).length ≤ (dead r (r n) v).length := by
            refine List.Sublist.length_le (List.monotone_filter_right v fun i hi => ?_)
            simp only [decide_eq_true_eq] at hi ⊢; linarith
          refine l1.trans ?_
          exact (List.Sublist.filter _ (List.sublist_cons_self j v)).length_le
      · rw [word_length]; exact dead_length _ _
  · -- the job is rejected
    have hv : ∃ j ∈ v, S.β j = S.β n ∧ S.b n ≤ S.b j := by
      unfold Fresh at hF; push Not at hF; exact hF
    obtain ⟨j0, hj0, hβ0, hb0⟩ := hv
    refine ⟨fun j hj => ⟨by have := (I.mem j hj).1; omega, (I.mem j hj).2⟩, I.sorted, I.same,
      fun i hi hi' => ?_, fun t J hJ h => ?_, I.growth, I.large, I.legal⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · exact I.last i c hi'
      · exact ⟨j0, hj0, Or.inr ⟨hβ0.symm, hb0⟩⟩
    · by_cases hn : n ∈ J
      · have hJ0 := I.tele (r n) (J.erase n) (hJ.sub (Finset.erase_subset _ _)) fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
          obtain ⟨h3, h4, -, h6⟩ := h i h2
          have lt : i < n := by omega
          exact ⟨lt, h4, hJ i h2 n hn lt, h6⟩
        have rej : q^2 * (best r S.m (dead r (r n) v) + S.m n) ≤ (q^2 + 1) * best r S.m v := by
          by_contra! hc
          exact hP ⟨fun j hj => ((h n hn).2.2.2 j hj).2.symm, hc⟩
        rw [dead_all fun j hj => by
          have := (h n hn).2.2.1
          linarith [rn j (I.mem j hj).1], ← Finset.sum_erase_add J _ hn]
        have cd : J.card = (J.erase n).card + 1 := (Finset.card_erase_add_one hn).symm
        rw [cd]; nlinarith
      · exact I.tele t J hJ fun i hi => by
          obtain ⟨h1, h2, h3, h4⟩ := h i hi
          have : i ≠ n := fun c => hn (c ▸ hi)
          exact ⟨by omega, h2, h3, h4⟩

theorem inv : ∀ n, Ordered r n → S.Inv n (S.run n)
  | 0, _ => by
    refine ⟨by simp [run], List.Pairwise.nil, by simp [run], by simp, fun t J _ h => ?_,
      fun h => absurd rfl h, fun h => absurd rfl h, trivial⟩
    have : J = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      Nat.not_lt_zero i (h i hi).1
    simp [this]
  | n+1, O => by
    have I := inv n ⟨O.nonneg, fun i j hij hj => O.mono i j hij (by omega)⟩
    by_cases hK : S.K n
    · have := S.inv_step O I hK
      rw [run, ite_eq_left hK]; exact this
    · rw [run, ite_eq_right hK]
      refine ⟨fun j hj => ⟨by have := (I.mem j hj).1; omega, (I.mem j hj).2⟩, I.sorted, I.same,
        fun i hi hi' => I.last i ?_ hi', fun t J hJ h => I.tele t J hJ fun i hi => ?_,
        I.growth, I.large, I.legal⟩
      · have : i ≠ n := fun c => hK (c ▸ hi')
        omega
      · obtain ⟨h1, h2, h3⟩ := h i hi
        have : i ≠ n := fun c => hK (c ▸ h2)
        exact ⟨by omega, h2, h3⟩

/-- At most `N` jobs pass between fresh starts. -/
theorem run_short {n E : ℕ} (O : Ordered r n) (hE : q * B ≤ 2^E) :
    (S.run n).length ≤ 1 + q^2 * E := by
  have I := S.inv n O
  by_contra! hc
  have ne : S.run n ≠ [] := by rintro h; rw [h] at hc; simp at hc
  obtain ⟨J, a1, a2, a3⟩ := best_attained (r := r) (m := S.m) _ _ rfl I.sorted
  have b1 : best r S.m (S.run n) ≤ q * B := by
    rw [← a3]
    calc _ ≤ ∑ _i ∈ J, B := Finset.sum_le_sum fun i hi => S.m_high i (I.mem i (a1 i hi)).2
      _ = J.card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (S.block_few J a2
        (fun i hi j hj => (I.same i (a1 i hi) j (a1 j hj)).1) fun i hi => (I.mem i (a1 i hi)).2)
  have q0 : (0:ℝ) < (q:ℝ)^2 := by have := S.q_pos; positivity
  have two : (2:ℝ) ≤ (1 + 1/(q:ℝ)^2)^(q^2) := by
    have := one_add_mul_le_pow (a := 1/(q:ℝ)^2) (by linarith [one_div_pos.2 q0]) (q^2)
    refine le_trans (le_of_eq ?_) this
    push_cast; rw [mul_one_div, div_self q0.ne']; norm_num
  have x1 : (1:ℝ) < 1 + 1/(q:ℝ)^2 := by linarith [one_div_pos.2 q0]
  have big : (2:ℝ)^E < (1 + 1/(q:ℝ)^2)^((S.run n).length - 1) := by
    calc (2:ℝ)^E ≤ ((1 + 1/(q:ℝ)^2)^(q^2))^E := pow_le_pow_left₀ (by norm_num) two E
      _ = (1 + 1/(q:ℝ)^2)^(q^2*E) := (pow_mul _ _ _).symm
      _ < _ := pow_lt_pow_right₀ x1 (by omega)
  have := big.trans_le (I.growth ne)
  have : 2^E < best r S.m (S.run n) := by exact_mod_cast this
  omega

end Sieve
end
end IntervalScheduling
