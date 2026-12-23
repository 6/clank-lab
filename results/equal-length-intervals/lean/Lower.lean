import Cluster

/-! The second cluster, the repeated offer and the lower bound. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

variable {c s : ℝ} {M : Masses} {r w : ℕ → ℝ} {n : ℕ}

/-- The second cluster, released when job `y` of the first one ends, and the repeated offer,
released when the job of weight 0.8 ends. -/
theorem rest (G : Game c M) (h : Short M s) (hs1 : 0.499 < s) (hs2 : s < 0.501)
    (hc : c < 1 + Real.log 2 + 1/10^6) {K N n y : ℕ} (hK : N = 10*K) (hN : (10:ℝ)^9 ≤ N)
    {τ : ℝ} {I : Finset ℕ} (O : ∀ K, Strict r K) (hw : ∀ i, 0 ≤ w i) (old : ∀ i < n, r i ≤ τ)
    (hI : ∀ i ∈ I, i < n ∧ r i + 1 ≤ τ) (hd : ∀ i ∈ I, ∀ j ∈ I, i < j → r i + 1 ≤ r j)
    (a1 : ∀ j ≤ N, τ < r (n+j) ∧ r (n+j) < τ + 1)
    (a2 : ∀ j ≤ N, ∀ i < j, r (n+i) < r (n+j)) (aw : ∀ j ≤ N, w (n+j) = grid 0.5 1 N j)
    (hy : y ≤ N) (hy' : grid 0.5 1 N y ≤ 0.501)
    (b1 : ∀ k ≤ N, r (n+y) + 1 < r (n+N+1+k) ∧ r (n+N+1+k) < r (n+y) + 1 + 1)
    (b2 : ∀ k ≤ N, ∀ i < k, r (n+N+1+i) < r (n+N+1+k))
    (b3 : ∀ j ≤ N, y < j → ∀ k ≤ N, r (n+N+1+k) < r (n+j) + 1)
    (bw : ∀ k ≤ N, w (n+N+1+k) = grid 1 1.6 N k)
    (q1 : r (n+6*K) + 1 < r (n+N+1+N+1) ∧ r (n+N+1+N+1) < r (n+6*K) + 1 + 1)
    (q2 : ∀ j ≤ N, 6*K < j → r (n+N+1+N+1) < r (n+j) + 1)
    (q3 : ∀ k ≤ N, r (n+N+1+N+1) < r (n+N+1+k) + 1) (qw : w (n+N+1+N+1) = 1.6)
    (hD : s - 0.001 ≤
      ∑ i ∈ I, w i + w (n+y) - done M r w (n+N+1) (r (n+y) + 1)) : False := by
  have N0 : 0 < N := by
    have : (0:ℝ) < N := by linarith [show (0:ℝ) < 10^9 by norm_num]
    exact_mod_cast this
  have gA := grid_mono (p := 0.5) (q := 1) (by norm_num) N
  have gB := grid_mono (p := 1) (q := 1.6) (by norm_num) N
  obtain ⟨g8, y6'⟩ := grid_eight hK hN
  have y6 : y < 6*K := y6' y hy'
  have eA : ∀ j ≤ N, w (n+j) ≤ 1 := fun j hj => by
    rw [aw j hj]; exact (gA hj).trans_eq (grid_top N0)
  have eB : ∀ k ≤ N, 1 ≤ w (n+N+1+k) ∧ w (n+N+1+k) ≤ 1.6 := fun k hk => by
    rw [bw k hk]
    refine ⟨?_, (gB hk).trans_eq (grid_top N0)⟩
    have := gB (Nat.zero_le k)
    unfold grid at this ⊢; simpa using this
  have cases : ∀ i < n+N+1+N+1, i < n ∨ (∃ j ≤ N, i = n+j) ∨ ∃ k ≤ N, i = n+N+1+k := fun i hi => by
    rcases Nat.lt_or_ge i n with c | c
    · exact Or.inl c
    · rcases Nat.lt_or_ge i (n+N+1) with c' | c'
      · exact Or.inr (Or.inl ⟨i-n, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨i-(n+N+1), by omega, by omega⟩)
  have ay := a1 y hy
  have b0 : ∀ j ≤ N, ∀ k ≤ N, r (n+j) < r (n+N+1+k) := fun j hj k hk => by
    linarith [(a1 j hj).2, (b1 k hk).1]
  -- the jobs of `I` and job `y`
  obtain ⟨ny, hd1⟩ := insert_schedule (O (n+N+1+N+1)) (I := I) (k := n+y) (by omega)
    (fun i hi => ⟨by have := (hI i hi).1; omega, by linarith [(hI i hi).2]⟩) hd
  have hI1 : ∀ i ∈ insert (n+y) I, i < n+N+1 ∧ r i + 1 ≤ r (n+y) + 1 := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨by omega, le_rfl⟩
    · exact ⟨by have := (hI i hi).1; omega, by linarith [(hI i hi).2]⟩
  -- the state after the second cluster
  have P1 : done M r w (n+N+1+N+1) (r (n+y) + 1) = done M r w (n+N+1) (r (n+y) + 1) :=
    done_ext G (by omega) (fun _ _ => ⟨rfl, rfl⟩) fun j h1 h2 => by
      have := (b1 (j-(n+N+1)) (by omega)).1
      rw [show n+N+1+(j-(n+N+1)) = j by omega] at this; exact this.le
  rw [← P1] at hD
  set P := done M r w (n+N+1+N+1) (r (n+y) + 1)
  have hy2 : w (n+y) ≤ 0.501 := by rw [aw y hy]; exact hy'
  let L := below (live r (n+N+1+N+1) (r (n+y) + 1)) w (M r w (n+N+1+N+1))
  have Lm : Monotone L := live_mono G hw _
  have w2 : ∀ i < n+N+1+N+1, w i ≤ 1.6 ∨ r i ≤ τ := fun i hi => by
    rcases cases i hi with c | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inr (old i c)
    · left; have := eA j hj; norm_num at this ⊢; linarith
    · exact Or.inl (eB k hk).2
  -- its first-cluster cuts
  have zA : ∀ j ≤ N, ∀ z, 0.8 ≤ z → grid 0.5 1 N j ≤ z →
      ∀ i < n+N+1+N+1, r (n+y) + 1 < r i + 1 → r i ≤ r (n+j) → w i ≤ z := by
    intro j hj z _ h2 i hi hr hk
    rcases cases i hi with c | ⟨j', hj', rfl⟩ | ⟨k, hk', rfl⟩
    · linarith [old i c]
    · rw [aw j' hj']
      refine (gA ?_).trans h2
      by_contra! hcon
      linarith [a2 j' hj' j hcon]
    · linarith [b0 j hj k hk']
  have zB : ∀ k ≤ N, ∀ z, 1 ≤ z → grid 1 1.6 N k ≤ z →
      ∀ i < n+N+1+N+1, r (n+y) + 1 < r i + 1 → r i ≤ r (n+N+1+k) → w i ≤ z := by
    intro k hk z h1 h2 i hi hr hk'
    rcases cases i hi with c | ⟨j', hj', rfl⟩ | ⟨k', hk'', rfl⟩
    · linarith [old i c]
    · exact (eA j' hj').trans h1
    · rw [bw k' hk'']
      refine (gB ?_).trans h2
      by_contra! hcon
      linarith [b2 k' hk'' k hcon]
  have L1 : ∀ z, 0.8 ≤ z → z < 1 → z - 0.8047 ≤ L z := by
    intro z z1 z2
    obtain ⟨j, hj, g1, g2⟩ := grid_find (p := 0.5) (q := 1) (by norm_num) (by norm_num) hN
      (by norm_num at z1 ⊢; linarith) z2
    have yj : y < j := by
      by_contra! hcon
      have := (gA hcon).trans hy'
      norm_num at this z1 g2; linarith
    have k := cut G h (O (n+N+1+N+1)) hw (τ := r (n+y) + 1) (x := 1.6) (z := z) (I := I)
      (k := n+j) (by omega) (fun i hi => by
        rcases cases i hi with c | ⟨j', hj', rfl⟩ | ⟨k, hk, rfl⟩
        · linarith [old i c, (a1 j hj.le).1]
        · linarith [(a1 j' hj').2, (a1 j hj.le).1]
        · linarith [b3 j hj.le yj k hk])
      (fun i hi => ⟨by have := (hI i hi).1; omega, by linarith [(hI i hi).2, (a1 j hj.le).1]⟩)
      hd (by norm_num) (fun i hi hr => (w2 i hi).resolve_right (by linarith [(a1 j hj.le).1]))
      (zA j hj.le z z1 g1)
    rw [aw j hj.le] at k
    change _ ≤ L z at k
    norm_num at k hD hy2 hs2 g2 ⊢
    linarith
  have L2 : ∀ z, 1 ≤ z → z < 1.6 → z - 0.3047 ≤ L z := by
    intro z z1 z2
    obtain ⟨j, hj, g1, g2⟩ := grid_find (p := 1) (q := 1.6) (by norm_num) (by norm_num) hN z1 z2
    have k := cut G h (O (n+N+1+N+1)) hw (τ := r (n+y) + 1) (x := 1.6) (z := z)
      (I := insert (n+y) I) (k := n+N+1+j) (by omega) (fun i hi => by
        rcases cases i hi with c | ⟨j', hj', rfl⟩ | ⟨k, hk, rfl⟩
        · linarith [old i c, (b1 j hj.le).1]
        · linarith [b0 j' hj' j hj.le]
        · linarith [(b1 k hk).2, (b1 j hj.le).1])
      (fun i hi => ⟨by have := (hI1 i hi).1; omega, by linarith [(hI1 i hi).2, (b1 j hj.le).1]⟩)
      hd1 (by norm_num) (fun i hi hr => (w2 i hi).resolve_right (by linarith [(b1 j hj.le).1]))
      (zB j hj.le z z1 g1)
    rw [bw j hj.le, Finset.sum_insert ny] at k
    change _ ≤ L z at k
    norm_num at k hD hy2 hs2 g2 ⊢
    linarith
  by_cases hE : 0.13 ≤ L 0.8
  · have V := stop G (O (n+N+1+N+1)) hw (τ := r (n+y) + 1) (I := insert (n+y) I)
      (k := n+N+1+N) (by omega) (fun i hi => ⟨by have := (hI1 i hi).1; omega,
        by linarith [(hI1 i hi).2, (b1 N le_rfl).1]⟩) hd1
    rw [bw N le_rfl, grid_top N0, Finset.sum_insert ny] at V
    have U := use_le G (r := r) (w := w) (n := n+N+1+N+1) (τ := r (n+y) + 1) (B := 1.6) (m := 0.8)
      hw (by norm_num) (by norm_num) (fun i hi hr j hj => by
        rcases cases i hi with c | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
        · linarith [old i c]
        · have yi : y < i' := by
            by_contra! hcon
            rcases hcon.eq_or_lt with rfl | hcon
            · linarith
            · linarith [a2 y hy i' hcon]
          rcases cases j hj with c | ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩
          · linarith [old j c, (a1 i' hi').1]
          · linarith [(a1 j' hj').2, (a1 i' hi').1]
          · exact b3 i' hi' yi j' hj'
        · rcases cases j hj with c | ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩
          · linarith [old j c, (b1 i' hi').1]
          · linarith [b0 j' hj' i' hi']
          · linarith [(b1 j' hj').2, (b1 i' hi').1])
      (fun i hi hr => (w2 i hi).resolve_right (by linarith))
    have := second_use Lm (V := ∑ i ∈ live r (n+N+1+N+1) (r (n+y) + 1), w i * M r w (n+N+1+N+1) i)
      (by norm_num at V hD hs1 ⊢; linarith) hE L1 L2
    linarith
  · push Not at hE
    set E := L 0.8
    have E0 : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (G.nonneg _ _ _ _)
    have K6 : 6*K ≤ N := by omega
    have a6 := a1 (6*K) K6
    have P2 : done M r w (n+N+1+N+1+1) (r (n+6*K) + 1) ≤ P + E := by
      rw [done_ext G (n := n+N+1+N+1) (r := r) (w := w) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
        fun j h1 h2 => by rw [show j = n+N+1+N+1 by omega]; exact q1.1.le]
      exact done_le G hw (zA (6*K) K6 0.8 le_rfl g8.le)
    set Q := done M r w (n+N+1+N+1+1) (r (n+6*K) + 1)
    have cases' : ∀ i < n+N+1+N+1+1, i < n+N+1+N+1 ∨ i = n+N+1+N+1 := fun i hi => by omega
    let L' := below (live r (n+N+1+N+1+1) (r (n+6*K) + 1)) w (M r w (n+N+1+N+1+1))
    have Lm' : Monotone L' := live_mono G hw _
    have L0' : ∀ z, 0 ≤ L' z := fun z =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (G.nonneg _ _ _ _)
    have w3 : ∀ i < n+N+1+N+1+1, w i ≤ 1.6 ∨ r i ≤ τ := fun i hi => by
      rcases cases' i hi with c | rfl
      · exact w2 i c
      · exact Or.inl qw.le
    have y6r : r (n+y) < r (n+6*K) := a2 _ K6 y y6
    have L1' : ∀ z, 0.8 ≤ z → z < 1 → z - 0.8047 - E ≤ L' z := by
      intro z z1 z2
      by_cases z3 : z < 0.801
      · have := L0' z
        norm_num at z3 ⊢; linarith
      push Not at z3
      obtain ⟨j, hj, g1, g2⟩ := grid_find (p := 0.5) (q := 1) (by norm_num) (by norm_num) hN
        (by norm_num at z1 ⊢; linarith) z2
      have yj : 6*K < j := by
        by_contra! hcon
        have := (gA hcon).trans_eq g8
        norm_num at this z3 g2; linarith
      have k := cut G h (O (n+N+1+N+1+1)) hw (τ := r (n+6*K) + 1) (x := 1.6) (z := z) (I := I)
        (k := n+j) (by omega) (fun i hi => by
          rcases cases' i hi with c | rfl
          · rcases cases i c with c | ⟨j', hj', rfl⟩ | ⟨k, hk, rfl⟩
            · linarith [old i c, (a1 j hj.le).1]
            · linarith [(a1 j' hj').2, (a1 j hj.le).1]
            · linarith [b3 j hj.le (by omega) k hk]
          · exact (q2 j hj.le yj).le)
        (fun i hi => ⟨by have := (hI i hi).1; omega, by linarith [(hI i hi).2, (a1 j hj.le).1]⟩)
        hd (by norm_num) (fun i hi hr => (w3 i hi).resolve_right (by linarith [(a1 j hj.le).1]))
        (fun i hi hr hk => by
          rcases cases' i hi with c | rfl
          · exact zA j hj.le z z1 g1 i c (by linarith) hk
          · linarith [(a1 j hj.le).2, q1.1])
      rw [aw j hj.le] at k
      change _ ≤ L' z at k
      norm_num at k hD hy2 hs2 g2 ⊢
      linarith
    have L2' : ∀ z, 1 ≤ z → z < 1.6 → z - 0.3047 - E ≤ L' z := by
      intro z z1 z2
      obtain ⟨j, hj, g1, g2⟩ := grid_find (p := 1) (q := 1.6) (by norm_num) (by norm_num) hN z1 z2
      have k := cut G h (O (n+N+1+N+1+1)) hw (τ := r (n+6*K) + 1) (x := 1.6) (z := z)
        (I := insert (n+y) I) (k := n+N+1+j) (by omega) (fun i hi => by
          rcases cases' i hi with c | rfl
          · rcases cases i c with c | ⟨j', hj', rfl⟩ | ⟨k, hk, rfl⟩
            · linarith [old i c, (b1 j hj.le).1]
            · linarith [b0 j' hj' j hj.le]
            · linarith [(b1 k hk).2, (b1 j hj.le).1]
          · exact (q3 j hj.le).le)
        (fun i hi => ⟨by have := (hI1 i hi).1; omega, by linarith [(hI1 i hi).2, (b1 j hj.le).1]⟩)
        hd1 (by norm_num) (fun i hi hr => (w3 i hi).resolve_right (by linarith [(b1 j hj.le).1]))
        (fun i hi hr hk => by
          rcases cases' i hi with c | rfl
          · exact zB j hj.le z z1 g1 i c (by linarith) hk
          · linarith [b3 (6*K) K6 y6 j hj.le, q1.1])
      rw [bw j hj.le, Finset.sum_insert ny] at k
      change _ ≤ L' z at k
      norm_num at k hD hy2 hs2 g2 ⊢
      linarith
    obtain ⟨n6, hd6⟩ := insert_schedule (O (n+N+1+N+1)) (I := I) (k := n+6*K) (by omega)
      (fun i hi => ⟨by have := (hI i hi).1; omega, by linarith [(hI i hi).2]⟩) hd
    have V := stop G (O (n+N+1+N+1+1)) hw (τ := r (n+6*K) + 1) (I := insert (n+6*K) I)
      (k := n+N+1+N+1) (by omega) (fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact ⟨by omega, q1.1.le⟩
        · exact ⟨by have := (hI i hi).1; omega, by linarith [(hI i hi).2, q1.1]⟩) hd6
    rw [qw, Finset.sum_insert n6, aw _ K6, g8] at V
    have U := use_le G (r := r) (w := w) (n := n+N+1+N+1+1) (τ := r (n+6*K) + 1) (B := 1.6)
      (m := 0.8) hw (by norm_num) (by norm_num) (fun i hi hr j hj => by
        have top : ∀ j < n+N+1+N+1+1, r j ≤ r (n+N+1+N+1) := fun j hj =>
          (O (n+N+1+N+1+1)).mono j _ (by omega) (by omega)
        refine (top j hj).trans_lt ?_
        rcases cases' i hi with c | rfl
        · rcases cases i c with c | ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩
          · linarith [old i c]
          · refine q2 i' hi' ?_
            by_contra! hcon
            rcases hcon.eq_or_lt with rfl | hcon
            · linarith
            · linarith [a2 _ K6 i' hcon]
          · exact q3 i' hi'
        · linarith)
      (fun i hi hr => (w3 i hi).resolve_right (by linarith))
    have := third_use Lm' (E := E)
      (V := ∑ i ∈ live r (n+N+1+N+1+1) (r (n+6*K) + 1), w i * M r w (n+N+1+N+1+1) i)
      hE (by norm_num at V hD hs1 hy2 ⊢; linarith) L1' L2'
    linarith

/-- No randomized algorithm has a ratio below `1 + log 2 + 10^(-6)`. -/
theorem lower (h : Competitive Distinct c) : 1 + Real.log 2 + 1/10^6 ≤ c := by
  by_contra! hc
  obtain ⟨M, G⟩ := h.game
  obtain ⟨s, hs, least⟩ := G.least
  obtain ⟨K, hK⟩ := exists_nat_ge ((10:ℝ)^9)
  have hN : (10:ℝ)^9 ≤ (10*K : ℕ) := by
    push_cast; linarith [show (0:ℝ) < 10^9 by norm_num]
  obtain ⟨N, eN⟩ : ∃ N, N = 10*K := ⟨_, rfl⟩
  rw [← eN] at hN
  have near_half : ∀ m : ℝ, 0.4 ≤ m → m < 1 →
      1 - Real.log m + s*(2 - 1/m) - 5/10^9 ≤ c := by
    intro m h1 h2
    obtain ⟨M', -, -, r, w, n, τ, I, -, -, -, -, -, -, -, -, -, l1, l2, l3, l4, -⟩ :=
      first G hs least h1 h2 hN
    exact (first_use l1 h1 h2 l2 l3).trans l4
  have s1 : 0.499 < s := half_low hc (near_half 0.499 (by norm_num) (by norm_num))
  have s2 : s < 0.501 := half_high hc (near_half 0.501 (by norm_num) (by norm_num))
  obtain ⟨M', G', hs', r1, w1, n, τ, I, O1, hw1, h0, old, hI, hd, t1, t2, tw, l1, l2, l3, l4, l5⟩ :=
    first G hs least (m := 0.5) (by norm_num) (by norm_num) hN
  obtain ⟨y, hy, hy', hD⟩ : ∃ y ≤ N, grid 0.5 1 N y ≤ 0.501 ∧ s - 0.001 ≤
      ∑ i ∈ I, w1 i + w1 (n+y) - done M' r1 w1 (n+N+1) (r1 (n+y) + 1) := by
    by_contra! hcon
    refine first_use_half l1 hc l2 l3 (fun z z1 z2 => ?_) l4
    obtain ⟨j, hj, g1, g2⟩ := grid_find (p := 0.5) (q := 1) (by norm_num) (by norm_num) hN z1
      (by norm_num at z2 ⊢; linarith)
    have a1 := hcon j hj.le (g1.trans z2.le)
    have a2 := l5 j hj.le z z1 g1
    rw [tw] at a1
    linarith
  obtain ⟨r2, w2, O2, hw2, ag2, b1, b2, b3, bw⟩ := extend (O1 (n+N+1)) hw1
    (τ := r1 (n+y) + 1) (by linarith [(t1 y).1]) (fun i hi => by
      rcases Nat.lt_or_ge i n with c | c
      · linarith [old i c, (t1 y).1]
      · have := (t1 (i-n)).2
        rw [show n+(i-n) = i by omega] at this; linarith [(t1 y).1])
    (f := grid 1 1.6 N) (fun j => by unfold grid; norm_num; positivity)
  have e2 : ∀ j ≤ N, r1 (n+j) = r2 (n+j) ∧ w1 (n+j) = w2 (n+j) := fun j hj => ag2 _ (by omega)
  have b0 : ∀ i < n+N+1+N+1, r2 i ≤ r2 (n+6*K) + 1 := by
    intro i hi
    have h6 := (e2 (6*K) (by omega)).1
    rcases Nat.lt_or_ge i (n+N+1) with c | c
    · rw [← (ag2 i c).1, ← h6]
      rcases Nat.lt_or_ge i n with c | c
      · linarith [old i c, (t1 (6*K)).1]
      · have := (t1 (i-n)).2
        rw [show n+(i-n) = i by omega] at this; linarith [(t1 (6*K)).1]
    · have y6 : y < 6*K := (grid_eight eN hN).2 y hy'
      have := b3 (n+6*K) (by omega) (by rw [← h6]; linarith [t2 y (6*K) y6]) (i-(n+N+1))
      rw [show n+N+1+(i-(n+N+1)) = i by omega] at this; exact this.le
  obtain ⟨r, w, O, hw, ag, q1, -, q3, qw⟩ := extend (O2 (n+N+1+N+1)) hw2
    (τ := r2 (n+6*K) + 1) (by linarith [(O2 0).nonneg (n+6*K)]) b0
    (f := fun _ => 1.6) (fun _ => by norm_num)
  have f1 : ∀ i < n+N+1, r1 i = r i ∧ w1 i = w i := fun i hi =>
    ⟨(ag2 i hi).1.trans (ag i (by omega)).1, (ag2 i hi).2.trans (ag i (by omega)).2⟩
  have f2 : ∀ j ≤ N, r1 (n+j) = r (n+j) ∧ w1 (n+j) = w (n+j) := fun j hj => f1 _ (by omega)
  have f3 : ∀ j ≤ N, r2 (n+N+1+j) = r (n+N+1+j) ∧ w2 (n+N+1+j) = w (n+N+1+j) :=
    fun j hj => ag _ (by omega)
  have f4 : ∀ j ≤ N, r2 (n+j) = r (n+j) := fun j hj => (ag _ (by omega)).1
  have fI : ∀ i ∈ I, r1 i = r i ∧ w1 i = w i := fun i hi => f1 i (by have := (hI i hi).1; omega)
  have q0 := q1 0
  rw [add_zero, f4 (6*K) (by omega)] at q0
  refine rest G' hs' s1 s2 hc eN hN O hw (I := I) (τ := τ) (n := n) (y := y)
    (fun i hi => by rw [← (f1 i (by omega)).1]; exact old i hi)
    (fun i hi => ⟨(hI i hi).1, by rw [← (fI i hi).1]; exact (hI i hi).2⟩)
    (fun i hi j hj hij => by rw [← (fI i hi).1, ← (fI j hj).1]; exact hd i hi j hj hij)
    (fun j hj => by rw [← (f2 j hj).1]; exact t1 j)
    (fun j hj i hij => by rw [← (f2 j hj).1, ← (f2 i (by omega)).1]; exact t2 i j hij)
    (fun j hj => by rw [← (f2 j hj).2]; exact tw j) hy hy'
    (fun k hk => by rw [← (f2 y hy).1, ← (f3 k hk).1]; exact b1 k)
    (fun k hk i hi => by rw [← (f3 k hk).1, ← (f3 i (by omega)).1]; exact b2 i k hi)
    (fun j hj hyj k hk => by
      rw [← (f3 k hk).1, ← f4 j hj]
      exact b3 (n+j) (by omega) (by rw [← (e2 j hj).1]; linarith [t2 y j hyj]) k)
    (fun k hk => by rw [← (f3 k hk).2]; exact bw k) q0
    (fun j hj h6 => by
      have := q3 (n+j) (by omega) (by
        rw [← f4 j hj, ← (e2 j hj).1, ← (e2 (6*K) (by omega)).1]; linarith [t2 _ _ h6]) 0
      rwa [add_zero] at this)
    (fun k hk => by
      have := q3 (n+N+1+k) (by omega) (by
        rw [← (f3 k hk).1, ← (e2 (6*K) (by omega)).1]
        linarith [(b1 k).1, (t1 y).1, (t1 (6*K)).2]) 0
      rwa [add_zero] at this)
    (by have := qw 0; rwa [add_zero] at this) ?_
  rw [← (f2 y hy).1, ← (f2 y hy).2, ← G'.done_congr f1]
  rwa [← Finset.sum_congr rfl fun i hi => (fI i hi).2]

end
end IntervalScheduling
