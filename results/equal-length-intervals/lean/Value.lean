import Filter

/-! The algorithm that follows a solution of a linear program on the passed jobs. -/

namespace IntervalScheduling
noncomputable section
open Classical

variable {r w : ℕ → ℝ} {m : ℕ → ℕ}

/-- Position of job `i` in `v`, counted from the oldest. -/
def pos (i : ℕ) (v : List ℕ) : ℕ := (v.filter fun j => decide (j < i)).length

theorem pos_new {i : ℕ} {v : List ℕ} (h : Sorted r (i :: v)) : pos i (i :: v) = v.length := by
  have : ∀ j ∈ v, decide (j < i) = true := fun j hj => by
    simpa using ((List.pairwise_cons.1 h).1 j hj).1
  simp [pos, List.filter_eq_self.2 this]

theorem pos_old {i j : ℕ} {v : List ℕ} (h : Sorted r (i :: v)) (hj : j ∈ v) :
    pos j (i :: v) = pos j v := by
  have : ¬ i < j := by have := ((List.pairwise_cons.1 h).1 j hj).1; omega
  simp [pos, this]

theorem pos_lt : ∀ {v : List ℕ}, Sorted r v → ∀ {j}, j ∈ v → pos j v < v.length
  | i :: v, h, j, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [pos_new h]; simp
    · rw [pos_old h hj]; have := pos_lt h.tail hj; simp; omega

theorem Sorted.notMem {i : ℕ} {v : List ℕ} (h : Sorted r (i :: v)) : i ∉ v := fun hi =>
  lt_irrefl _ ((List.pairwise_cons.1 h).1 i hi).1

theorem sum_pos (f : ℕ → ℝ) : ∀ {v : List ℕ}, Sorted r v →
    ∑ i ∈ v.toFinset, f (pos i v) = ∑ p ∈ Finset.range v.length, f p
  | [], _ => by simp
  | i :: v, h => by
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.notMem), pos_new h,
      List.length_cons, Finset.sum_range_succ, ← sum_pos f h.tail, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [pos_old h (List.mem_toFinset.1 hj)]

theorem wt_pos' : ∀ {v : List ℕ}, Sorted r v → ∀ {j}, j ∈ v → wt (word r m v) (pos j v) = m j
  | i :: v, h, j, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [pos_new h, word, ← word_length (r := r) (m := m) v, wt_new]
    · rw [pos_old h hj, word, wt_old (by rw [word_length]; exact pos_lt h.tail hj)]
      exact wt_pos' h.tail hj

theorem dead_pos {t : ℝ} {v : List ℕ} (h : Sorted r v) {j : ℕ} (hj : j ∈ v) (ht : t < r j + 1) :
    (dead r t v).length ≤ pos j v := by
  unfold dead pos
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun a ha hd => ?_
  simp only [decide_eq_true_eq] at hd ⊢
  by_contra! hc
  rcases hc.eq_or_lt with rfl | hc
  · linarith
  · have key : r j ≤ r a := by
      rw [Sorted, List.pairwise_iff_getElem] at h
      obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hj
      rcases lt_trichotomy x y with c | c | c
      · exact (h x y hx hy c).2
      · subst c; exact le_rfl
      · have := (h y x hy hx c).1; omega
    linarith

/-- `H` solves the linear program with value `s`. -/
def Solves (B N : ℕ) (s : ℝ) (H : Word → ℕ → ℝ) : Prop :=
  (∀ u p, 0 ≤ H u p) ∧
    ∀ x u, Legal B (x :: u) → (x :: u).length ≤ N →
      (∀ p < u.length, H (x :: u) p ≤ H u p) ∧
      (∀ p < x.1, H (x :: u) p = H u p) ∧
      ∑ p ∈ Finset.Ico x.1 (u.length + 1), H (x :: u) p ≤ s ∧
      (opt (x :: u) : ℝ) ≤ ∑ p ∈ Finset.range (u.length + 1), wt (x :: u) p * H (x :: u) p

namespace Sieve
variable {q B N : ℕ} (S : Sieve r w q B) (H : Word → ℕ → ℝ) (s : ℝ)

/-- Follow `H` on the passed jobs. Drop running jobs at a fresh start. -/
def mass : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, i =>
    if i ∈ S.run (n+1) then H (word r S.m (S.run (n+1))) (pos i (S.run (n+1))) / s
    else if r i + 1 ≤ r n then mass n i else 0

variable {H s}

theorem mass_run {n i : ℕ} (h : i ∈ S.run n) :
    S.mass H s n i = H (word r S.m (S.run n)) (pos i (S.run n)) / s := by
  cases n with
  | zero => simp [run] at h
  | succ n => rw [mass, ite_eq_left h]

theorem mass_nonneg (hH : Solves B N s H) (hs : 0 < s) : ∀ n i, 0 ≤ S.mass H s n i
  | 0, _ => le_rfl
  | n+1, i => by
    rw [mass]; split_ifs
    · exact div_nonneg (hH.1 _ _) hs.le
    · exact mass_nonneg hH hs n i
    · exact le_rfl

theorem run_kept : ∀ n, ∀ i ∈ S.run n, S.K i
  | 0, i, h => by simp [run] at h
  | n+1, i, h => by
    rw [run] at h
    split_ifs at h with h1 h2 h3
    · rw [List.mem_singleton] at h; exact h ▸ h1
    · rcases List.mem_cons.1 h with rfl | h
      · exact h1
      · exact run_kept n i h
    · exact run_kept n i h
    · exact run_kept n i h

theorem mass_kept : ∀ n i, ¬ S.K i → S.mass H s n i = 0
  | 0, _, _ => rfl
  | n+1, i, h => by
    rw [mass, ite_eq_right fun c => h (S.run_kept _ i c), mass_kept n i h, ite_self]

theorem run_cases (n : ℕ) : S.run (n+1) = S.run n ∨ (S.K n ∧ S.run (n+1) = n :: S.run n) ∨
    (S.K n ∧ S.Fresh n (S.run n) ∧ S.run (n+1) = [n]) := by
  rw [run]; split_ifs with h1 h2 h3
  · exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem _root_.IntervalScheduling.Ordered.init {n : ℕ} (O : Ordered r (n+1)) : Ordered r n :=
  ⟨O.nonneg, fun i j hij hj => O.mono i j hij (by omega)⟩

theorem mass_anti (hH : Solves B N s H) (hs : 0 < s) {n i : ℕ} (O : Ordered r (n+1)) (hi : i < n)
    (hN : (S.run (n+1)).length ≤ N) : S.mass H s (n+1) i ≤ S.mass H s n i := by
  by_cases h : i ∈ S.run (n+1)
  · rw [S.mass_run h]
    rcases S.run_cases n with e | ⟨-, e⟩ | ⟨-, -, e⟩
    · rw [e] at h ⊢; rw [S.mass_run h]
    · have I := S.inv (n+1) O
      rw [e] at h hN I ⊢
      have h' : i ∈ S.run n := (List.mem_cons.1 h).resolve_left (by omega)
      rw [S.mass_run h', pos_old I.sorted h']
      refine div_le_div_of_nonneg_right ?_ hs.le
      exact (hH.2 _ _ I.legal (by simpa [word, word_length] using hN)).1 _
        (by rw [word_length]; exact pos_lt I.sorted.tail h')
    · rw [e, List.mem_singleton] at h; omega
  · rw [mass, ite_eq_right h]; split_ifs
    · exact le_rfl
    · exact S.mass_nonneg hH hs n i

theorem mass_cap (hH : Solves B N s H) (hs : 0 < s) {n : ℕ} (O : Ordered r (n+1))
    (hN : (S.run (n+1)).length ≤ N) :
    ∑ i ∈ (Finset.range (n+1)).filter (fun i => r n < r i + 1), S.mass H s (n+1) i ≤ 1 := by
  have I := S.inv (n+1) O
  have zero : ∀ i ∈ (Finset.range (n+1)).filter (fun i => r n < r i + 1), i ∉ S.run (n+1) →
      S.mass H s (n+1) i = 0 := fun i hi h => by
    rw [mass, ite_eq_right h, ite_eq_right (not_le.2 (Finset.mem_filter.1 hi).2)]
  match hv : S.run (n+1) with
  | [] =>
    rw [Finset.sum_eq_zero fun i hi => zero i hi (by rw [hv]; simp)]; exact zero_le_one
  | j :: v =>
    rw [hv] at I hN zero
    have L := (hH.2 _ _ I.legal (by simpa [word, word_length] using hN)).2.2.1
    rw [word_length] at L
    set d := (dead r (r j) v).length
    let f : ℕ → ℝ := fun p => if d ≤ p then H (word r S.m (j :: v)) p / s else 0
    have f0 : ∀ p, 0 ≤ f p := fun p => by
      simp only [f]; split_ifs
      · exact div_nonneg (hH.1 _ _) hs.le
      · exact le_rfl
    have hj : r j ≤ r n := O.mono j n (by have := (I.mem j List.mem_cons_self).1; omega) (by omega)
    calc _ ≤ ∑ i ∈ (Finset.range (n+1)).filter (fun i => r n < r i + 1),
          if i ∈ (j :: v).toFinset then f (pos i (j :: v)) else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          by_cases h : i ∈ j :: v
          · rw [ite_eq_left (List.mem_toFinset.2 h), S.mass_run (by rw [hv]; exact h), hv]
            have hl : r j < r i + 1 := by linarith [(Finset.mem_filter.1 hi).2]
            have : d ≤ pos i (j :: v) := by
              have := dead_pos I.sorted h hl
              refine le_trans ?_ this
              exact (List.Sublist.filter _ (List.sublist_cons_self j v)).length_le
            simp only [f, ite_eq_left this]; exact le_rfl
          · rw [zero i hi h, ite_eq_right (by simpa using h)]
      _ ≤ ∑ i ∈ (j :: v).toFinset, f (pos i (j :: v)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.1 hi).2)
            fun i _ _ => f0 _
      _ = ∑ p ∈ Finset.range (v.length + 1), f p := sum_pos f I.sorted
      _ = (∑ p ∈ Finset.Ico d (v.length + 1), H (word r S.m (j :: v)) p) / s := by
          rw [Finset.sum_div, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
      _ ≤ 1 := by rw [div_le_one hs]; exact L

/-- The value on the current block. -/
theorem value_block (hH : Solves B N s H) (hs : 0 < s) {n : ℕ}
    (O : Ordered r n) (hN : (S.run n).length ≤ N) {j0 : ℕ} (hj0 : j0 ∈ S.run n) {J : Finset ℕ}
    (hJ : Apart r J) (h : ∀ i ∈ J, i < n ∧ S.K i ∧ S.β i = S.β j0) :
    ∑ i ∈ J, w i ≤ (1 + 1/(q:ℝ))^2 * s * ∑ i ∈ (S.run n).toFinset, w i * S.mass H s n i := by
  have I := S.inv n O
  have ne : S.run n ≠ [] := List.ne_nil_of_mem hj0
  have qp : (0:ℝ) < q := by exact_mod_cast S.q_pos
  set g := S.g (S.b j0) with hg
  have g0 : 0 < g := S.g_pos _
  set G := best r S.m (S.run n)
  -- the linear program covers the optimum of the passed jobs
  have cover : g * G ≤ s * ∑ i ∈ (S.run n).toFinset, w i * S.mass H s n i := by
    have c1 : (G : ℝ) ≤ ∑ i ∈ (S.run n).toFinset,
        S.m i * H (word r S.m (S.run n)) (pos i (S.run n)) := by
      have := sum_pos (fun p => wt (word r S.m (S.run n)) p * H (word r S.m (S.run n)) p) I.sorted
      rw [Finset.sum_congr rfl fun i hi => by
        rw [wt_pos' I.sorted (List.mem_toFinset.1 hi)]] at this
      rw [this]
      match hv : S.run n with
      | [] => exact absurd hv ne
      | j :: v =>
        rw [hv] at I hN
        have := (hH.2 _ _ I.legal (by simpa [word, word_length] using hN)).2.2.2
        rw [word_length] at this
        simp only [G, hv, best]
        exact this
    calc g * G ≤ g * ∑ i ∈ (S.run n).toFinset,
          S.m i * H (word r S.m (S.run n)) (pos i (S.run n)) := by gcongr
      _ = ∑ i ∈ (S.run n).toFinset,
          (S.m i * g) * H (word r S.m (S.run n)) (pos i (S.run n)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ (S.run n).toFinset, w i * H (word r S.m (S.run n)) (pos i (S.run n)) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hH.1 _ _)
          have hi := List.mem_toFinset.1 hi
          have := S.w_low i (I.mem i hi).2
          rwa [(I.same i hi j0 hj0).2] at this
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [S.mass_run (List.mem_toFinset.1 hi)]; field_simp
  -- jobs of the current band and of lower bands
  have band : ∀ i ∈ J, S.b i ≤ S.b j0 := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := h i hi
    obtain ⟨j, hj, h4⟩ := I.last i h1 h2
    have := I.same j hj j0 hj0
    rcases h4 with h4 | ⟨-, h4⟩
    · omega
    · rw [← this.2]; exact h4
  have card : (J.card : ℝ) ≤ q := by
    exact_mod_cast S.block_few J hJ (fun i hi j hj => (h i hi).2.2.trans (h j hj).2.2.symm)
      fun i hi => (h i hi).2.1
  let J1 := J.filter fun i => S.b i = S.b j0
  have tele : (q:ℝ)^2 * ∑ i ∈ J1, (S.m i : ℝ) ≤ (q:ℝ)^2 * G + J1.card * G := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i < n, r i + 1 ≤ t := by
      refine ⟨∑ i ∈ Finset.range n, (r i + 1), fun i hi => ?_⟩
      exact Finset.single_le_sum (f := fun i => r i + 1)
        (fun i _ => by have := O.nonneg i; positivity) (Finset.mem_range.2 hi)
    have := I.tele t J1 (hJ.sub (Finset.filter_subset _ _)) fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      obtain ⟨h3, h4, h5⟩ := h i h1
      exact ⟨h3, h4, ht i h3, fun j hj =>
        ⟨h5.trans (I.same j0 hj0 j hj).1, h2.trans (I.same j0 hj0 j hj).2⟩⟩
    rw [dead_all fun j hj => ht j (I.mem j hj).1] at this
    exact_mod_cast this
  have each : ∀ i ∈ J, w i ≤ (if S.b i = S.b j0 then S.m i * g else 0) + q * g := by
    intro i hi
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast S.q_pos
    split_ifs with c
    · have := S.w_high i (h i hi).2.1
      rw [c] at this; nlinarith
    · have := S.w_band i j0 (h i hi).2.1 (I.mem j0 hj0).2 (lt_of_le_of_ne (band i hi) c)
      linarith
  have large : (q:ℝ)^3 ≤ G := by exact_mod_cast I.large ne
  have c1 : (J1.card : ℝ) ≤ q :=
    le_trans (by exact_mod_cast Finset.card_filter_le _ _) card
  have G0 : (0:ℝ) ≤ G := Nat.cast_nonneg _
  have t1 : ∑ i ∈ J1, (S.m i : ℝ) ≤ G + G/q := by
    have : (q:ℝ)^2 * ∑ i ∈ J1, (S.m i : ℝ) ≤ (q:ℝ)^2 * (G + G/q) := by
      have e : (q:ℝ)^2 * (G + G/q) = (q:ℝ)^2 * G + q * G := by field_simp
      rw [e]; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have t2 : (q:ℝ) * q ≤ G/q := by rw [le_div_iff₀ qp]; nlinarith
  calc ∑ i ∈ J, w i ≤ ∑ i ∈ J, ((if S.b i = S.b j0 then S.m i * g else 0) + q * g) :=
        Finset.sum_le_sum each
    _ = (∑ i ∈ J1, (S.m i : ℝ)) * g + J.card * (q * g) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_mul]
    _ ≤ (G + G/q) * g + q * (q * g) := by gcongr
    _ = g * (G + G/q + q * q) := by ring
    _ ≤ g * (G + G/q + G/q) := by gcongr
    _ ≤ (1 + 1/(q:ℝ))^2 * (g * G) := by
        have : (1 + 1/(q:ℝ))^2 * (g * G) = g * (G + G/q + G/q) + g * G / q^2 := by
          field_simp; ring
        rw [this]; linarith [show 0 ≤ g * G / q^2 by positivity]
    _ ≤ (1 + 1/(q:ℝ))^2 * (s * ∑ i ∈ (S.run n).toFinset, w i * S.mass H s n i) := by gcongr
    _ = _ := by ring

/-- Kept jobs of blocks before the current one. -/
def early (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => S.K i ∧ ∀ j ∈ S.run n, S.β i < S.β j

theorem mem_early {n i : ℕ} : i ∈ S.early n ↔ i < n ∧ S.K i ∧ ∀ j ∈ S.run n, S.β i < S.β j := by
  simp [early]

theorem value_of_early (hH : Solves B N s H) (hs : 0 < s) (hw : ∀ i, 0 ≤ w i) {n : ℕ}
    (O : Ordered r n) (hN : (S.run n).length ≤ N)
    (E : ∀ J : Finset ℕ, Apart r J → J ⊆ S.early n →
      ∑ i ∈ J, w i ≤ (1 + 1/(q:ℝ))^2 * s * ∑ i ∈ S.early n, w i * S.mass H s n i)
    {J : Finset ℕ} (hJ : Apart r J) (h : ∀ i ∈ J, i < n ∧ S.K i) :
    ∑ i ∈ J, w i ≤ (1 + 1/(q:ℝ))^2 * s * ∑ i ∈ Finset.range n, w i * S.mass H s n i := by
  have I := S.inv n O
  have nn : ∀ i, 0 ≤ w i * S.mass H s n i := fun i =>
    mul_nonneg (hw i) (S.mass_nonneg hH hs n i)
  have k0 : 0 ≤ (1 + 1/(q:ℝ))^2 * s := by positivity
  rcases (S.run n).eq_nil_or_concat with hv | ⟨_, j0, hv⟩
  · have : J = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨j, hj, -⟩ := I.last i (h i hi).1 (h i hi).2
      rw [hv] at hj; simp at hj
    rw [this, Finset.sum_empty]
    exact mul_nonneg k0 (Finset.sum_nonneg fun i _ => nn i)
  · have hj0 : j0 ∈ S.run n := by rw [hv]; simp
    have p1 := E (J.filter fun i => i ∈ S.early n) (hJ.sub (Finset.filter_subset _ _))
      fun i hi => (Finset.mem_filter.1 hi).2
    have p2 := S.value_block hH hs O hN hj0 (J := J.filter fun i => ¬ i ∈ S.early n)
      (hJ.sub (Finset.filter_subset _ _)) fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
        obtain ⟨h3, h4⟩ := h i h1
        refine ⟨h3, h4, ?_⟩
        obtain ⟨j, hj, h5⟩ := I.last i h3 h4
        have e := (I.same j hj j0 hj0).1
        rcases h5 with h5 | h5
        · exfalso; exact h2 (S.mem_early.2 ⟨h3, h4, fun j' hj' => by
            rw [(I.same j' hj' j hj).1]; exact h5⟩)
        · rw [h5.1, e]
    have dis : Disjoint (S.early n) (S.run n).toFinset := Finset.disjoint_left.2 fun i hi hi' =>
      lt_irrefl _ ((S.mem_early.1 hi).2.2 i (List.mem_toFinset.1 hi'))
    have sub : S.early n ∪ (S.run n).toFinset ⊆ Finset.range n := Finset.union_subset
      (Finset.filter_subset _ _) fun i hi =>
        Finset.mem_range.2 (I.mem i (List.mem_toFinset.1 hi)).1
    have tot := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => w i * S.mass H s n i) sub
      fun i _ _ => nn i
    rw [Finset.sum_union dis] at tot
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => i ∈ S.early n)]
    nlinarith [mul_le_mul_of_nonneg_left tot k0]

/-- The value on every block. -/
theorem value (hH : Solves B N s H) (hs : 0 < s) (hw : ∀ i, 0 ≤ w i) : ∀ n, Ordered r n →
    (∀ k ≤ n, (S.run k).length ≤ N) → ∀ J : Finset ℕ, Apart r J → J ⊆ S.early n →
      ∑ i ∈ J, w i ≤ (1 + 1/(q:ℝ))^2 * s * ∑ i ∈ S.early n, w i * S.mass H s n i
  | 0, _, _, J, _, h => by
    have : S.early 0 = ∅ := by simp [early]
    rw [this] at h ⊢; rw [Finset.subset_empty.1 h]; simp
  | n+1, O, hN, J, hJ, h => by
    have ih := value hH hs hw n O.init fun k hk => hN k (by omega)
    have I := S.inv n O.init
    have I' := S.inv (n+1) O
    have k0 : 0 ≤ (1 + 1/(q:ℝ))^2 * s := by positivity
    have rn : ∀ j < n+1, r j ≤ r n := fun j hj => O.mono j n (by omega) (by omega)
    have nn : ∀ i, 0 ≤ w i * S.mass H s (n+1) i := fun i =>
      mul_nonneg (hw i) (S.mass_nonneg hH hs (n+1) i)
    -- an early job has ended, so its probability no longer changes
    have keep : ∀ i ∈ S.early (n+1), ∀ j ∈ S.run (n+1),
        S.mass H s (n+1) i = S.mass H s n i := by
      intro i hi j hj
      obtain ⟨-, h2, h3⟩ := S.mem_early.1 hi
      have : i ∉ S.run (n+1) := fun c => lt_irrefl _ (h3 i c)
      have e := S.block_apart i j h2 (I'.mem j hj).2 (h3 j hj)
      rw [mass, ite_eq_right this, ite_eq_left (e.trans (rn j (I'.mem j hj).1))]
    have notn : ∀ i ∈ S.early (n+1), ∀ j ∈ S.run (n+1), i < n := by
      intro i hi j hj
      obtain ⟨h1, -, h3⟩ := S.mem_early.1 hi
      have : i ≠ n := by
        rintro rfl
        have := S.block_mono j i (rn j (I'.mem j hj).1)
        have := h3 j hj; omega
      omega
    by_cases hne : S.run (n+1) = []
    · have : J = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        obtain ⟨h1, h2, -⟩ := S.mem_early.1 (h hi)
        obtain ⟨j, hj, -⟩ := I'.last i h1 h2
        rw [hne] at hj; simp at hj
      rw [this, Finset.sum_empty]
      exact mul_nonneg k0 (Finset.sum_nonneg fun i _ => nn i)
    obtain ⟨j', hj'⟩ := List.exists_mem_of_ne_nil _ hne
    by_cases same : ∃ j ∈ S.run n, S.β j = S.β j'
    · -- the block goes on
      obtain ⟨j, hj, e⟩ := same
      have a : S.early (n+1) ⊆ S.early n := fun i hi => S.mem_early.2
        ⟨notn i hi j' hj', (S.mem_early.1 hi).2.1, fun k hk => by
          rw [(I.same k hk j hj).1, e]; exact (S.mem_early.1 hi).2.2 j' hj'⟩
      have b : S.early n ⊆ S.early (n+1) := fun i hi => by
        obtain ⟨h1, h2, h3⟩ := S.mem_early.1 hi
        exact S.mem_early.2 ⟨by omega, h2, fun k hk => by
          rw [(I'.same k hk j' hj').1, ← e]; exact h3 j hj⟩
      have eq : S.early (n+1) = S.early n := Finset.Subset.antisymm a b
      refine (ih J hJ (h.trans a)).trans_eq ?_
      rw [eq]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [keep i (b hi) j' hj']
    · -- a new block begins
      push Not at same
      have lt : ∀ j ∈ S.run n, S.β j < S.β j' := by
        rcases S.run_cases n with c | ⟨-, c⟩ | ⟨-, -, c⟩
        · intro j _; exact absurd rfl (same j' (c ▸ hj'))
        · intro j hj
          exact absurd (I'.same j (by rw [c]; exact List.mem_cons_of_mem _ hj) j' hj').1 (same j hj)
        · intro j hj
          rw [c, List.mem_singleton] at hj'
          have := S.block_mono j j' (by
            rw [hj']; exact rn j (by have := (I.mem j hj).1; omega))
          exact lt_of_le_of_ne this (same j hj)
      have V := S.value_of_early hH hs hw O.init (hN n (by omega)) ih hJ fun i hi =>
        ⟨notn i (h hi) j' hj', (S.mem_early.1 (h hi)).2.1⟩
      refine V.trans (mul_le_mul_of_nonneg_left ?_ k0)
      have all : ∀ i < n, S.K i → i ∈ S.early (n+1) := fun i hi hK => by
        obtain ⟨j, hj, h4⟩ := I.last i hi hK
        refine S.mem_early.2 ⟨by omega, hK, fun k hk => ?_⟩
        rw [(I'.same k hk j' hj').1]
        have := lt j hj
        rcases h4 with h4 | ⟨h4, -⟩ <;> omega
      calc _ = ∑ i ∈ (Finset.range n).filter S.K, w i * S.mass H s n i := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with c
            · rfl
            · rw [S.mass_kept n i c, mul_zero]
        _ = ∑ i ∈ (Finset.range n).filter S.K, w i * S.mass H s (n+1) i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
            rw [keep i (all i (Finset.mem_range.1 h1) h2) j' hj']
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => nn i
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
            exact all i (Finset.mem_range.1 h1) h2

end Sieve
end
end IntervalScheduling
