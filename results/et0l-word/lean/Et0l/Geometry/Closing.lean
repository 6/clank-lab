import Et0l.Geometry.Realization

/-!
# Closing up the exterior, and ranks

Steps 1 to 3 of the proof of Proposition E.2. The set of outer vertices is closed up in rounds:
each round adds all outer walks of length at most `1` between different components.
-/

namespace Et0l.Routing

open SimpleGraph

variable {V : Type} {Y : SimpleGraph V} {len : Sym2 V → ℚ}

/-! ### Lengths of walks -/

@[simp] lemma walkLen_nil (u : V) : walkLen len (Walk.nil : Y.Walk u u) = 0 := by simp [walkLen]

@[simp] lemma walkLen_cons {u v x : V} (h : Y.Adj u v) (w : Y.Walk v x) :
    walkLen len (.cons h w) = len s(u, v) + walkLen len w := by simp [walkLen]

@[simp] lemma walkLen_append {u v x : V} (w : Y.Walk u v) (w' : Y.Walk v x) :
    walkLen len (w.append w') = walkLen len w + walkLen len w' := by
  simp [walkLen, Walk.edges_append]

@[simp] lemma walkLen_reverse {u v : V} (w : Y.Walk u v) :
    walkLen len w.reverse = walkLen len w := by
  simp [walkLen, Walk.edges_reverse, List.sum_reverse]

lemma walkLen_nonneg (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e) {u v : V} (w : Y.Walk u v) :
    0 ≤ walkLen len w := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact hn e (w.edges_subset_edgeSet he)

lemma Near.refl (u : V) : Near Y len 0 u u := ⟨.nil, by simp⟩

lemma Near.symm {r : ℚ} {u v : V} (h : Near Y len r u v) : Near Y len r v u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa using hw⟩

lemma Near.trans {r s : ℚ} {u v x : V} (h : Near Y len r u v) (h' : Near Y len s v x) :
    Near Y len (r + s) u x := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by simpa using add_le_add hw hw'⟩

lemma Near.mono {r s : ℚ} {u v : V} (h : Near Y len r u v) (hrs : r ≤ s) : Near Y len s u v := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans hrs⟩

lemma near_support (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e) {r : ℚ} {u v x : V} (w : Y.Walk u v)
    (hw : walkLen len w ≤ r) (hx : x ∈ w.support) : Near Y len r u x ∧ Near Y len r x v := by
  classical
  have h := congrArg (walkLen len) (w.take_spec hx)
  rw [walkLen_append] at h
  have h1 := walkLen_nonneg hn (w.takeUntil x hx)
  have h2 := walkLen_nonneg hn (w.dropUntil x hx)
  exact ⟨⟨w.takeUntil x hx, by linarith⟩, ⟨w.dropUntil x hx, by linarith⟩⟩

/-! ### Counting -/

lemma ball_finset {δ : ℕ} (hδ : ∀ v, (Y.neighborSet v).encard ≤ δ) (n : ℕ) :
    ∀ c, ∃ F : Finset V, F.card ≤ (δ + 1) ^ n ∧ ∀ t, ∀ w : Y.Walk c t, w.length ≤ n → t ∈ F := by
  classical
  have nb : ∀ v, ∃ F : Finset V, F.card ≤ δ + 1 ∧ v ∈ F ∧ ∀ x, Y.Adj v x → x ∈ F := by
    intro v
    have hf : (Y.neighborSet v).Finite := Set.finite_of_encard_le_coe (hδ v)
    refine ⟨insert v hf.toFinset, (Finset.card_insert_le _ _).trans ?_, by simp, fun x hx => ?_⟩
    · have := hδ v
      rw [hf.encard_eq_coe_toFinset_card] at this
      have := Nat.cast_le.1 this
      omega
    · simp [hx]
  choose nb hnb hself hadj using nb
  induction n with
  | zero =>
    intro c
    refine ⟨{c}, by simp, fun t w hw => ?_⟩
    simp [Walk.eq_of_length_eq_zero (Nat.le_zero.1 hw)]
  | succ n ih =>
    intro c
    choose F hF hF' using ih
    refine ⟨(nb c).biUnion F, ?_, fun t w hw => ?_⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => hF x).trans ?_
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (hnb c)
    · rw [Finset.mem_biUnion]
      cases w with
      | nil => exact ⟨c, hself c, hF' c _ .nil (by simp)⟩
      | cons h p => exact ⟨_, hadj c _ h, hF' _ _ p (by simpa using hw)⟩

lemma length_mul_le {lam : ℚ} {u v : V} (w : Y.Walk u v)
    (h : ∀ x ∈ w.support, ∀ y, Y.Adj x y → lam ≤ len s(x, y)) :
    w.length * lam ≤ walkLen len w := by
  induction w with
  | nil => simp
  | cons hu p ih =>
    have h1 := h _ (by simp) _ hu
    have h2 := ih fun x hx => h x (by simp [hx])
    rw [walkLen_cons, Walk.length_cons]
    push_cast
    linarith

/-- The bound for the number of components near a vertex of rank `m`. -/
noncomputable def bnd (L δ : ℕ) (lam : ℚ) (c p m : ℕ) : ℕ :=
  c * (2 * m + L + 1) ^ p * (δ + 1) ^ ⌊(L : ℚ) / lam⌋₊

lemma exists_threshold (L δ : ℕ) (lam : ℚ) (c p : ℕ) :
    ∃ N, ∀ m ≥ N, bnd L δ lam c p m < 2 ^ m := by
  set B := c * (L + 3) ^ p * (δ + 1) ^ ⌊(L : ℚ) / lam⌋₊ with hB
  have h := tendsto_pow_const_div_const_pow_of_one_lt p (one_lt_two (α := ℝ))
  have h1 : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ p / 2 ^ m < 1 / (B + 1) :=
    h.eventually_lt_const (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max N 1, fun m hm => ?_⟩
  have h2 := hN m ((le_max_left _ _).trans hm)
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : m ^ p * (B + 1) < 2 ^ m := by
    have : (m : ℝ) ^ p * (B + 1) < 2 ^ m := by simpa using h2
    exact_mod_cast this
  refine lt_of_le_of_lt ?_ h3
  have h4 : (2 * m + L + 1) ^ p ≤ ((L + 3) * m) ^ p := Nat.pow_le_pow_left (by nlinarith) p
  calc bnd L δ lam c p m ≤ c * ((L + 3) * m) ^ p * (δ + 1) ^ ⌊(L : ℚ) / lam⌋₊ := by
        unfold bnd; gcongr
    _ = m ^ p * B := by rw [hB, mul_pow]; ring
    _ ≤ m ^ p * (B + 1) := by gcongr; omega

noncomputable def threshold (L δ : ℕ) (lam : ℚ) (c p : ℕ) : ℕ :=
  (exists_threshold L δ lam c p).choose

lemma lt_threshold {L δ : ℕ} {lam : ℚ} {c p m : ℕ} (h : 2 ^ m ≤ bnd L δ lam c p m) :
    m < threshold L δ lam c p := by
  by_contra h'
  exact absurd ((exists_threshold L δ lam c p).choose_spec m (not_lt.1 h')) (not_lt.2 h)

lemma count {C Ω : Set V} {δ σ : ℕ} {lam : ℚ} {c p L : ℕ}
    (hδ : ∀ v, (Y.neighborSet v).encard ≤ δ) (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e)
    (hloc : Local Y len C Ω σ lam c p) {y : V} {ρ m : ℕ} (hy : ∃ o ∈ Ω, Near Y len ρ o y)
    (hσ : ρ + (2 * m + L) ≤ σ) (T : Finset V)
    (hT : ∀ t ∈ T, Near Y len (m + m) y t ∧ ∃ x ∈ C, Near Y len L x t) :
    T.card ≤ bnd L δ lam c p m := by
  classical
  obtain ⟨o, ho, hoy⟩ := hy
  have hpoly := hloc.poly y ⟨o, ho, hoy.mono (by exact_mod_cast (by omega : ρ ≤ σ))⟩
    (2 * m + L) (by omega)
  have hf := Set.finite_of_encard_le_coe hpoly
  rw [hf.encard_eq_coe_toFinset_card] at hpoly
  have hcard := Nat.cast_le.1 hpoly
  choose F hF hF' using ball_finset hδ ⌊(L : ℚ) / lam⌋₊
  have hsub : T ⊆ hf.toFinset.biUnion F := by
    intro t ht
    obtain ⟨h1, x, hx, h2⟩ := hT t ht
    obtain ⟨w, hw⟩ := h2
    rw [Finset.mem_biUnion]
    refine ⟨x, ?_, hF' x t w ?_⟩
    · rw [Set.Finite.mem_toFinset]
      refine ⟨hx, (h1.trans (Near.symm ⟨w, hw⟩)).mono ?_⟩
      push_cast
      linarith
    · have h3 := length_mul_le (len := len) (lam := lam) w fun z hz x' hx' => by
        refine hloc.lam_le z ⟨o, ho, ((hoy.trans h1).trans
          (near_support hn w hw hz).2.symm).mono ?_⟩ x' hx'
        have : ((ρ + (2 * m + L) : ℕ) : ℚ) ≤ σ := by exact_mod_cast hσ
        push_cast at this
        linarith
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hloc.lam_pos]
      exact h3.trans hw
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => hF x).trans ?_
  exact Nat.mul_le_mul_right _ hcard

/-! ### The rounds -/

section Rounds

variable (Y len) (O E₀ : Set V)

/-- An outer walk of length at most `1` between two components of `S`. -/
structure Link (S : Set V) (q q' : V) (w : Y.Walk q q') : Prop where
  left : q ∈ S
  right : q' ∈ S
  not_jn : ¬ Jn Y S q q'
  short : walkLen len w ≤ 1
  outer : ∀ x ∈ w.support, x ∈ O

/-- The set after `k` rounds. -/
def rd : ℕ → Set V
  | 0 => E₀
  | k + 1 => rd k ∪ {y | ∃ q q', ∃ w : Y.Walk q q', Link Y len O (rd k) q q' w ∧ y ∈ w.support}

/-- `y` has rank at most `n`. -/
inductive Rk : ℕ → V → Prop
  | zero (n : ℕ) {y : V} : y ∈ E₀ → Rk n y
  | step {n k : ℕ} {y q q' : V} {w : Y.Walk q q'} : y ∉ rd Y len O E₀ k →
      Link Y len O (rd Y len O E₀ k) q q' w → y ∈ w.support → Rk n q → Rk (n + 1) y

variable {Y len O E₀}

lemma Link.symm {S : Set V} {q q' : V} {w : Y.Walk q q'} (h : Link Y len O S q q' w) :
    Link Y len O S q' q w.reverse :=
  ⟨h.right, h.left, fun h' => h.not_jn h'.symm, by simpa using h.short,
    by simpa using h.outer⟩

lemma rd_succ (k : ℕ) : rd Y len O E₀ k ⊆ rd Y len O E₀ (k + 1) := fun _ h => .inl h

lemma rd_mono {j k : ℕ} (h : j ≤ k) : rd Y len O E₀ j ⊆ rd Y len O E₀ k :=
  monotone_nat_of_le_succ (f := rd Y len O E₀) rd_succ h

lemma Link.sub {k : ℕ} {q q' : V} {w : Y.Walk q q'} (h : Link Y len O (rd Y len O E₀ k) q q' w) :
    ∀ x ∈ w.support, x ∈ rd Y len O E₀ (k + 1) := fun _ hx => .inr ⟨q, q', w, h, hx⟩

lemma rd_outer (hE : E₀ ⊆ O) (k : ℕ) : rd Y len O E₀ k ⊆ O := by
  induction k with
  | zero => exact hE
  | succ k ih =>
    rintro y (h | ⟨q, q', w, h, hy⟩)
    · exact ih h
    · exact h.outer y hy

/-- The final set. -/
def rdU (Y : SimpleGraph V) (len : Sym2 V → ℚ) (O E₀ : Set V) : Set V := ⋃ k, rd Y len O E₀ k

lemma rd_sub (k : ℕ) : rd Y len O E₀ k ⊆ rdU Y len O E₀ := Set.subset_iUnion _ k

/-- Step 1: two vertices of the final set on a short outer walk lie in one component. -/
lemma rdU_closed {u v : V} (hu : u ∈ rdU Y len O E₀) (hv : v ∈ rdU Y len O E₀) (w : Y.Walk u v)
    (hw : walkLen len w ≤ 1) (ho : ∀ x ∈ w.support, x ∈ O) : Jn Y (rdU Y len O E₀) u v := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hv
  have h1 := rd_mono (le_max_left i j) hi
  have h2 := rd_mono (le_max_right i j) hj
  by_cases h : Jn Y (rd Y len O E₀ (max i j)) u v
  · exact h.mono (rd_sub _)
  · have hl : Link Y len O (rd Y len O E₀ (max i j)) u v w := ⟨h1, h2, h, hw, ho⟩
    exact ⟨w, fun x hx => rd_sub _ (hl.sub x hx)⟩

lemma Rk.succ {n : ℕ} {y : V} (h : Rk Y len O E₀ n y) : Rk Y len O E₀ (n + 1) y := by
  induction h with
  | zero n h => exact .zero _ h
  | step h1 h2 h3 _ ih => exact .step h1 h2 h3 ih

lemma Rk.mono {n m : ℕ} {y : V} (h : Rk Y len O E₀ n y) (hnm : n ≤ m) : Rk Y len O E₀ m y := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- A new vertex has two parents. -/
lemma exists_link {k : ℕ} {y : V} (hy : y ∈ rd Y len O E₀ k) (h0 : y ∉ E₀) :
    ∃ j < k, y ∉ rd Y len O E₀ j ∧ ∃ q q', ∃ w : Y.Walk q q',
      Link Y len O (rd Y len O E₀ j) q q' w ∧ y ∈ w.support := by
  induction k with
  | zero => exact absurd hy h0
  | succ k ih =>
    by_cases h : y ∈ rd Y len O E₀ k
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, by omega, h'⟩
    · rcases hy with hy | hy
      · exact absurd hy h
      · exact ⟨k, by omega, h, hy⟩

/-- The way from a vertex on a link to its first end. -/
lemma Link.near (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e) {S : Set V} {q q' y : V} {w : Y.Walk q q'}
    (h : Link Y len O S q q' w) (hy : y ∈ w.support) : Near Y len 1 y q :=
  (near_support hn w h.short hy).1.symm

lemma jn_support {S : Set V} {q q' y : V} (w : Y.Walk q q') (h : ∀ x ∈ w.support, x ∈ S)
    (hy : y ∈ w.support) : Jn Y S y q := by
  classical
  exact Jn.symm ⟨w.takeUntil y hy, fun x hx => h x (w.support_takeUntil_subset_support hy hx)⟩

/-- From a vertex of rank at most `n` one gets to `E₀` within `n`. -/
lemma Rk.descend (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e) {n : ℕ} {y : V} (h : Rk Y len O E₀ n y) :
    ∀ k, y ∈ rd Y len O E₀ k → ∃ t ∈ E₀, Jn Y (rd Y len O E₀ k) y t ∧ Near Y len n y t := by
  induction h with
  | @zero n y h =>
    exact fun k hk => ⟨y, h, Jn.refl hk, (Near.refl y).mono (Nat.cast_nonneg n)⟩
  | @step n j y q q' w h1 h2 h3 _ ih =>
    intro k hk
    have hjk : j + 1 ≤ k := by
      by_contra h
      exact h1 (rd_mono (by omega) hk)
    obtain ⟨t, ht, h4, h5⟩ := ih j h2.left
    refine ⟨t, ht, ?_, ((h2.near hn h3).trans h5).mono (by push_cast; linarith)⟩
    exact ((jn_support w h2.sub h3).trans (h4.mono (rd_succ j))).mono (rd_mono hjk)

/-- Step 2: a vertex of rank at least `m` has `2 ^ m` different components of `E₀` nearby. -/
lemma branch (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e) (μ : ℕ) : ∀ (m k : ℕ) (y : V),
    y ∈ rd Y len O E₀ k →
    (∀ z ∈ rd Y len O E₀ k, Near Y len m y z → Rk Y len O E₀ μ z) →
    (∀ n < m, ¬ Rk Y len O E₀ n y) →
    ∃ T : Finset V, T.card = 2 ^ m ∧
      ∀ t ∈ T, t ∈ E₀ ∧ Jn Y (rd Y len O E₀ k) y t ∧ Near Y len (m + μ) y t := by
  classical
  intro m
  induction m with
  | zero =>
    intro k y hy hμ _
    obtain ⟨t, ht, h1, h2⟩ := (hμ y hy ((Near.refl y).mono (by simp))).descend hn k hy
    exact ⟨{t}, by simp, by simpa using ⟨ht, h1, h2⟩⟩
  | succ m ih =>
    intro k y hy hμ hr
    have h0 : y ∉ E₀ := fun h => hr 0 (by omega) (.zero 0 h)
    obtain ⟨j, hj, hyj, q, q', w, hl, hyw⟩ := exists_link hy h0
    have side : ∀ {q q' : V} {w : Y.Walk q q'}, Link Y len O (rd Y len O E₀ j) q q' w →
        y ∈ w.support → ∃ T : Finset V, T.card = 2 ^ m ∧ ∀ t ∈ T, t ∈ E₀ ∧
          Jn Y (rd Y len O E₀ j) q t ∧ Jn Y (rd Y len O E₀ k) y t ∧
          Near Y len ((m + 1 : ℕ) + μ) y t := by
      intro q q' w hl hyw
      have hyq := hl.near hn hyw
      obtain ⟨T, hT, hT'⟩ := ih j q hl.left
        (fun z hz hqz => hμ z (rd_mono hj.le hz) ((hyq.trans hqz).mono (by push_cast; linarith)))
        (fun n hnm hq => hr (n + 1) (by omega) (.step hyj hl hyw hq))
      refine ⟨T, hT, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hT' t ht
      refine ⟨h1, h2, ?_, (hyq.trans h3).mono (by push_cast; linarith)⟩
      exact ((jn_support w hl.sub hyw).trans (h2.mono (rd_succ j))).mono (rd_mono hj)
    obtain ⟨T, hT, hT'⟩ := side hl hyw
    obtain ⟨T₂, hT₂, hT₂'⟩ := side hl.symm (by simpa using hyw)
    have hd : Disjoint T T₂ := by
      rw [Finset.disjoint_left]
      intro t ht ht₂
      exact hl.not_jn ((hT' t ht).2.1.trans (hT₂' t ht₂).2.1.symm)
    refine ⟨T ∪ T₂, by rw [Finset.card_union_of_disjoint hd, hT, hT₂]; ring, fun t ht => ?_⟩
    rcases Finset.mem_union.1 ht with h | h
    · exact ⟨(hT' t h).1, (hT' t h).2.2⟩
    · exact ⟨(hT₂' t h).1, (hT₂' t h).2.2⟩

/-- The bound for all ranks. -/
lemma rank_global (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e) {C : Set V} {δ : ℕ} {lam : ℚ} {c p L : ℕ}
    (hδ : ∀ v, (Y.neighborSet v).encard ≤ δ) (hloc : ∀ σ, Local Y len C Set.univ σ lam c p)
    (hC : ∀ t ∈ E₀, ∃ x ∈ C, Near Y len L x t) :
    ∀ k, ∀ y ∈ rd Y len O E₀ k, Rk Y len O E₀ (threshold L δ lam c p) y := by
  set N := threshold L δ lam c p with hN
  intro k
  induction k with
  | zero => exact fun y hy => .zero _ hy
  | succ k ih =>
    have h1 : ∀ y ∈ rd Y len O E₀ (k + 1), Rk Y len O E₀ (N + 1) y := by
      intro y hy
      by_cases h : y ∈ rd Y len O E₀ k
      · exact (ih y h).succ
      · rcases hy with hy | ⟨q, q', w, hl, hyw⟩
        · exact absurd hy h
        · exact .step h hl hyw (ih q hl.left)
    intro y hy
    by_contra hr
    obtain ⟨T, hT, hT'⟩ := branch hn (N + 1) (N + 1) (k + 1) y hy (fun z hz _ => h1 z hz)
      (fun n hn' h => hr (h.mono (by omega)))
    have h2 := count (L := L) (ρ := 0) (m := N + 1) hδ hn (hloc (0 + (2 * (N + 1) + L)))
      ⟨y, trivial, by simpa using Near.refl y⟩ le_rfl T
      (fun t ht => ⟨(hT' t ht).2.2, hC t (hT' t ht).1⟩)
    rw [hT] at h2
    have := lt_threshold h2
    omega

/-- Step 3: the bound for ranks near `Ω`. -/
lemma rank_local (hn : ∀ e ∈ Y.edgeSet, 0 ≤ len e) {C Ω : Set V} {δ σ : ℕ} {lam : ℚ} {c p L : ℕ}
    (hδ : ∀ v, (Y.neighborSet v).encard ≤ δ) (hloc : Local Y len C Ω σ lam c p)
    (hC : ∀ t ∈ E₀, ∃ x ∈ C, Near Y len L x t) (M : ℕ)
    (hM : ∀ k, ∀ y ∈ rd Y len O E₀ k, Rk Y len O E₀ M y) :
    ∀ (i ρ k : ℕ) (y : V), y ∈ rd Y len O E₀ k → (∃ o ∈ Ω, Near Y len ρ o y) →
      ρ + i * (2 * M + L) ≤ σ → Rk Y len O E₀ (max (threshold L δ lam c p) (M - i)) y := by
  set N := threshold L δ lam c p with hN
  intro i
  induction i with
  | zero => exact fun ρ k y hy _ _ => (hM k y hy).mono (by simp)
  | succ i ih =>
    intro ρ k y hy ho hσ
    rw [Nat.succ_mul] at hσ
    rcases le_or_gt (M - i) N with h | h
    · exact (ih ρ k y hy ho (by omega)).mono (by omega)
    · obtain ⟨μ, hμ⟩ : ∃ μ, μ = M - i := ⟨_, rfl⟩
      rw [← hμ] at h
      by_contra hr
      obtain ⟨o, ho, hoy⟩ := ho
      obtain ⟨T, hT, hT'⟩ := branch hn μ μ k y hy
        (fun z hz hyz => (ih (ρ + μ) k z hz
          ⟨o, ho, (hoy.trans hyz).mono (by push_cast; linarith)⟩ (by omega)).mono (by omega))
        (fun n hn' h' => hr (h'.mono (by omega)))
      have h2 := count (L := L) (ρ := ρ) (m := μ) hδ hn hloc ⟨o, ho, hoy⟩ (by omega) T
        (fun t ht => ⟨(hT' t ht).2.2, hC t (hT' t ht).1⟩)
      rw [hT] at h2
      have := lt_threshold h2
      omega

end Rounds

end Et0l.Routing
