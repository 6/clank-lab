import Et0l.Plane.Grid

/-! # Pieces of the word in the plane -/

namespace Et0l.Plane

variable {ℓ N R : ℕ} {s : ℕ → ℤ}

/-- the conditions on the parameters -/
structure Par (ℓ N R : ℕ) (s : ℕ → ℤ) : Prop where
  sgn : ∀ i, s i = 1 ∨ s i = -1
  pos : 0 < ℓ
  R4 : 4 ≤ R
  Rl : 4 * ℓ ≤ R
  N3 : 3 ≤ N
  Nl : ℓ * (R + 2) ≤ N

theorem H_add {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    H ℓ N R s a c = H ℓ N R s a b + H ℓ N R s b c := (Finset.sum_Ico_consecutive _ h h').symm
theorem Hn_add {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    Hn ℓ N R s a c = Hn ℓ N R s a b + Hn ℓ N R s b c := (Finset.sum_Ico_consecutive _ h h').symm
theorem Ve_add {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    Ve ℓ N R s a c = Ve ℓ N R s a b + Ve ℓ N R s b c := (Finset.sum_Ico_consecutive _ h h').symm

theorem H_le (a b : ℕ) : |H ℓ N R s a b| ≤ Hn ℓ N R s a b := Finset.abs_sum_le_sum_abs _ _

theorem Hn_mono {a b a' b' : ℕ} (h : a' ≤ a) (h' : b ≤ b') : Hn ℓ N R s a b ≤ Hn ℓ N R s a' b' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h h') fun _ _ _ => abs_nonneg _

theorem Hn_nonneg (a b : ℕ) : 0 ≤ Hn ℓ N R s a b := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Hn_tail {a b : ℕ} (h : o N R ℓ ≤ a) : Hn ℓ N R s a b = 0 := by
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [w_tail (h.trans (Finset.mem_Ico.1 ht).1)]; rfl

theorem vy_nonneg {t : ℕ} (h : t < o N R ℓ) : 0 ≤ vy (w ℓ N R s t) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_block_of_lt h
  rw [w_block hi h1 h2, lett_vy]; split_ifs <;> simp

theorem Ve_mono {a b a' b' : ℕ} (h : a' ≤ a) (h' : b ≤ b') (hb : b' ≤ o N R ℓ) :
    Ve ℓ N R s a b ≤ Ve ℓ N R s a' b' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h h') fun _ ht _ =>
    vy_nonneg ((Finset.mem_Ico.1 ht).2.trans_le hb)

theorem o_succ (i : ℕ) : o N R i ≤ o N R (i + 1) := Nat.le_add_right _ _

namespace Par
variable (hp : Par ℓ N R s)
include hp

theorem N0 : 0 < N := by have := hp.N3; omega

theorem Hn_block {i : ℕ} (hi : i < ℓ) : Hn ℓ N R s (o N R i) (o N R (i + 1)) = N := by
  obtain ⟨c, h1, -, -, -, h5⟩ := block_part (N := N) hp.sgn hi le_rfl (o_succ i) le_rfl
  rw [h1, h5 rfl rfl]

theorem H_block {i : ℕ} (hi : i < ℓ) : H ℓ N R s (o N R i) (o N R (i + 1)) = s i * N := by
  obtain ⟨c, -, h2, -, -, h5⟩ := block_part (N := N) hp.sgn hi le_rfl (o_succ i) le_rfl
  rw [h2, h5 rfl rfl]

theorem H_blocks {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ℓ) :
    H ℓ N R s (o N R i) (o N R j) = N * ∑ t ∈ Finset.Ico i j, s t := by
  induction j, hij using Nat.le_induction with
  | base => simp [H]
  | succ j hij ih =>
    rw [H_add (o_mono hij) (o_succ j), ih (by omega), hp.H_block (by omega),
      Finset.sum_Ico_succ_top hij]; ring

theorem Hn_total (b : ℕ) : Hn ℓ N R s 0 b ≤ ℓ * N := by
  have key : ∀ j ≤ ℓ, Hn ℓ N R s 0 (o N R j) = j * N := by
    intro j
    induction j with
    | zero => intro _; simp [Hn, o]
    | succ j ih =>
      intro hj
      rw [Hn_add (Nat.zero_le _) (o_succ j), ih (by omega), hp.Hn_block (by omega)]
      push_cast; ring
  rcases le_total b (o N R ℓ) with h | h
  · rw [← key ℓ le_rfl]; exact Hn_mono le_rfl h
  · rw [Hn_add (Nat.zero_le _) h, key ℓ le_rfl, Hn_tail le_rfl, add_zero]

theorem r_pos (i : ℕ) : (0 : ℤ) < r R i := by
  have : 0 < R := by have := hp.R4; omega
  unfold r; positivity

theorem r_mul {i j : ℕ} (h : i < j) : (R : ℤ) * r R i ≤ r R j := by
  have h1 : R * R ^ (i + 1) ≤ R ^ (j + 1) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by have := hp.R4; omega) (by omega)
  unfold r; exact_mod_cast h1

theorem r_mono {i j : ℕ} (h : i ≤ j) : (r R i : ℤ) ≤ r R j := by
  unfold r; exact_mod_cast Nat.pow_le_pow_right (by have := hp.R4; omega) (by omega)

/-- the height before block `j` is small compared with the height of block `j` -/
theorem Ve_before {j : ℕ} (hj : j ≤ ℓ) :
    3 * Ve ℓ N R s 0 (o N R j) ≤ (N + 1) * r R j := by
  induction j with
  | zero =>
    have := hp.r_pos 0
    simp only [o, Ve, Finset.Ico_self, Finset.sum_empty, mul_zero]; positivity
  | succ j ih =>
    obtain ⟨c, h1, -, -, h4, h5⟩ :=
      block_part (N := N) hp.sgn (show j < ℓ by omega) le_rfl (o_succ j) le_rfl
    rw [h5 rfl rfl] at h4
    have h6 := ih (by omega)
    have h7 := hp.r_mul (Nat.lt_succ_self j)
    have h8 : (4 : ℤ) ≤ R := by exact_mod_cast hp.R4
    have h9 := hp.r_pos j
    rw [Ve_add (Nat.zero_le _) (o_succ j)]
    have h10 : 4 * (r R j : ℤ) ≤ r R (j + 1) := by nlinarith
    have h11 : (0 : ℤ) ≤ N + 1 := by positivity
    nlinarith

theorem Ve_block {j : ℕ} (hj : j < ℓ) :
    ((N : ℤ) - 1) * r R j ≤ Ve ℓ N R s (o N R j) (o N R (j + 1)) := by
  obtain ⟨c, -, -, h3, -, h5⟩ := block_part (N := N) hp.sgn hj le_rfl (o_succ j) le_rfl
  rw [h5 rfl rfl] at h3; linarith

/-- A piece outside the tail that contains a block has another height than every piece before it. -/
theorem one_full {a b a' b' t' : ℕ} (h : b ≤ a') (hb' : b' ≤ o N R ℓ) (ht' : t' < ℓ)
    (h3 : a' ≤ o N R t') (h4 : o N R (t' + 1) ≤ b')
    (e : Ve ℓ N R s a b = Ve ℓ N R s a' b') : False := by
  have h5 := Ve_mono (s := s) h3 h4 hb'
  have h6 := Ve_mono (s := s) (Nat.zero_le a) (h.trans h3) (o_mono (N := N) (R := R) ht'.le)
  have h7 := hp.Ve_before ht'.le
  have h8 := hp.Ve_block ht'
  have h9 := hp.r_pos t'
  have h10 : (3 : ℤ) ≤ N := by exact_mod_cast hp.N3
  nlinarith

end Par

/-! ## Pieces -/

/-- block `t` is contained in the piece `y` -/
def Full (N R : ℕ) {S : Type*} (t : ℕ) (y : S × ℕ × ℕ) : Prop :=
  y.2.1 ≤ o N R t ∧ o N R (t + 1) ≤ y.2.2

noncomputable abbrev hh (ℓ N R : ℕ) (s : ℕ → ℤ) {S : Type*} (y : S × ℕ × ℕ) : ℤ := H ℓ N R s y.2.1 y.2.2
noncomputable abbrev hv (ℓ N R : ℕ) (s : ℕ → ℤ) {S : Type*} (y : S × ℕ × ℕ) : ℤ := Ve ℓ N R s y.2.1 y.2.2

/-- finitely many disjoint pieces -/
structure Pcs {S : Type*} (P : Finset (S × ℕ × ℕ)) : Prop where
  lt : ∀ y ∈ P, y.2.1 < y.2.2
  disj : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → y.2.2 ≤ z.2.1 ∨ z.2.2 ≤ y.2.1

variable {S : Type*} {P : Finset (S × ℕ × ℕ)}

theorem Pcs.sub (h : Pcs P) {Q : Finset (S × ℕ × ℕ)} (hQ : Q ⊆ P) : Pcs Q :=
  ⟨fun y hy => h.lt y (hQ hy), fun y hy z hz => h.disj y (hQ hy) z (hQ hz)⟩

theorem Pcs.sum_Hn (h : Pcs P) {u v : ℕ} (hu : ∀ y ∈ P, u ≤ y.2.1 ∧ y.2.2 ≤ v) :
    ∑ y ∈ P, Hn ℓ N R s y.2.1 y.2.2 ≤ Hn ℓ N R s u v := by
  classical
  unfold Hn
  rw [← Finset.sum_biUnion (s := P) (t := fun y => Finset.Ico y.2.1 y.2.2)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨y, hy, h1⟩ := Finset.mem_biUnion.1 ht
    have := hu y hy; have := Finset.mem_Ico.1 h1
    exact Finset.mem_Ico.2 (by omega)
  · intro y hy z hz hne
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    have h1 := Finset.mem_Ico.1 h1; have h2 := Finset.mem_Ico.1 h2
    rcases h.disj y hy z hz hne with h3 | h3 <;> omega

/-- Pieces of horizontal displacement `h`, all in one interval. -/
theorem Pcs.card_mul (hP : Pcs P) {u v : ℕ} (hu : ∀ y ∈ P, u ≤ y.2.1 ∧ y.2.2 ≤ v) {h : ℤ}
    (hh' : ∀ y ∈ P, h ≤ |hh ℓ N R s y|) : P.card * h ≤ Hn ℓ N R s u v := by
  refine le_trans ?_ (hP.sum_Hn hu)
  rw [← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun y hy => (hh' y hy).trans (H_le _ _)

/-- the three kinds of pieces without a block -/
theorem kinds {y : S × ℕ × ℕ} (hf : ∀ t < ℓ, ¬ Full N R t y)
    (h0 : hh ℓ N R s y ≠ 0) : ∃ i < ℓ, o N R i ≤ y.2.1 ∧ y.2.1 < o N R (i + 1) ∧
      (y.2.2 ≤ o N R (i + 1) ∨ (i + 1 = ℓ ∧ o N R ℓ < y.2.2) ∨
        (i + 1 < ℓ ∧ o N R (i + 1) < y.2.2 ∧ y.2.2 < o N R (i + 2))) := by
  have h1 : y.2.1 < o N R ℓ := by
    by_contra h1
    have h2 := H_le (ℓ := ℓ) (N := N) (R := R) (s := s) y.2.1 y.2.2
    rw [Hn_tail (not_lt.1 h1)] at h2
    exact h0 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))
  obtain ⟨i, hi, h2, h3⟩ := exists_block_of_lt h1
  refine ⟨i, hi, h2, h3, ?_⟩
  by_cases h4 : y.2.2 ≤ o N R (i + 1)
  · exact Or.inl h4
  right
  by_cases h5 : i + 1 = ℓ
  · left; subst h5; exact ⟨rfl, by omega⟩
  · right
    refine ⟨by omega, by omega, ?_⟩
    by_contra h6
    exact hf (i + 1) (by omega) ⟨h3.le, by simpa using h6⟩

/-- the estimate for two pieces that are far apart -/
theorem far_arith {ℓ N R h v u x r₀ c d c' d' : ℤ} (hℓ : 0 ≤ ℓ) (hN : 3 ≤ N) (hR : 4 ≤ R)
    (b6 : 4 * ℓ ≤ R) (b7 : ℓ * (R + 2) ≤ N) (a1 : r₀ ≤ u) (a2 : R * u ≤ x) (a4 : 0 < u)
    (a5 : 0 < x) (a6 : 0 < r₀) (n1 : c ≤ N) (n2 : d ≤ N)
    (n3 : v ≤ (c + 1) * r₀ + (d + 1) * u) (m2 : 0 ≤ d') (m5 : h ≤ c' + d')
    (m6 : (c' - 1) * x + (d' - 1) * (R * x) ≤ v) : ℓ * h ≤ 4 * N := by
  have b1 : v ≤ 2 * (N + 1) * u := by
    have q1 : (c + 1) * r₀ ≤ (N + 1) * r₀ := mul_le_mul_of_nonneg_right (by linarith) a6.le
    have q2 : (N + 1) * r₀ ≤ (N + 1) * u := mul_le_mul_of_nonneg_left a1 (by linarith)
    have q3 : (d + 1) * u ≤ (N + 1) * u := mul_le_mul_of_nonneg_right (by linarith) a4.le
    linarith
  have b2 : (h - 2 - R) * x ≤ 2 * (N + 1) * u := by
    have q1 : (h - 2 - R) * x ≤ (c' + d' - 2 - R) * x :=
      mul_le_mul_of_nonneg_right (by linarith) a5.le
    have q2 : 0 ≤ (d' * (R - 1) + 1) * x := by
      have : 0 ≤ d' * (R - 1) := mul_nonneg m2 (by linarith)
      exact mul_nonneg (by linarith) a5.le
    have q3 : (c' - 1) * x + (d' - 1) * (R * x) - (c' + d' - 2 - R) * x =
      (d' * (R - 1) + 1) * x := by ring
    linarith
  rcases le_or_gt (h - 2 - R) 0 with q | q
  · have q1 : ℓ * h ≤ ℓ * (R + 2) := mul_le_mul_of_nonneg_left (by linarith) hℓ
    linarith
  · have q1 := mul_le_mul_of_nonneg_left a2 q.le
    have q2 : (h - 2 - R) * R * u ≤ 2 * (N + 1) * u := by linarith
    have q3 := le_of_mul_le_mul_right q2 a4
    have q4 := mul_le_mul_of_nonneg_left b6 q.le
    have q5 : 4 * (ℓ * h) = (h - 2 - R) * (4 * ℓ) + 4 * (ℓ * (R + 2)) := by ring
    linarith

/-- Pieces without a block that have the same large horizontal displacement and the same height
have a bounded total displacement. -/
theorem Par.unmarked (hp : Par ℓ N R s) (hP : Pcs P) (hf : ∀ y ∈ P, ∀ t < ℓ, ¬ Full N R t y)
    {h v : ℤ} (hh2 : 2 ≤ |h|) (e1 : ∀ y ∈ P, hh ℓ N R s y = h) (e2 : ∀ y ∈ P, hv ℓ N R s y = v) :
    P.card * |h| ≤ 6 * N := by
  classical
  have hne : ∀ y ∈ P, hh ℓ N R s y ≠ 0 := by
    intro y hy h1
    rw [e1 y hy] at h1; rw [h1] at hh2; simp at hh2
  have pick : ∀ y, ∃ i, y ∈ P → i < ℓ ∧ o N R i ≤ y.2.1 ∧ y.2.1 < o N R (i + 1) ∧
      (y.2.2 ≤ o N R (i + 1) ∨ (i + 1 = ℓ ∧ o N R ℓ < y.2.2) ∨
        (i + 1 < ℓ ∧ o N R (i + 1) < y.2.2 ∧ y.2.2 < o N R (i + 2))) := by
    intro y
    by_cases hy : y ∈ P
    · obtain ⟨i, h1⟩ := kinds (hf y hy) (hne y hy); exact ⟨i, fun _ => h1⟩
    · exact ⟨0, fun h1 => absurd h1 hy⟩
  choose i hi using pick
  let A := P.filter fun y => y.2.2 ≤ o N R (i y + 1)
  let B := P.filter fun y => i y + 1 = ℓ ∧ o N R ℓ < y.2.2
  let C := P.filter fun y => i y + 1 < ℓ ∧ o N R (i y + 1) < y.2.2 ∧ y.2.2 < o N R (i y + 2)
  have hcard : P.card ≤ A.card + B.card + C.card := by
    have h1 : P ⊆ (A ∪ B) ∪ C := by
      intro y hy
      simp only [Finset.mem_union, A, B, C, Finset.mem_filter]
      rcases (hi y hy).2.2.2 with h1 | h1 | h1
      exacts [Or.inl (Or.inl ⟨hy, h1⟩), Or.inl (Or.inr ⟨hy, h1⟩), Or.inr ⟨hy, h1⟩]
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le A B
    omega
  have Nz : (3 : ℤ) ≤ N := by exact_mod_cast hp.N3
  have Rz : (4 : ℤ) ≤ R := by exact_mod_cast hp.R4
  have habs : ∀ y ∈ P, |h| ≤ |hh ℓ N R s y| := fun y hy => by rw [e1 y hy]
  -- pieces inside one block
  have hA : A.card * |h| ≤ N := by
    have data : ∀ y ∈ A, (|h| - 1) * r R (i y) ≤ v ∧ v ≤ (|h| + 1) * r R (i y) := by
      intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      have h3 := hi y h1
      obtain ⟨c, -, c2, c3, c4, -⟩ := block_part (N := N) hp.sgn h3.1 h3.2.1 (hP.lt y h1).le h2
      have h4 : |h| = c := by
        rw [← e1 y h1, hh, c2, abs_mul]
        rcases hp.sgn (i y) with h5 | h5 <;> simp [h5]
      have h5 : Ve ℓ N R s y.2.1 y.2.2 = v := e2 y h1
      rw [h5] at c3 c4
      rw [h4]; constructor <;> linarith
    have same : ∀ y ∈ A, ∀ z ∈ A, ¬ i y < i z := by
      intro y hy z hz hlt
      have h1 := (data y hy).2
      have h2 := (data z hz).1
      have h3 := hp.r_mul hlt
      have h4 := hp.r_pos (i y)
      have h5 : 4 * (r R (i y) : ℤ) ≤ r R (i z) := by nlinarith
      have h6 : (|h| - 1) * (4 * r R (i y)) ≤ (|h| - 1) * r R (i z) :=
        mul_le_mul_of_nonneg_left h5 (by omega)
      nlinarith
    rcases A.eq_empty_or_nonempty with h1 | ⟨y, hy⟩
    · rw [h1]; simp
    · rw [← hp.Hn_block (hi y (Finset.mem_filter.1 hy).1).1]
      refine (hP.sub (Finset.filter_subset _ _)).card_mul (fun z hz => ?_)
        fun z hz => habs z (Finset.mem_filter.1 hz).1
      have h1 : i z = i y := by have := same y hy z hz; have := same z hz y hy; omega
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hz
      rw [← h1]; exact ⟨(hi z h2).2.1, h3⟩
  -- the piece at the tail
  have hB : B.card * |h| ≤ N := by
    obtain ⟨j, hj⟩ : ∃ j, j + 1 = ℓ := ⟨ℓ - 1, by have := hp.pos; omega⟩
    have h1 : Hn ℓ N R s (o N R j) (B.sup (fun y => y.2.2) + o N R ℓ) = N := by
      rw [Hn_add (b := o N R (j + 1)) (o_succ j) (by rw [hj]; omega), hp.Hn_block (by omega),
        Hn_tail (by rw [hj]), add_zero]
    rw [← h1]
    refine (hP.sub (Finset.filter_subset _ _)).card_mul (fun z hz => ?_)
      fun z hz => habs z (Finset.mem_filter.1 hz).1
    have h2 : z.2.2 ≤ B.sup fun y => y.2.2 := Finset.le_sup (f := fun y : S × ℕ × ℕ => y.2.2) hz
    obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 hz
    have h5 : i z = j := by omega
    rw [← h5]; exact ⟨(hi z h3).2.1, by omega⟩
  -- pieces around the end of a block
  have hC : C.card * |h| ≤ 4 * N := by
    have data : ∀ y ∈ C, ∃ c d : ℤ, 0 ≤ c ∧ 0 ≤ d ∧ c ≤ N ∧ d ≤ N ∧ |h| ≤ c + d ∧
        (c - 1) * r R (i y) + (d - 1) * r R (i y + 1) ≤ v ∧
        v ≤ (c + 1) * r R (i y) + (d + 1) * r R (i y + 1) := by
      intro y hy
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hy
      have h5 := hi y h1
      obtain ⟨c, c1, c2, c3, c4, -⟩ :=
        block_part (N := N) hp.sgn h5.1 h5.2.1 h5.2.2.1.le le_rfl
      obtain ⟨d, d1, d2, d3, d4, -⟩ := block_part (N := N) hp.sgn h2 le_rfl h3.le h4.le
      have n1 := Hn_mono (ℓ := ℓ) (N := N) (R := R) (s := s) h5.2.1 (le_refl (o N R (i y + 1)))
      have n2 := Hn_mono (ℓ := ℓ) (N := N) (R := R) (s := s) (le_refl (o N R (i y + 1))) h4.le
      rw [hp.Hn_block h5.1, c1] at n1
      rw [show i y + 2 = i y + 1 + 1 from rfl, hp.Hn_block h2, d1] at n2
      have h6 : Ve ℓ N R s y.2.1 y.2.2 = v := e2 y h1
      rw [Ve_add h5.2.2.1.le h3.le] at h6
      have h7 : |h| ≤ c + d := by
        rw [← e1 y h1, ← c1, ← d1, ← Hn_add h5.2.2.1.le h3.le]; exact H_le _ _
      exact ⟨c, d, by positivity, by positivity, n1, n2, h7, by linarith, by linarith⟩
    have inj : Set.InjOn i C := by
      intro y hy z hz e
      by_contra hne
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      obtain ⟨k1, k2, k3, k4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
      have h5 := (hi y h1).2.2.1
      have k5 := (hi z k1).2.2.1
      rw [← e] at k3 k5
      rcases hP.disj y h1 z k1 hne with h6 | h6 <;> omega
    by_cases h2 : C.card ≤ 2
    · rcases C.eq_empty_or_nonempty with h1 | ⟨y, hy⟩
      · rw [h1]; simp
      · obtain ⟨c, d, -, -, n1, n2, n3, -⟩ := data y hy
        have h3 : (C.card : ℤ) ≤ 2 := by exact_mod_cast h2
        nlinarith [abs_nonneg h]
    · -- two pieces that are far apart
      obtain ⟨y, hy, z, hz, hyz⟩ : ∃ y ∈ C, ∃ z ∈ C, i y + 2 ≤ i z := by
        by_contra hcon
        push Not at hcon
        have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image C i hCne
        have h3 : C.image i ⊆ {i y, i y + 1} := by
          intro j hj
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hj
          have h4 := hcon y hy z hz
          have h5 := hmin z hz
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h4 := Finset.card_le_card h3
        rw [Finset.card_image_of_injOn inj] at h4
        have h5 := Finset.card_le_two (a := i y) (b := i y + 1)
        omega
      obtain ⟨c, d, -, -, n1, n2, -, -, n3⟩ := data y hy
      obtain ⟨c', d', m1, m2, m3, m4, m5, m6, -⟩ := data z hz
      set u : ℤ := ((r R (i y + 1) : ℕ) : ℤ) with hu
      set x : ℤ := ((r R (i z) : ℕ) : ℤ) with hx
      have a1 : (r R (i y) : ℤ) ≤ u := by rw [hu]; exact hp.r_mono (Nat.le_succ _)
      have a2 : (R : ℤ) * u ≤ x := hp.r_mul (by omega)
      have a3 : (r R (i z + 1) : ℤ) = R * x := by rw [hx]; unfold r; push_cast; ring
      have a4 : 0 < u := hp.r_pos _
      have a5 : 0 < x := hp.r_pos _
      have a6 := hp.r_pos (i y)
      rw [a3] at m6
      have b4 : C.card ≤ ℓ := by
        rw [← Finset.card_image_of_injOn inj, ← Finset.card_range ℓ]
        refine Finset.card_le_card fun j hj => ?_
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_range.2 (hi z (Finset.mem_filter.1 hz).1).1
      have b5 : (C.card : ℤ) ≤ ℓ := by exact_mod_cast b4
      have b6 : (4 : ℤ) * ℓ ≤ R := by exact_mod_cast hp.Rl
      have b7 : (ℓ : ℤ) * (R + 2) ≤ N := by exact_mod_cast hp.Nl
      have b8 : (ℓ : ℤ) * |h| ≤ 4 * N :=
        far_arith (by positivity) Nz Rz b6 b7 a1 a2 a4 a5 a6 n1 n2 n3 m2 m5 m6
      exact (mul_le_mul_of_nonneg_right b5 (abs_nonneg h)).trans b8
  have h1 : (P.card : ℤ) ≤ A.card + B.card + C.card := by exact_mod_cast hcard
  nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg h)]

/-- A piece that contains a block: the blocks form an interval, and the displacement is almost the
sum of theirs. -/
theorem Par.marked (hp : Par ℓ N R s) {y : S × ℕ × ℕ} {t₀ : ℕ} (ht₀ : t₀ < ℓ)
    (hy : Full N R t₀ y) : ∃ i j, j ≤ ℓ ∧ (∀ t, t < ℓ ∧ Full N R t y ↔ t ∈ Finset.Ico i j) ∧
      |hh ℓ N R s y - N * ∑ t ∈ Finset.Ico i j, s t| ≤ 2 * N := by
  classical
  have ex : ∃ i, y.2.1 ≤ o N R i := ⟨t₀, hy.1⟩
  set i := Nat.find ex with hi
  have i1 : y.2.1 ≤ o N R i := Nat.find_spec ex
  have i2 : i ≤ t₀ := Nat.find_min' ex hy.1
  have i3 : ∀ k < i, o N R k < y.2.1 := fun k hk => not_le.1 (Nat.find_min ex hk)
  set j := Nat.findGreatest (fun j => o N R j ≤ y.2.2) ℓ with hj
  have j1 : o N R j ≤ y.2.2 :=
    Nat.findGreatest_spec (P := fun j => o N R j ≤ y.2.2) (show t₀ + 1 ≤ ℓ from ht₀) hy.2
  have j2 : t₀ + 1 ≤ j := Nat.le_findGreatest ht₀ hy.2
  have j3 : j ≤ ℓ := Nat.findGreatest_le _
  have j4 : ∀ k, j < k → k ≤ ℓ → y.2.2 < o N R k := fun k h1 h2 =>
    not_le.1 (Nat.findGreatest_is_greatest (P := fun j => o N R j ≤ y.2.2) h1 h2)
  refine ⟨i, j, j3, fun t => ?_, ?_⟩
  · rw [Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.find_min' ex h2, Nat.le_findGreatest (show t + 1 ≤ ℓ from h1) h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, i1.trans (o_mono h1), (o_mono (show t + 1 ≤ j from h2)).trans j1⟩
  · have hij : i ≤ j := by omega
    have e : hh ℓ N R s y = H ℓ N R s y.2.1 (o N R i) + H ℓ N R s (o N R i) (o N R j) +
        H ℓ N R s (o N R j) y.2.2 := by
      rw [← H_add i1 (o_mono hij), ← H_add (i1.trans (o_mono hij)) j1]
    rw [hp.H_blocks hij j3] at e
    have k1 : |H ℓ N R s y.2.1 (o N R i)| ≤ N := by
      refine (H_le _ _).trans ?_
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0] at i1 ⊢; simp [Hn, o]
      · obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [hk, ← hp.Hn_block (show k < ℓ by omega)]
        exact Hn_mono (i3 k (by omega)).le le_rfl
    have k2 : |H ℓ N R s (o N R j) y.2.2| ≤ N := by
      refine (H_le _ _).trans ?_
      rcases j3.lt_or_eq with h0 | h0
      · rw [← hp.Hn_block h0]; exact Hn_mono le_rfl (j4 (j + 1) (by omega) h0).le
      · rw [h0, Hn_tail le_rfl]; positivity
    rw [e]
    calc _ = |H ℓ N R s y.2.1 (o N R i) + H ℓ N R s (o N R j) y.2.2| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith

end Et0l.Plane
