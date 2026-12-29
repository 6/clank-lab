import Et0l.Plane.Walk
import Et0l.Plane.Erase
import Et0l.Marks

/-! # The word problem of `ℤ²` is not ET0L -/

namespace Et0l.Plane

/-- horizontal displacement of a word -/
def hor (w : List (Fin 4)) : ℤ := (w.map hx).sum

section Word
variable {ℓ N R : ℕ} {s : ℕ → ℤ}

theorem o_eq (j : ℕ) : o N R j = j * N + N * ∑ i ∈ Finset.range j, r R i := by
  induction j with
  | zero => simp [o]
  | succ j ih => rw [o, ih, Finset.sum_range_succ]; ring

theorem Ve_add_Hn (hs : ∀ i, s i = 1 ∨ s i = -1) {b : ℕ} (hb : b ≤ o N R ℓ) :
    Ve ℓ N R s 0 b + Hn ℓ N R s 0 b = b := by
  unfold Ve Hn
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
  · simp
  · intro t ht
    obtain ⟨i, hi, h1, h2⟩ := exists_block_of_lt ((Finset.mem_Ico.1 ht).2.trans_le hb)
    rw [w_block hi h1 h2, lett_vy, lett_hx hs]
    rcases hs i with h | h <;> rw [h] <;> split_ifs <;> simp

theorem W_length : (W ℓ N R s).length = T ℓ N R := by simp [W]

theorem o_le_T : o N R ℓ ≤ T ℓ N R := Nat.le_add_right _ _

/-- The word leads back to the start. -/
theorem Par.word_mem (hp : Par ℓ N R s) (h0 : ∑ t ∈ Finset.range ℓ, s t = 0) :
    W ℓ N R s ∈ wordProblem gen := by
  have h1 : slice (W ℓ N R s) 0 (T ℓ N R) = W ℓ N R s := by
    unfold slice; rw [← W_length (s := s)]; simp
  change eval gen (W ℓ N R s) = 1
  have hH : H ℓ N R s 0 (T ℓ N R) = 0 := by
    have h2 := hp.H_blocks (Nat.zero_le ℓ) le_rfl
    rw [← Finset.range_eq_Ico, h0, mul_zero] at h2
    have h3 := H_le (ℓ := ℓ) (N := N) (R := R) (s := s) (o N R ℓ) (T ℓ N R)
    rw [Hn_tail le_rfl] at h3
    rw [H_add (Nat.zero_le _) o_le_T, abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)), add_zero]
    exact h2
  have hV : Ve ℓ N R s 0 (T ℓ N R) = 0 := by
    have h2 := Ve_add_Hn hp.sgn (le_refl (o N R ℓ))
    have h3 : Hn ℓ N R s 0 (o N R ℓ) = ℓ * N := by
      have e : ∀ j ≤ ℓ, Hn ℓ N R s 0 (o N R j) = j * N := by
        intro j
        induction j with
        | zero => intro _; simp [Hn, o]
        | succ j ih =>
          intro hj
          rw [Hn_add (Nat.zero_le _) (o_succ j), ih (by omega), hp.Hn_block (by omega)]
          push_cast; ring
      exact e ℓ le_rfl
    have h4 : Ve ℓ N R s (o N R ℓ) (T ℓ N R) = -((T ℓ N R : ℤ) - o N R ℓ) := by
      unfold Ve
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
      · simp [o_le_T]
      · intro t ht; rw [w_tail (Finset.mem_Ico.1 ht).1]; rfl
    rw [Ve_add (Nat.zero_le _) o_le_T, h4]
    have h5 := o_eq (N := N) (R := R) ℓ
    have h6 : (o N R ℓ : ℤ) = ℓ * N + N * ∑ i ∈ Finset.range ℓ, (r R i : ℤ) := by
      rw [h5]; push_cast; ring
    have h7 : (T ℓ N R : ℤ) = o N R ℓ + N * ∑ i ∈ Finset.range ℓ, (r R i : ℤ) := by
      unfold T; push_cast; ring
    linarith
  have h2 := eval_slice (s := s) (a := 0) (le_refl (T ℓ N R))
  rw [h1, hH, hV] at h2
  exact h2

end Word

/-! ## Replacing the remaining tables -/

/-- With displacements at most `M` for the symbols in `σ` kept, all symbols can be given
displacements at most `M'`. -/
def Exch {V : Type*} (Γ : System (Fin 4) V) (M M' : ℕ) : Prop :=
  ∀ ts, (∀ t ∈ ts, t ∈ Γ.tables) → ∀ (U σ : Finset (Fin 4 ⊕ V)) (z : Fin 4 ⊕ V → List (Fin 4)),
    (∀ c ∈ U, Steps ts [c] ((z c).map Sum.inl)) → (∀ c ∈ σ, |hor (z c)| ≤ M) →
    ∃ ts', (∀ t ∈ ts', t ∈ Γ.tables) ∧ ∃ z' : Fin 4 ⊕ V → List (Fin 4),
      (∀ c ∈ U, Steps ts' [c] ((z' c).map Sum.inl)) ∧ (∀ c ∈ σ, hor (z' c) = hor (z c)) ∧
      ∀ c, |hor (z' c)| ≤ M'

theorem exists_exch {V : Type*} [Fintype V] (Γ : System (Fin 4) V) (M : ℕ) :
    ∃ M', Exch Γ M M' := by
  classical
  let Q : Finset (Fin 4 ⊕ V) × Finset (Fin 4 ⊕ V) × (Fin 4 ⊕ V → Set.Icc (-(M : ℤ)) M) →
      ℕ → Prop := fun i K => ∃ ts', (∀ t ∈ ts', t ∈ Γ.tables) ∧
    ∃ z' : Fin 4 ⊕ V → List (Fin 4), (∀ c ∈ i.1, Steps ts' [c] ((z' c).map Sum.inl)) ∧
      (∀ c ∈ i.2.1, hor (z' c) = i.2.2 c) ∧ ∀ c, |hor (z' c)| ≤ K
  have hb : ∀ i, ∃ K, (∃ K', Q i K') → Q i K := by
    intro i
    by_cases h : ∃ K', Q i K'
    · obtain ⟨K, hK⟩ := h; exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose K hK using hb
  obtain ⟨M', hM'⟩ := Finite.exists_le K
  refine ⟨M', fun ts hts U σ z h1 h2 => ?_⟩
  let κ : Fin 4 ⊕ V → Set.Icc (-(M : ℤ)) M := fun c =>
    if h : c ∈ σ then ⟨hor (z c), abs_le.1 (h2 c h)⟩ else ⟨0, by simp⟩
  have hκ : ∀ c ∈ σ, hor (z c) = κ c := by intro c hc; simp [κ, hc]
  have h3 : ∃ K', Q (U, σ, κ) K' := by
    refine ⟨Finset.univ.sup fun c => (hor (z c)).natAbs, ts, hts, z, h1, hκ, fun c => ?_⟩
    have := Finset.le_sup (f := fun c => (hor (z c)).natAbs) (Finset.mem_univ c)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  obtain ⟨ts', a1, z', a2, a3, a4⟩ := hK _ h3
  exact ⟨ts', a1, z', a2, fun c hc => (a3 c hc).trans (hκ c hc).symm,
    fun c => (a4 c).trans (by exact_mod_cast hM' _)⟩

theorem prod_hor {ι : Type*} (g : ι → List (Fin 4)) (L : List ι)
    (h : (L.map fun x => eval gen (g x)).prod = 1) : (L.map fun x => hor (g x)).sum = 0 := by
  have key : (Multiplicative.toAdd (L.map fun x => eval gen (g x)).prod).1 =
      (L.map fun x => hor (g x)).sum := by
    clear h
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons, List.prod_cons, toAdd_mul, Prod.fst_add, ih, eval_gen]; rfl
  rw [← key, h]; rfl

/-! ## Layers -/

section Lay
variable {V : Type*}

open Classical in
/-- the nonempty pieces of a layer -/
noncomputable def pcs (L : List (Seg (Fin 4) V)) : Finset (Seg (Fin 4) V) :=
  L.toFinset.filter fun y => y.2.1 < y.2.2

theorem mem_pcs {L : List (Seg (Fin 4) V)} {y} : y ∈ pcs L ↔ y ∈ L ∧ y.2.1 < y.2.2 := by
  simp [pcs]

theorem pcs_Pcs {L : List (Seg (Fin 4) V)} {a b : ℕ} (h : Segs a L b) : Pcs (pcs L) :=
  ⟨fun _ hy => (mem_pcs.1 hy).2,
    fun y hy z hz hne => h.disj y (mem_pcs.1 hy).1 z (mem_pcs.1 hz).1 hne⟩

theorem sum_pcs (f : Seg (Fin 4) V → ℤ) : ∀ {L : List (Seg (Fin 4) V)} {a b : ℕ}, Segs a L b →
    (∀ y ∈ L, ¬ y.2.1 < y.2.2 → f y = 0) → (L.map f).sum = ∑ y ∈ pcs L, f y
  | [], _, _, _, _ => by simp [pcs]
  | (c, u, v) :: L, a, b, ⟨h1, h2, h3⟩, h => by
      classical
      have ih := sum_pcs f h3 fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [List.map_cons, List.sum_cons, ih]
      by_cases huv : u < v
      · have e : pcs ((c, u, v) :: L) = insert (c, u, v) (pcs L) := by
          ext y; simp only [mem_pcs, Finset.mem_insert, List.mem_cons]
          constructor
          · rintro ⟨h4 | h4, h5⟩
            exacts [Or.inl h4, Or.inr ⟨h4, h5⟩]
          · rintro (rfl | h4)
            exacts [⟨Or.inl rfl, huv⟩, ⟨Or.inr h4.1, h4.2⟩]
        rw [e, Finset.sum_insert]
        intro h4
        have := (h3.mem _ (mem_pcs.1 h4).1).1
        simp only at this; omega
      · have e : pcs ((c, u, v) :: L) = pcs L := by
          ext y; simp only [mem_pcs, List.mem_cons]
          constructor
          · rintro ⟨rfl | h4, h5⟩
            exacts [absurd h5 huv, ⟨h4, h5⟩]
          · rintro ⟨h4, h5⟩; exact ⟨Or.inr h4, h5⟩
        rw [e, h _ List.mem_cons_self huv, zero_add]

variable (ℓ N R : ℕ)

open Classical in
/-- the marked blocks: those contained in a piece -/
noncomputable def marks (L : List (Seg (Fin 4) V)) : Finset ℕ :=
  (Finset.range ℓ).filter fun t => ∃ y ∈ L, Full N R t y

open Classical in
/-- the pieces that contain a block -/
noncomputable def mkd (L : List (Seg (Fin 4) V)) : Finset (Seg (Fin 4) V) :=
  (pcs L).filter fun y => ∃ t < ℓ, Full N R t y

variable {ℓ N R}

theorem mem_marks {L : List (Seg (Fin 4) V)} {t} :
    t ∈ marks ℓ N R L ↔ t < ℓ ∧ ∃ y ∈ L, Full N R t y := by simp [marks]

theorem Full.lt (hN : 0 < N) {t : ℕ} {y : Seg (Fin 4) V} (h : Full N R t y) : y.2.1 < y.2.2 :=
  h.1.trans_lt ((o_lt hN (Nat.lt_succ_self t)).trans_le h.2)

theorem mem_mkd (hN : 0 < N) {L : List (Seg (Fin 4) V)} {y} :
    y ∈ mkd ℓ N R L ↔ y ∈ L ∧ ∃ t < ℓ, Full N R t y := by
  simp only [mkd, Finset.mem_filter, mem_pcs]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, t, h2, h3⟩; exact ⟨⟨h1, h3.lt hN⟩, t, h2, h3⟩

/-- Blocks cut by the ends of pieces are at most as many as the pieces. -/
theorem cut_card {D : Finset ℕ} {C : Finset (Seg (Fin 4) V)}
    (h : ∀ t ∈ D, ∃ y ∈ C, o N R t < y.2.2 ∧ y.2.2 < o N R (t + 1)) : D.card ≤ C.card := by
  choose! g h1 h2 h3 using h
  refine Finset.card_le_card_of_injOn g h1 fun t ht t' ht' e => ?_
  have h4 := h2 t' ht'; have h5 := h3 t' ht'
  rw [← e] at h4 h5
  exact block_unique (h2 t ht).le (h3 t ht) h4.le h5

theorem first_card {L : List (Seg (Fin 4) V)} {T : ℕ} (hN : 0 < N) (hs : Segs 0 L T)
    (hT : o N R ℓ ≤ T) : (Finset.range ℓ \ marks ℓ N R L).card ≤ L.length := by
  classical
  refine (cut_card (N := N) (R := R) (C := L.toFinset) fun t ht => ?_).trans L.toFinset_card_le
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
  have h1 := Finset.mem_range.1 h1
  obtain ⟨y, h3, h4, h5⟩ := hs.cover (Nat.zero_le _) ((o_lt (R := R) hN h1).trans_le hT)
  refine ⟨y, List.mem_toFinset.2 h3, h5, ?_⟩
  by_contra h6
  exact h2 (mem_marks.2 ⟨h1, y, h3, h4, not_lt.1 h6⟩)

theorem marks_anti {B : ℕ} {L L' : List (Seg (Fin 4) V)} (h : Refines B L L') :
    marks ℓ N R L' ⊆ marks ℓ N R L := by
  obtain ⟨f, rfl, hf⟩ := h
  intro t ht
  obtain ⟨h0, y', h1, h2, h3⟩ := mem_marks.1 ht
  obtain ⟨y, hy, hy'⟩ := List.mem_flatMap.1 h1
  have h5 := (hf y hy).2.mem y' hy'
  exact mem_marks.2 ⟨h0, y, hy, h5.1.trans h2, h3.trans h5.2.2⟩

theorem lost {B : ℕ} {L L' : List (Seg (Fin 4) V)} (hN : 0 < N) (h : Refines B L L') :
    (marks ℓ N R L \ marks ℓ N R L').card ≤ B * (mkd ℓ N R L).card := by
  classical
  obtain ⟨f, rfl, hf⟩ := h
  let C := (mkd ℓ N R L).biUnion fun y => (f y).toFinset
  have hC : C.card ≤ B * (mkd ℓ N R L).card := by
    rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun y hy => ?_
    exact (List.toFinset_card_le _).trans (hf y ((mem_mkd hN).1 hy).1).1
  refine (cut_card (N := N) (R := R) (C := C) fun t ht => ?_).trans hC
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
  obtain ⟨h0, y, hy, h3⟩ := mem_marks.1 h1
  obtain ⟨y', c1, c2, c3⟩ := (hf y hy).2.cover h3.1
    ((o_lt (R := R) hN (Nat.lt_succ_self t)).trans_le h3.2)
  refine ⟨y', Finset.mem_biUnion.2 ⟨y, (mem_mkd hN).2 ⟨hy, t, h0, h3⟩, List.mem_toFinset.2 c1⟩,
    c3, ?_⟩
  by_contra h6
  exact h2 (mem_marks.2 ⟨h0, y', List.mem_flatMap.2 ⟨y, hy, c1⟩, c2, not_lt.1 h6⟩)

theorem bd_card {L : List (Seg (Fin 4) V)} (hN : 0 < N) :
    (Erase.bd ℓ (marks ℓ N R L)).card ≤ 2 * (mkd ℓ N R L).card := by
  classical
  have h : ∀ t ∈ Erase.bd ℓ (marks ℓ N R L), ∃ z ∈ mkd ℓ N R L ×ˢ (Finset.univ : Finset Bool),
      if z.2 then Full N R t z.1 ∧ ¬ Full N R (t + 1) z.1
      else ¬ Full N R t z.1 ∧ Full N R (t + 1) z.1 := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ht
    by_cases h3 : t ∈ marks ℓ N R L
    · have h4 : t + 1 ∉ marks ℓ N R L := fun h4 => h2 (iff_of_true h3 h4)
      obtain ⟨h0, y, hy, h5⟩ := mem_marks.1 h3
      exact ⟨(y, true), Finset.mem_product.2 ⟨(mem_mkd hN).2 ⟨hy, t, h0, h5⟩, Finset.mem_univ _⟩,
        by simpa using ⟨h5, fun h6 => h4 (mem_marks.2 ⟨h1, y, hy, h6⟩)⟩⟩
    · have h4 : t + 1 ∈ marks ℓ N R L := by by_contra h4; exact h2 (iff_of_false h3 h4)
      obtain ⟨h0, y, hy, h5⟩ := mem_marks.1 h4
      exact ⟨(y, false), Finset.mem_product.2 ⟨(mem_mkd hN).2 ⟨hy, _, h0, h5⟩, Finset.mem_univ _⟩,
        by simpa using ⟨fun h6 => h3 (mem_marks.2 ⟨by omega, y, hy, h6⟩), h5⟩⟩
  choose! g h1 h2 using h
  have h3 := Finset.card_le_card_of_injOn g h1 (by
    intro t ht t' ht' e
    have a := h2 t ht; have b := h2 t' ht'
    rw [← e] at b
    by_contra hne
    wlog hlt : t < t' generalizing t t'
    · exact this ht' ht e.symm (by rw [← e]; exact b) (by rw [← e]; exact a) (Ne.symm hne)
        (by omega)
    have m1 : o N R (t + 1) ≤ o N R t' := o_mono hlt
    have m2 : o N R (t + 1 + 1) ≤ o N R (t' + 1) := o_mono (by omega)
    have m3 : o N R t ≤ o N R (t + 1) := o_succ t
    split_ifs at a b with hz
    · exact a.2 ⟨a.1.1.trans m3, m2.trans b.1.2⟩
    · exact b.1 ⟨a.2.1.trans m1, by
        have := b.2.2; exact (o_succ (t' + 1)).trans this⟩)
  rwa [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at h3

variable {s : ℕ → ℤ} {Γ : System (Fin 4) V} {ts : List (Finset ((Fin 4 ⊕ V) × List (Fin 4 ⊕ V)))}
  {L : List (Seg (Fin 4) V)}

theorem hor_slice {y : Seg (Fin 4) V} (hy : y.2.2 ≤ T ℓ N R) :
    hor (slice (W ℓ N R s) y.2.1 y.2.2) = hh ℓ N R s y := sum_slice hx hy

/-- Pieces of one symbol have the same displacement. -/
theorem same (hΓ : Γ.language = wordProblem gen) (hL : Layer Γ (W ℓ N R s) ts L)
    {y z : Seg (Fin 4) V} (hy : y ∈ L) (hz : z ∈ L) (e : y.1 = z.1) :
    hh ℓ N R s y = hh ℓ N R s z ∧ hv ℓ N R s y = hv ℓ N R s z := by
  have h1 := hL.val_eq hΓ hy hz e
  have h2 := (hL.segs.mem y hy).2.2
  have h3 := (hL.segs.mem z hz).2.2
  rw [W_length] at h2 h3
  rw [eval_slice h2, eval_slice h3] at h1
  exact Prod.ext_iff.1 (Multiplicative.ofAdd.injective h1)

theorem mkd_card [Fintype V] (hp : Par ℓ N R s) (hΓ : Γ.language = wordProblem gen)
    (hL : Layer Γ (W ℓ N R s) ts L) :
    (mkd ℓ N R L).card ≤ Fintype.card (Fin 4 ⊕ V) + 1 := by
  classical
  have h1 : ((mkd ℓ N R L).filter fun y => y.2.2 ≤ o N R ℓ).card ≤ Fintype.card (Fin 4 ⊕ V) := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro y hy z hz e
    by_contra hne
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    obtain ⟨a3, t, a4, a5⟩ := (mem_mkd hp.N0).1 a1
    obtain ⟨b3, t', b4, b5⟩ := (mem_mkd hp.N0).1 b1
    have h2 := (same hΓ hL a3 b3 e).2
    rcases hL.segs.disj y a3 z b3 hne with h3 | h3
    · exact hp.one_full h3 b2 b4 b5.1 b5.2 h2
    · exact hp.one_full h3 a2 a4 a5.1 a5.2 h2.symm
  have h2 : ((mkd ℓ N R L).filter fun y => ¬ y.2.2 ≤ o N R ℓ).card ≤ 1 := by
    refine Finset.card_le_one.2 fun y hy z hz => ?_
    by_contra hne
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hy
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hz
    obtain ⟨a3, t, a4, a5⟩ := (mem_mkd hp.N0).1 a1
    obtain ⟨b3, t', b4, b5⟩ := (mem_mkd hp.N0).1 b1
    have a6 := a5.1.trans (o_mono (N := N) (R := R) a4.le)
    have b6 := b5.1.trans (o_mono (N := N) (R := R) b4.le)
    rcases hL.segs.disj y a3 z b3 hne with h3 | h3 <;> omega
  have := Finset.card_filter_add_card_filter_not (s := mkd ℓ N R L) (fun y => y.2.2 ≤ o N R ℓ)
  omega

/-- The large displacements in a layer have a bounded sum. -/
theorem large_sum [Fintype V] (hp : Par ℓ N R s) (hΓ : Γ.language = wordProblem gen)
    (hL : Layer Γ (W ℓ N R s) ts L) {M M' M₁ : ℕ} (hE : Exch Γ M M') (h1 : ℓ * M' ≤ M₁)
    (hgap : ∀ y ∈ L, (M : ℤ) < |hh ℓ N R s y| → (M₁ : ℤ) ≤ |hh ℓ N R s y|) :
    |∑ y ∈ (pcs L).filter (fun y => ¬ |hh ℓ N R s y| ≤ M), hh ℓ N R s y| ≤ N := by
  classical
  have pick : ∀ c, ∃ y : Seg (Fin 4) V, (∃ y ∈ L, y.1 = c) → y ∈ L ∧ y.1 = c := by
    intro c
    by_cases h : ∃ y ∈ L, y.1 = c
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(c, 0, 0), fun h' => absurd h' h⟩
  choose p hpk using pick
  let z : Fin 4 ⊕ V → List (Fin 4) := fun c => slice (W ℓ N R s) (p c).2.1 (p c).2.2
  have hz : ∀ y ∈ L, hor (z y.1) = hh ℓ N R s y := by
    intro y hy
    obtain ⟨a1, a2⟩ := hpk y.1 ⟨y, hy, rfl⟩
    have a3 := (hL.segs.mem _ a1).2.2
    rw [W_length] at a3
    exact (hor_slice a3).trans (same hΓ hL a1 hy a2).1
  let U : Finset (Fin 4 ⊕ V) := Finset.univ.filter fun c => ∃ y ∈ L, y.1 = c
  obtain ⟨ts', b1, z', b2, b3, b4⟩ := hE ts hL.valid U
    (Finset.univ.filter fun c => |hor (z c)| ≤ M) z
    (fun c hc => by
      obtain ⟨a1, a2⟩ := hpk c (Finset.mem_filter.1 hc).2
      have := hL.yield _ a1
      rwa [a2] at this)
    (fun c hc => (Finset.mem_filter.1 hc).2)
  have hz0 : ∀ y ∈ L, ¬ y.2.1 < y.2.2 → hor (z y.1) = 0 := by
    intro y hy h
    rw [hz y hy, hh, H, Finset.Ico_eq_empty h, Finset.sum_empty]
  have hU : ∀ x ∈ L, x.1 ∈ U := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have s1 := prod_hor _ L (hL.prod_eq_one hΓ b1 z' fun x hx => b2 _ (hU x hx))
  have s2 := prod_hor _ L (hL.prod_eq_one hΓ hL.valid z fun x hx => by
    obtain ⟨a1, a2⟩ := hpk x.1 ⟨x, hx, rfl⟩
    have := hL.yield _ a1
    rwa [a2] at this)
  rw [sum_pcs _ hL.segs (fun y hy h => by
    rw [b3 y.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hz0 y hy h]; simp⟩), hz0 y hy h]),
    ← Finset.sum_filter_add_sum_filter_not _ (fun y => |hh ℓ N R s y| ≤ M)] at s1
  rw [sum_pcs _ hL.segs hz0,
    ← Finset.sum_filter_add_sum_filter_not _ (fun y => |hh ℓ N R s y| ≤ M)] at s2
  have mem : ∀ y ∈ pcs L, y ∈ L := fun y hy => (mem_pcs.1 hy).1
  have s3 : ∑ y ∈ (pcs L).filter (fun y => |hh ℓ N R s y| ≤ M), hor (z' y.1) =
      ∑ y ∈ (pcs L).filter (fun y => |hh ℓ N R s y| ≤ M), hor (z y.1) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hy
    have a3 : |hor (z y.1)| ≤ M := by rw [hz y (mem y a1)]; exact a2
    exact b3 _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a3⟩)
  set Lg := (pcs L).filter fun y => ¬ |hh ℓ N R s y| ≤ M with hLg
  have s4 : ∑ y ∈ Lg, hh ℓ N R s y = ∑ y ∈ Lg, hor (z' y.1) := by
    rw [← Finset.sum_congr rfl fun y hy => hz y (mem y (Finset.mem_filter.1 hy).1)]; linarith
  have c1 : (Lg.card : ℤ) * M₁ ≤ ℓ * N := by
    refine le_trans ?_ (hp.Hn_total (T ℓ N R))
    refine ((pcs_Pcs hL.segs).sub (Finset.filter_subset _ _)).card_mul (fun y hy => ?_)
      fun y hy => hgap y (mem y (Finset.mem_filter.1 hy).1) (not_le.1 (Finset.mem_filter.1 hy).2)
    have := (hL.segs.mem y (mem y (Finset.mem_filter.1 hy).1)).2.2
    rw [W_length] at this
    exact ⟨Nat.zero_le _, this⟩
  have c2 : |∑ y ∈ Lg, hor (z' y.1)| ≤ Lg.card * M' := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ => b4 y.1
  rw [s4]
  refine c2.trans ?_
  have c3 : (ℓ : ℤ) * M' ≤ M₁ := by exact_mod_cast h1
  have c4 : (0 : ℤ) < ℓ := by exact_mod_cast hp.pos
  have c5 : (ℓ : ℤ) * (Lg.card * M') ≤ ℓ * N := by
    have := mul_le_mul_of_nonneg_left c3 (show (0 : ℤ) ≤ Lg.card by positivity)
    nlinarith
  exact le_of_mul_le_mul_left c5 c4

/-- The signs of the marked blocks have a bounded sum. -/
theorem marks_sum [Fintype V] (hp : Par ℓ N R s) (hΓ : Γ.language = wordProblem gen)
    (hL : Layer Γ (W ℓ N R s) ts L) {M M' M₁ : ℕ} (hE : Exch Γ M M') (h1 : ℓ * M' ≤ M₁)
    (hgap : ∀ y ∈ L, (M : ℤ) < |hh ℓ N R s y| → (M₁ : ℤ) ≤ |hh ℓ N R s y|) (hM : 1 ≤ M)
    (hMN : M ≤ N) : |∑ t ∈ marks ℓ N R L, s t| ≤ 9 * Fintype.card (Fin 4 ⊕ V) + 4 := by
  classical
  set q := Fintype.card (Fin 4 ⊕ V) with hq
  have hlarge := large_sum hp hΓ hL hE h1 hgap
  have hmk := mkd_card hp hΓ hL
  let D : Seg (Fin 4) V → Finset ℕ := fun y => (Finset.range ℓ).filter fun t => Full N R t y
  have hD : marks ℓ N R L = (mkd ℓ N R L).biUnion D := by
    ext t
    simp only [mem_marks, Finset.mem_biUnion, mem_mkd hp.N0, D, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h2, y, h3, h4⟩; exact ⟨y, ⟨h3, t, h2, h4⟩, h2, h4⟩
    · rintro ⟨y, ⟨h3, -⟩, h2, h4⟩; exact ⟨h2, y, h3, h4⟩
  have hsum : ∑ t ∈ marks ℓ N R L, s t = ∑ y ∈ mkd ℓ N R L, ∑ t ∈ D y, s t := by
    rw [hD]
    refine Finset.sum_biUnion fun y hy z hz hne => Finset.disjoint_left.2 fun t a b => ?_
    have a := (Finset.mem_filter.1 a).2; have b := (Finset.mem_filter.1 b).2
    have h3 := o_lt (N := N) (R := R) hp.N0 (Nat.lt_succ_self t)
    have a1 := a.1; have a2 := a.2; have b1 := b.1; have b2 := b.2
    rcases hL.segs.disj y ((mem_mkd hp.N0).1 hy).1 z ((mem_mkd hp.N0).1 hz).1 hne with h2 | h2 <;>
      simp only [Nat.succ_eq_add_one] at h3 <;> omega
  -- blocks against displacements
  have e1 : |(N : ℤ) * ∑ t ∈ marks ℓ N R L, s t - ∑ y ∈ mkd ℓ N R L, hh ℓ N R s y| ≤
      (q + 1) * (2 * N) := by
    rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ y ∈ mkd ℓ N R L, |(N : ℤ) * ∑ t ∈ D y, s t - hh ℓ N R s y| ≤ 2 * N := by
      intro y hy
      obtain ⟨-, t, h3, h4⟩ := (mem_mkd hp.N0).1 hy
      obtain ⟨i, j, -, h5, h6⟩ := hp.marked h3 h4
      have h7 : D y = Finset.Ico i j := by
        ext t; rw [← h5 t]; simp [D]
      rw [h7, abs_sub_comm]; exact h6
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hmk
  -- the marked pieces: small ones, and large ones as a difference
  let Sm := (mkd ℓ N R L).filter fun y => |hh ℓ N R s y| ≤ M
  let Lm := (mkd ℓ N R L).filter fun y => ¬ |hh ℓ N R s y| ≤ M
  let Lg := (pcs L).filter fun y => ¬ |hh ℓ N R s y| ≤ M
  let Lu := Lg.filter fun y => ¬ ∃ t < ℓ, Full N R t y
  have e2 : ∑ y ∈ mkd ℓ N R L, hh ℓ N R s y = ∑ y ∈ Sm, hh ℓ N R s y + ∑ y ∈ Lm, hh ℓ N R s y :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have e3 : ∑ y ∈ Lg, hh ℓ N R s y = ∑ y ∈ Lm, hh ℓ N R s y + ∑ y ∈ Lu, hh ℓ N R s y := by
    rw [← Finset.sum_filter_add_sum_filter_not Lg (fun y => ∃ t < ℓ, Full N R t y)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp only [Lg, Lm, mkd, Finset.mem_filter]; tauto
  have e4 : |∑ y ∈ Sm, hh ℓ N R s y| ≤ (q + 1) * N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N : ℤ) fun y hy => ?_).trans ?_
    · exact (Finset.mem_filter.1 hy).2.trans (by exact_mod_cast hMN)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans hmk
  have e5 : |∑ y ∈ Lu, hh ℓ N R s y| ≤ q * (6 * N) := by
    rw [← Finset.sum_fiberwise Lu Prod.fst]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((6 : ℤ) * N) fun c _ => ?_).trans ?_
    · rcases (Lu.filter fun y => y.1 = c).eq_empty_or_nonempty with h2 | ⟨y₀, hy₀⟩
      · rw [h2]; simp
      have mem : ∀ y ∈ Lu.filter (fun y => y.1 = c), y ∈ L ∧ (M : ℤ) < |hh ℓ N R s y| ∧
          (∀ t < ℓ, ¬ Full N R t y) ∧ y.1 = c := by
        intro y hy
        simp only [Lu, Lg, Finset.mem_filter, mem_pcs] at hy
        exact ⟨hy.1.1.1.1, not_le.1 hy.1.1.2, fun t h3 h4 => hy.1.2 ⟨t, h3, h4⟩, hy.2⟩
      have m0 := mem y₀ hy₀
      have h3 := hp.unmarked (P := Lu.filter fun y => y.1 = c) (h := hh ℓ N R s y₀)
        (v := hv ℓ N R s y₀)
        ((pcs_Pcs hL.segs).sub ((Finset.filter_subset _ _).trans
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
        (fun y hy => (mem y hy).2.2.1) (by have := m0.2.1; omega)
        (fun y hy => (same hΓ hL (mem y hy).1 m0.1 ((mem y hy).2.2.2.trans m0.2.2.2.symm)).1)
        (fun y hy => (same hΓ hL (mem y hy).1 m0.1 ((mem y hy).2.2.2.trans m0.2.2.2.symm)).2)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (le_of_eq ?_) h3)
      rw [← nsmul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun y hy => ?_
      rw [(same hΓ hL (mem y hy).1 m0.1 ((mem y hy).2.2.2.trans m0.2.2.2.symm)).1]
    · rw [nsmul_eq_mul, Finset.card_univ]
  have Npos : (0 : ℤ) < N := by exact_mod_cast hp.N0
  have e6 : |(N : ℤ) * ∑ t ∈ marks ℓ N R L, s t| ≤ N * (9 * q + 4) := by
    have g := abs_le.1 hlarge
    have g1 := abs_le.1 e1; have g4 := abs_le.1 e4; have g5 := abs_le.1 e5
    change -(N : ℤ) ≤ ∑ y ∈ Lg, _ ∧ ∑ y ∈ Lg, _ ≤ (N : ℤ) at g
    rw [e3] at g
    rw [e2] at g1
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos Npos] at e6
  exact le_of_mul_le_mul_left e6 Npos

end Lay

/-- **The plane.** The word problem of `ℤ²` is not an ET0L language. -/
theorem plane : ¬ IsET0L (wordProblem gen) := by
  classical
  rintro ⟨k', Γ, hΓ⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Fintype.card (Fin 4 ⊕ Fin k') := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := exists_layers Γ
  obtain ⟨ℓ, s, hℓ, hs, h0, hno⟩ :=
    Erase.no_chain (2 * (q + 1)) (B + B * (q + 1)) (9 * q + 4)
  -- thresholds
  have ex : ∀ M : ℕ, ∃ M' M₁, Exch Γ M M' ∧ ℓ * M' ≤ M₁ ∧ M < M₁ := by
    intro M
    obtain ⟨M', h1⟩ := exists_exch Γ M
    exact ⟨M', ℓ * M' + M + 1, h1, by omega, by omega⟩
  choose E M₁ hE1 hE2 hE3 using ex
  let Mt : ℕ → ℕ := fun j => M₁^[j] 1
  have Mt_succ : ∀ j, Mt (j + 1) = M₁ (Mt j) := fun j => Function.iterate_succ_apply' _ _ _
  have Mt_mono : StrictMono Mt := strictMono_nat_of_lt_succ fun j => by
    rw [Mt_succ]; exact hE3 _
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * ℓ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 3 + ℓ * (R + 2) + Mt q := ⟨_, rfl⟩
  have hp : Par ℓ N R s := ⟨hs, hℓ, by omega, hR.ge, by omega, by omega⟩
  have hW : W ℓ N R s ∈ Γ.language := by rw [hΓ]; exact hp.word_mem h0
  obtain ⟨m, lay, hlay, hlen, href, hlast⟩ := hB _ hW
  have hmk : ∀ i ≤ m, (mkd ℓ N R (lay i)).card ≤ q + 1 := fun i hi => by
    obtain ⟨_, hL⟩ := hlay i hi
    rw [hq]; exact mkd_card hp hΓ hL
  refine hno (m + 1) (fun i => if i = 0 then Finset.range ℓ else marks ℓ N R (lay (i - 1)))
    ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · -- the last layer has no marks
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨-, y, h1, h2, h3⟩ := mem_marks.1 ht
    have h4 := hlast y h1
    have h5 : N ≤ N * (1 + r R t) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [o] at h3
    omega
  · intro i hi
    rcases i with _ | i
    · simp only [zero_add, one_ne_zero, ite_false, ite_true]
      exact Finset.filter_subset _ _
    · simpa using marks_anti (href i (by omega))
  · intro i hi
    rcases i with _ | i
    · obtain ⟨_, hL⟩ := hlay 0 (Nat.zero_le _)
      have := first_card (ℓ := ℓ) (N := N) (R := R) hp.N0 hL.segs (by rw [W_length]; exact o_le_T)
      simp only [zero_add, one_ne_zero, ite_false, ite_true, Nat.sub_self]
      omega
    · have h1 := lost (ℓ := ℓ) (R := R) hp.N0 (href i (by omega))
      have h2 := Nat.mul_le_mul_left B (hmk i (by omega))
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      omega
  · intro i hi
    rcases i with _ | i
    · have : Erase.bd ℓ (Finset.range ℓ) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
        exact h3 (iff_of_true h1 (Finset.mem_range.2 h2))
      simp [this]
    · have h1 := bd_card (ℓ := ℓ) (R := R) (L := lay i) hp.N0
      have h2 := hmk i (by omega)
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      omega
  · intro i hi
    rcases i with _ | i
    · simp only [ite_true, h0]; simp; positivity
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      obtain ⟨_, hL⟩ := hlay i (by omega)
      -- a gap in the sizes of the displacements
      obtain ⟨j, hj, hgap⟩ : ∃ j ≤ q, ∀ y ∈ lay i, (Mt j : ℤ) < |hh ℓ N R s y| →
          (Mt (j + 1) : ℤ) ≤ |hh ℓ N R s y| := by
        by_contra hcon
        push Not at hcon
        choose! g g1 g2 g3 using hcon
        obtain ⟨j, j', hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun j : Fin (q + 1) => (g j).1) (by rw [Fintype.card_fin, ← hq]; omega)
        have key : ∀ j j' : Fin (q + 1), (g j).1 = (g j').1 → ¬ j < j' := by
          intro j j' e hlt
          have a := g3 j (by omega)
          have b := g2 j' (by omega)
          rw [(same hΓ hL (g1 j (by omega)) (g1 j' (by omega)) e).1] at a
          have c : (Mt (j + 1) : ℤ) ≤ Mt j' := by
            exact_mod_cast Mt_mono.monotone (show (j : ℕ) + 1 ≤ j' from hlt)
          linarith
        rcases lt_or_gt_of_ne hne with h1 | h1
        exacts [key _ _ e h1, key _ _ e.symm h1]
      have h1 : Mt 0 ≤ Mt j := Mt_mono.monotone (Nat.zero_le _)
      have h2 : Mt j ≤ Mt q := Mt_mono.monotone hj
      rw [Mt_succ] at hgap
      have h3 := marks_sum hp hΓ hL (hE1 (Mt j)) (hE2 (Mt j)) hgap h1 (by omega)
      rw [← hq] at h3
      exact_mod_cast h3

end Et0l.Plane
