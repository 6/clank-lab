import IncreasingPaths.Defs

/-! The main step `familyStep`. -/

namespace IncPaths
open Finset

/-! ### Random permutations -/

section Perm
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Permutations sending `w` to `x` and mapping `A` off `B`. -/
def goodPerms (w x : α) (A B : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun σ => σ w = x ∧ ∀ y ∈ A, σ y ∉ B

theorem goodPerms_step (w x : α) (A B : Finset α) (hx : x ∉ B) (y : α) (hy : y ∉ A)
    (hyw : y ≠ w) :
    ((goodPerms w x (insert y A) B).card : ℝ) ≤
      (goodPerms w x A B).card * Real.exp (-(B.card : ℝ) / Fintype.card α) := by
  set G := goodPerms w x A B with hG
  set Y : Finset α := univ.filter fun z => z ≠ w ∧ z ∉ A with hY
  have hyY : y ∈ Y := by simp [hY, hy, hyw]
  -- each good permutation has exactly `|B|` points of `Y` mapping into `B`
  have h1 : ∀ σ ∈ G, (Y.filter fun z => σ z ∈ B).card = B.card := by
    intro σ hσ
    simp only [hG, goodPerms, mem_filter, mem_univ, true_and] at hσ
    rw [← card_map σ.toEmbedding]
    congr 1
    ext b
    simp only [hY, mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    constructor
    · exact fun h => h.2
    · intro hb
      refine ⟨⟨?_, fun h => hσ.2 _ h (by simpa using hb)⟩, hb⟩
      rintro h
      rw [← hσ.1, ← h] at hx
      simp [hb] at hx
  have h2 : ∀ z ∈ Y, (G.filter fun σ => σ z ∈ B).card = (G.filter fun σ => σ y ∈ B).card := by
    intro z hz
    simp only [hY, mem_filter, mem_univ, true_and] at hz
    have key : ∀ σ ∈ G, σ * Equiv.swap y z ∈ G := by
      intro σ hσ
      simp only [hG, goodPerms, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
      refine ⟨by rw [Equiv.swap_apply_of_ne_of_ne hyw.symm hz.1.symm]; exact hσ.1, ?_⟩
      intro a ha
      rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hy ha) (by rintro rfl; exact hz.2 ha)]
      exact hσ.2 a ha
    refine card_bij' (fun σ _ => σ * Equiv.swap y z) (fun σ _ => σ * Equiv.swap y z) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [mem_filter] at hσ ⊢
      exact ⟨key σ hσ.1, by simpa using hσ.2⟩
    · intro σ hσ
      rw [mem_filter] at hσ ⊢
      exact ⟨key σ hσ.1, by simpa using hσ.2⟩
    · intro σ _; ext; simp
    · intro σ _; ext; simp
  have h3 : G.card * B.card = Y.card * (G.filter fun σ => σ y ∈ B).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := G) (t := Y) (fun σ z => σ z ∈ B)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [sum_congr rfl h1, sum_congr rfl h2] at this
    simpa using this
  have h4 : (goodPerms w x (insert y A) B).card + (G.filter fun σ => σ y ∈ B).card = G.card := by
    rw [← card_filter_add_card_filter_not (s := G) (fun σ => σ y ∈ B), add_comm]
    congr 2
    ext σ
    simp only [hG, goodPerms, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
    tauto
  have hYpos : (0:ℝ) < Y.card := by exact_mod_cast card_pos.2 ⟨y, hyY⟩
  have hYle : (Y.card : ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ Y
  have h3' : (G.card : ℝ) * B.card = Y.card * (G.filter fun σ => σ y ∈ B).card := by
    exact_mod_cast h3
  have h4' : ((goodPerms w x (insert y A) B).card : ℝ) +
    (G.filter fun σ => σ y ∈ B).card = G.card := by exact_mod_cast h4
  have h5 : ((goodPerms w x (insert y A) B).card : ℝ) = G.card * (1 - B.card / Y.card) := by
    field_simp; nlinarith
  rw [h5]
  gcongr
  calc (1:ℝ) - B.card / Y.card ≤ 1 - B.card / Fintype.card α := by gcongr
    _ ≤ _ := by have := Real.add_one_le_exp (-(B.card : ℝ) / Fintype.card α); rw [neg_div] at *; linarith

theorem goodPerms_empty (w x : α) (B : Finset α) :
    ((goodPerms w x ∅ B).card : ℝ) = Fintype.card (Equiv.Perm α) / Fintype.card α := by
  have h : ∀ y, (goodPerms w y ∅ B).card = (goodPerms w x ∅ B).card := by
    intro y
    refine card_bij' (fun σ _ => Equiv.swap x y * σ) (fun σ _ => Equiv.swap x y * σ) ?_ ?_ ?_ ?_
    · intro σ hσ; simp [goodPerms] at hσ ⊢; simp [hσ]
    · intro σ hσ; simp [goodPerms] at hσ ⊢; simp [hσ]
    · intro σ _; ext; simp
    · intro σ _; ext; simp
  have h2 : Fintype.card (Equiv.Perm α) = ∑ y : α, (goodPerms w y ∅ B).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => σ w) (t := univ)
      (by simp)]
    simp [goodPerms]
  simp only [h, sum_const, card_univ, smul_eq_mul] at h2
  have : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨w⟩
  rw [h2]; push_cast; field_simp

theorem goodPerms_card (w x : α) (A B : Finset α) (hx : x ∉ B) (hw : w ∉ A) :
    ((goodPerms w x A B).card : ℝ) ≤ Fintype.card (Equiv.Perm α) / Fintype.card α *
      Real.exp (-((A.card : ℝ) * B.card) / Fintype.card α) := by
  induction A using Finset.induction_on with
  | empty => rw [goodPerms_empty]; simp
  | insert y A hy ih =>
    simp only [mem_insert, not_or] at hw
    refine (goodPerms_step w x A B hx y hy (Ne.symm hw.1)).trans ?_
    refine (mul_le_mul_of_nonneg_right (ih hw.2) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, card_insert_of_notMem hy]
    congr 2; push_cast; ring

end Perm

/-! ### Path lists -/

/-- Last vertex of `v :: l`. -/
def fin {V : Type} : V → List V → V
  | v, [] => v
  | _, w :: l => fin w l

theorem fin_mem {V : Type} : ∀ (l : List V) (v : V), fin v l ∈ v :: l
  | [], v => by simp [fin]
  | w :: l, v => List.mem_cons_of_mem _ (fin_mem l w)

theorem Inc.mono {V : Type} {A : V → V → Prop} {t : V → V → ℕ} {a b : ℕ} (h : a ≤ b) {v : V} :
    ∀ {l : List V}, Inc A t b v l → Inc A t a v l
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, h.trans h2, h3⟩

section Alt
variable {α : Type}

theorem countP_start {t : Bool × α → Bool × α → ℕ} (s : Bool) :
    ∀ (l : List (Bool × α)) (lo : ℕ) (v : Bool × α), Inc Bip t lo v l →
      l.countP (fun x => x.1 = s) = if s = v.1 then l.length / 2 else (l.length + 1) / 2
  | [], _, v, _ => by simp
  | w :: l, _, v, ⟨h1, _, h3⟩ => by
    have ih := countP_start s l _ w h3
    have h1 : v.1 ≠ w.1 := h1
    rw [List.countP_cons, ih, List.length_cons]
    revert h1
    cases s <;> cases v.1 <;> cases w.1 <;> simp <;> omega

theorem countP_fin {t : Bool × α → Bool × α → ℕ} :
    ∀ (l : List (Bool × α)) (lo : ℕ) (v : Bool × α), Inc Bip t lo v l →
      (v :: l).countP (fun x => x.1 = (fin v l).1) = l.length / 2 + 1 ∧
      ((fin v l).1 = v.1 ↔ l.length % 2 = 0)
  | [], _, v, _ => by simp [fin]
  | w :: l, _, v, ⟨h1, _, h3⟩ => by
    obtain ⟨h4, h5⟩ := countP_fin l _ w h3
    have h1 : v.1 ≠ w.1 := h1
    change (v :: w :: l).countP (fun x => x.1 = (fin w l).1) = _ ∧ ((fin w l).1 = v.1 ↔ _)
    rw [List.countP_cons, h4, List.length_cons]
    revert h1 h5
    generalize (fin w l).1 = s
    cases s <;> cases v.1 <;> cases w.1 <;> simp <;> omega

variable [Fintype α] [DecidableEq α]

/-- Labels on side `s` occurring in `l`. -/
def side (s : Bool) (l : List (Bool × α)) : Finset α := univ.filter fun x => (s, x) ∈ l

theorem card_side (s : Bool) (l : List (Bool × α)) (hl : l.Nodup) :
    (side s l).card = l.countP (fun x => x.1 = s) := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.filter (fun x => decide (x.1 = s)))]
  refine card_bij (fun x _ => (s, x)) ?_ ?_ ?_
  · intro x hx; simpa [side] using hx
  · intro a _ b _ h; simpa using h
  · rintro ⟨a, b⟩ hb
    simp at hb
    exact ⟨b, by simp [side, ← hb.2, hb.1], by simp [hb.2]⟩

/-- Labels visited on the side of the last vertex, other than the last vertex. -/
def endSet (v : Bool × α) (l : List (Bool × α)) : Finset α :=
  (side (fin v l).1 (v :: l)).erase (fin v l).2

theorem card_endSet {t : Bool × α → Bool × α → ℕ} {lo : ℕ} {v : Bool × α}
    {l : List (Bool × α)} (h : Inc Bip t lo v l) (hn : (v :: l).Nodup) :
    (endSet v l).card = l.length / 2 := by
  have : (fin v l).2 ∈ side (fin v l).1 (v :: l) := by
    simp only [side, mem_filter, mem_univ, true_and]; exact fin_mem l v
  rw [endSet, card_erase_of_mem this, card_side _ _ hn, (countP_fin l lo v h).1]; simp

theorem card_startSet {t : Bool × α → Bool × α → ℕ} {lo : ℕ} {v : Bool × α}
    {l : List (Bool × α)} (h : Inc Bip t lo v l) (hn : (v :: l).Nodup) :
    (side v.1 l).card = l.length / 2 := by
  rw [card_side _ _ hn.of_cons, countP_start v.1 l lo v h]; simp

end Alt

/-! ### Combining two labellings -/

section Comb
variable {α : Type}

/-- Halves `i`; inside equal halves use `t1`, across use `M + t2` relabelled by `σ`. -/
def comb (M : ℕ) (t1 t2 : Bool × α → Bool × α → ℕ) (σ : Equiv.Perm α)
    (v w : Bool × (Bool × α)) : ℕ :=
  if v.2.1 = w.2.1 then t1 (v.1, v.2.2) (w.1, w.2.2) else M + t2 (v.1, σ v.2.2) (w.1, σ w.2.2)

def emb1 (i : Bool) (x : Bool × α) : Bool × (Bool × α) := (x.1, (i, x.2))
def emb2 (σ : Equiv.Perm α) (c : Bool) (x : Bool × α) : Bool × (Bool × α) :=
  (x.1, (xor x.1 c, σ.symm x.2))

variable {M : ℕ} {t1 t2 : Bool × α → Bool × α → ℕ} {σ : Equiv.Perm α}

theorem split2 (h1 : ∀ v w, t1 v w < M) : ∀ (l : List (Bool × (Bool × α))) (lo : ℕ) (v), M ≤ lo →
    Inc Bip (comb M t1 t2 σ) lo v l →
    ∃ l2, l = l2.map (emb2 σ (xor v.1 v.2.1)) ∧ Inc Bip t2 (lo - M) (v.1, σ v.2.2) l2
  | [], _, _, _, _ => ⟨[], rfl, trivial⟩
  | w :: l, lo, v, hlo, ⟨ha, hb, hc⟩ => by
    have hne : v.2.1 ≠ w.2.1 := by
      intro h
      have := h1 (v.1, v.2.2) (w.1, w.2.2)
      simp only [comb, h, ite_eq_left] at hb
      omega
    have ha : v.1 ≠ w.1 := ha
    have hcv : comb M t1 t2 σ v w = M + t2 (v.1, σ v.2.2) (w.1, σ w.2.2) := by
      simp [comb, hne]
    obtain ⟨l2, h2, h3⟩ := split2 h1 l _ w (hlo.trans hb) hc
    have hx : xor v.1 v.2.1 = xor w.1 w.2.1 := by
      revert ha hne; cases v.1 <;> cases w.1 <;> cases v.2.1 <;> cases w.2.1 <;> simp
    refine ⟨(w.1, σ w.2.2) :: l2, ?_, ha, ?_, ?_⟩
    · rw [hx, List.map_cons, ← h2]
      congr 1
      obtain ⟨a, b, c⟩ := w
      simp [emb2]
    · rw [hcv] at hb; omega
    · rw [hcv] at h3; simpa using h3

theorem split1 (h1 : ∀ v w, t1 v w < M) : ∀ (l : List (Bool × (Bool × α))) (lo : ℕ) (v),
    Inc Bip (comb M t1 t2 σ) lo v l →
    ∃ l1 l2, l = l1.map (emb1 v.2.1) ++
        l2.map (emb2 σ (xor (fin (v.1, v.2.2) l1).1 v.2.1)) ∧
      Inc Bip t1 lo (v.1, v.2.2) l1 ∧
      Inc Bip t2 0 ((fin (v.1, v.2.2) l1).1, σ (fin (v.1, v.2.2) l1).2) l2
  | [], _, _, _ => ⟨[], [], rfl, trivial, trivial⟩
  | w :: l, lo, v, h => by
    obtain ⟨ha, hb, hc⟩ := h
    by_cases he : v.2.1 = w.2.1
    · obtain ⟨l1, l2, h2, h3, h4⟩ := split1 h1 l _ w hc
      have hcv : comb M t1 t2 σ v w = t1 (v.1, v.2.2) (w.1, w.2.2) := by simp [comb, he]
      rw [hcv] at hb h3
      refine ⟨(w.1, w.2.2) :: l1, l2, ?_, ⟨ha, hb, h3⟩, h4⟩
      rw [List.map_cons, List.cons_append]
      simp only [fin]
      rw [he, ← h2]; rfl
    · have hcv : comb M t1 t2 σ v w = M + t2 (v.1, σ v.2.2) (w.1, σ w.2.2) := by
        simp [comb, he]
      obtain ⟨l2, h2, h3⟩ := split2 h1 (w :: l) (comb M t1 t2 σ v w) v (by omega) ⟨ha, le_rfl, hc⟩
      exact ⟨[], l2, by simpa [fin] using h2, trivial, h3.mono (Nat.zero_le _)⟩

theorem fin_emb1 (i : Bool) : ∀ (l : List (Bool × α)) (v : Bool × α),
    emb1 i (fin v l) ∈ emb1 i v :: l.map (emb1 i) := fun l v => by
  have := List.mem_map_of_mem (f := emb1 i) (fin_mem l v)
  simpa using this

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem mem_paths {t : Bool × α → Bool × α → ℕ} {v : Bool × α} {r : ℕ} {l : List (Bool × α)} :
    l ∈ paths t v r ↔ l.length = r ∧ (v :: l).Nodup ∧ Inc Bip t 0 v l := by
  simp [paths]

/-- Second halves compatible with a first half `l1` from `v`. -/
noncomputable def seconds (t2 : Bool × α → Bool × α → ℕ) (σ : Equiv.Perm α) (v : Bool × α)
    (l1 : List (Bool × α)) (r : ℕ) : Finset (List (Bool × α)) :=
  (paths t2 ((fin v l1).1, σ (fin v l1).2) r).filter fun l2 =>
    ∀ y ∈ endSet v l1, σ y ∉ side (fin v l1).1 l2

theorem paths_comb (h1 : ∀ v w, t1 v w < M) (v : Bool × (Bool × α)) (r : ℕ) :
    (paths (comb M t1 t2 σ) v r).card ≤ ∑ q ∈ antidiagonal r,
      ∑ l1 ∈ paths t1 (v.1, v.2.2) q.1, (seconds t2 σ (v.1, v.2.2) l1 q.2).card := by
  classical
  calc _ ≤ ((antidiagonal r).biUnion fun q => (paths t1 (v.1, v.2.2) q.1).biUnion fun l1 =>
        (seconds t2 σ (v.1, v.2.2) l1 q.2).image fun l2 =>
          l1.map (emb1 v.2.1) ++ l2.map (emb2 σ (xor (fin (v.1, v.2.2) l1).1 v.2.1))).card := ?_
    _ ≤ _ := card_biUnion_le.trans <| sum_le_sum fun q _ => card_biUnion_le.trans <|
        sum_le_sum fun l1 _ => card_image_le
  apply card_le_card
  intro l hl
  obtain ⟨hr, hn, hi⟩ := mem_paths.1 hl
  obtain ⟨l1, l2, he, hi1, hi2⟩ := split1 h1 l 0 v hi
  set u : Bool × α := (v.1, v.2.2) with hu
  have hv : v = emb1 v.2.1 u := rfl
  have hn' : ((u :: l1).map (emb1 v.2.1) ++
      l2.map (emb2 σ (xor (fin u l1).1 v.2.1))).Nodup := by
    rw [List.map_cons, List.cons_append, ← he, ← hv]; exact hn
  rw [List.nodup_append] at hn'
  obtain ⟨n1, n2, n3⟩ := hn'
  have key : ∀ x, (((fin u l1).1, x) ∈ u :: l1) → ((fin u l1).1, σ x) ∉ l2 := by
    intro x hx hx2
    refine n3 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hx2) ?_
    simp [emb1, emb2]
  simp only [mem_biUnion, mem_image, HasAntidiagonal.mem_antidiagonal]
  refine ⟨(l1.length, l2.length), by rw [← hr, he]; simp, l1, ?_, l2, ?_, he.symm⟩
  · exact mem_paths.2 ⟨rfl, n1.of_map, hi1⟩
  · rw [seconds, mem_filter]
    refine ⟨mem_paths.2 ⟨rfl, List.nodup_cons.2 ⟨key _ (fin_mem l1 u), n2.of_map⟩, hi2⟩, ?_⟩
    intro y hy
    simp only [endSet, mem_erase, side, mem_filter, mem_univ, true_and] at hy ⊢
    exact key y hy.2

end Comb

/-! ### The arithmetic of the exponent -/

theorem psi_step (k r1 r2 : ℕ) :
    psi (k + 1) (r1 + r2) ≤ psi k r1 + psi k r2 +
      ((r1 / 2 : ℕ) : ℝ) * ((r2 / 2 : ℕ) : ℝ) / 2 ^ k := by
  have hm : (0:ℝ) < 2 ^ k := by positivity
  have hf : ((r1 : ℝ) * r2 - r1 - r2) / 4 ≤ ((r1 / 2 : ℕ) : ℝ) * ((r2 / 2 : ℕ) : ℝ) := by
    have e1 : (r1 : ℝ) ≤ 2 * ((r1 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
    have e2 : (r2 : ℝ) ≤ 2 * ((r2 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
    have p1 : (0:ℝ) ≤ ((r1 / 2 : ℕ) : ℝ) := by positivity
    have p2 : (0:ℝ) ≤ ((r2 / 2 : ℕ) : ℝ) := by positivity
    rcases Nat.eq_zero_or_pos r1 with h | h
    · subst h; simp; linarith [(Nat.cast_nonneg r2 : (0:ℝ) ≤ r2)]
    rcases Nat.eq_zero_or_pos r2 with h' | h'
    · subst h'; simp; linarith [(Nat.cast_nonneg r1 : (0:ℝ) ≤ r1)]
    have q1 : (1:ℝ) ≤ r1 := by exact_mod_cast h
    have q2 : (1:ℝ) ≤ r2 := by exact_mod_cast h'
    nlinarith [mul_le_mul (sub_le_iff_le_add.2 e1) (sub_le_iff_le_add.2 e2) (by linarith) (by linarith)]
  have h2 : psi k r1 + psi k r2 + (((r1 : ℝ) * r2 - r1 - r2) / 4) / 2 ^ k - psi (k + 1) (r1 + r2)
      = k * ((r1 : ℝ) - r2) ^ 2 / (16 * 2 ^ k) := by
    simp only [psi, pow_succ]; push_cast; field_simp; ring
  have h3 : 0 ≤ (k:ℝ) * ((r1 : ℝ) - r2) ^ 2 / (16 * 2 ^ k) := by positivity
  have h4 := div_le_div_of_nonneg_right hf hm.le
  linarith

/-! ### The step -/

theorem inner {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (hα : Fintype.card α = 2 ^ k)
    {Ω : Type} [Fintype Ω] (t : Ω → Bool × α → Bool × α → ℕ)
    (hb : ∀ v r, (∑ ω, ((paths (t ω) v r).card : ℝ)) ≤
      Fintype.card Ω * ((2 ^ k).choose r * Real.exp (-psi k r)))
    {t1 : Bool × α → Bool × α → ℕ} {v : Bool × α} {r1 : ℕ} {l1 : List (Bool × α)}
    (hl : l1 ∈ paths t1 v r1) (r2 : ℕ) :
    ∑ ω, ∑ σ : Equiv.Perm α, ((seconds (t ω) σ v l1 r2).card : ℝ) ≤
      Fintype.card (Equiv.Perm α) * (Fintype.card Ω * ((2 ^ k).choose r2 * Real.exp (-psi k r2)))
        * Real.exp (-(((r1 / 2 : ℕ) : ℝ) * ((r2 / 2 : ℕ) : ℝ) / 2 ^ k)) := by
  obtain ⟨hr1, hn1, hi1⟩ := mem_paths.1 hl
  set w := fin v l1 with hw
  set A := endSet v l1 with hA
  have hAc : A.card = r1 / 2 := by rw [hA, card_endSet hi1 hn1, hr1]
  have hwA : w.2 ∉ A := by simp [hA, endSet, ← hw]
  set P : ℝ := (Fintype.card (Equiv.Perm α) : ℝ) with hP
  set E : ℝ := Real.exp (-(((r1 / 2 : ℕ) : ℝ) * ((r2 / 2 : ℕ) : ℝ) / 2 ^ k)) with hE
  have step : ∀ ω, ∑ σ : Equiv.Perm α, ((seconds (t ω) σ v l1 r2).card : ℝ) ≤
      ∑ x : α, ((paths (t ω) (w.1, x) r2).card : ℝ) * (P / 2 ^ k * E) := by
    intro ω
    have e1 : ∀ σ : Equiv.Perm α, ((seconds (t ω) σ v l1 r2).card : ℝ) =
        ∑ x : α, ∑ l2 ∈ paths (t ω) (w.1, x) r2,
          if σ ∈ goodPerms w.2 x A (side w.1 l2) then (1:ℝ) else 0 := by
      intro σ
      rw [sum_eq_single (σ w.2)]
      · rw [seconds, card_filter]; push_cast
        refine sum_congr rfl fun l2 _ => ?_
        simp only [goodPerms, mem_filter, mem_univ, true_and]
        rfl
      · intro x _ hx
        refine sum_eq_zero fun l2 _ => ite_eq_right ?_
        simp only [goodPerms, mem_filter, mem_univ, true_and]
        exact fun h => hx h.1.symm
      · simp
    rw [sum_congr rfl fun σ _ => e1 σ, sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun l2 h2 => ?_
    obtain ⟨hr2, hn2, hi2⟩ := mem_paths.1 h2
    have hB : (side w.1 l2).card = r2 / 2 := by
      rw [← hr2]; exact card_startSet (v := (w.1, x)) hi2 hn2
    have hxB : x ∉ side w.1 l2 := by
      simpa [side] using (List.nodup_cons.1 hn2).1
    have := goodPerms_card w.2 x A (side w.1 l2) hxB hwA
    rw [hAc, hB, hα] at this
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    refine this.trans_eq ?_
    rw [hE, neg_div]; push_cast; rfl
  calc _ ≤ ∑ ω, ∑ x : α, ((paths (t ω) (w.1, x) r2).card : ℝ) * (P / 2 ^ k * E) :=
        sum_le_sum fun ω _ => step ω
    _ = ∑ x : α, (∑ ω, ((paths (t ω) (w.1, x) r2).card : ℝ)) * (P / 2 ^ k * E) := by
        rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ _x : α, (Fintype.card Ω * ((2 ^ k).choose r2 * Real.exp (-psi k r2))) *
          (P / 2 ^ k * E) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hb _ _) (by positivity)
    _ = _ := by
        rw [sum_const, card_univ, hα, nsmul_eq_mul]; push_cast; field_simp

theorem familyStep (α : Type) [Fintype α] (k : ℕ) (hα : Fintype.card α = 2 ^ k)
    (h : Family α k) : Family (Bool × α) (k + 1) := by
  classical
  obtain ⟨Ω, _, _, t, hlt, hsymm, hb⟩ := h
  refine ⟨Ω × (Ω × Equiv.Perm α), inferInstance, inferInstance,
    fun ω => comb (2 ^ k) (t ω.1) (t ω.2.1) ω.2.2, ?_, ?_, ?_⟩
  · intro ω v w
    have h1 := hlt ω.1 (v.1, v.2.2) (w.1, w.2.2)
    have h2 := hlt ω.2.1 (v.1, ω.2.2 v.2.2) (w.1, ω.2.2 w.2.2)
    simp only [comb, pow_succ]; split_ifs <;> omega
  · intro ω v w
    simp only [comb, eq_comm (a := v.2.1)]
    rw [hsymm ω.1, hsymm ω.2.1]
  · intro v r
    set u : Bool × α := (v.1, v.2.2) with hu
    set O : ℝ := (Fintype.card Ω : ℝ) with hO
    set P : ℝ := (Fintype.card (Equiv.Perm α) : ℝ) with hP
    let D : ℕ → ℝ := fun s => (2 ^ k).choose s * Real.exp (-psi k s)
    let E : ℕ → ℕ → ℝ := fun a b =>
      Real.exp (-(((a / 2 : ℕ) : ℝ) * ((b / 2 : ℕ) : ℝ) / 2 ^ k))
    calc _ ≤ ∑ ω : Ω × (Ω × Equiv.Perm α), ∑ q ∈ antidiagonal r, ∑ l1 ∈ paths (t ω.1) u q.1,
            ((seconds (t ω.2.1) ω.2.2 u l1 q.2).card : ℝ) := by
          refine sum_le_sum fun ω _ => ?_
          exact_mod_cast paths_comb (σ := ω.2.2) (t2 := t ω.2.1) (hlt ω.1) v r
      _ = ∑ q ∈ antidiagonal r, ∑ ω1, ∑ l1 ∈ paths (t ω1) u q.1,
            ∑ ω2, ∑ σ : Equiv.Perm α, ((seconds (t ω2) σ u l1 q.2).card : ℝ) := by
          rw [sum_comm]
          refine sum_congr rfl fun q _ => ?_
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun ω1 _ => ?_
          dsimp only
          rw [sum_comm]
          refine sum_congr rfl fun l1 _ => ?_
          rw [Fintype.sum_prod_type]
      _ ≤ ∑ q ∈ antidiagonal r, ∑ ω1, ∑ _l1 ∈ paths (t ω1) u q.1,
            P * (O * D q.2) * E q.1 q.2 := by
          refine sum_le_sum fun q _ => sum_le_sum fun ω1 _ => sum_le_sum fun l1 hl => ?_
          exact inner hα t hb hl q.2
      _ = ∑ q ∈ antidiagonal r, (∑ ω1, ((paths (t ω1) u q.1).card : ℝ)) *
            (P * (O * D q.2) * E q.1 q.2) := by
          refine sum_congr rfl fun q _ => ?_
          simp only [sum_const, nsmul_eq_mul, sum_mul]
      _ ≤ ∑ q ∈ antidiagonal r, (O * D q.1) * (P * (O * D q.2) * E q.1 q.2) := by
          refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hb u q.1) ?_
          simp only [D, E, hP, hO]; positivity
      _ ≤ ∑ q ∈ antidiagonal r, (O * (O * P)) * (((2 ^ k).choose q.1 * (2 ^ k).choose q.2 : ℝ) *
            Real.exp (-psi (k + 1) r)) := by
          refine sum_le_sum fun q hq => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hq
          have := psi_step k q.1 q.2
          rw [hq] at this
          have h5 : Real.exp (-psi k q.1) * Real.exp (-psi k q.2) * E q.1 q.2 ≤
              Real.exp (-psi (k + 1) r) := by
            simp only [E]
            rw [← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.2; linarith
          calc _ = (O * (O * P)) * (((2 ^ k).choose q.1 * (2 ^ k).choose q.2 : ℝ) *
                (Real.exp (-psi k q.1) * Real.exp (-psi k q.2) * E q.1 q.2)) := by
                simp only [D]; ring
            _ ≤ _ := by gcongr
      _ = _ := by
          rw [← mul_sum, ← sum_mul, pow_succ, mul_two, Nat.add_choose_eq]
          simp only [Fintype.card_prod]; push_cast; rfl

end IncPaths
