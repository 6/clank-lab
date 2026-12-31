import Mathlib

/-!
# Sums of periodic functions over boxes, and removing points evenly
-/

namespace DensityShiftD

open Finset

/-- Number of elements of `J` in the residue class of `r`. -/
def mult (M : ℤ) (J : Finset ℤ) (r : ℤ) : ℕ := (J.filter (fun x => x % M = r)).card

lemma sum_box_mod {d : ℕ} {M : ℤ} (hM : 0 < M) (q : (Fin d → ℤ) → ℤ) (J : Fin d → Finset ℤ) :
    ∑ z ∈ Fintype.piFinset J, q (fun i => z i % M) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin d => Ico 0 M), q r * ∏ i, (mult M (J i) (r i) : ℤ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z i => z i % M)
    (t := Fintype.piFinset (fun _ : Fin d => Ico 0 M))]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => q r) (fun z hz => by rw [(mem_filter.1 hz).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have : (Fintype.piFinset J).filter (fun z => (fun i => z i % M) = r) =
        Fintype.piFinset fun i => (J i).filter (fun x => x % M = r i) := by
      ext z
      simp only [mem_filter, Fintype.mem_piFinset, funext_iff]
      exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [this, Fintype.card_piFinset]; unfold mult; push_cast; rfl
  · intro z _
    simp only [Fintype.mem_piFinset, mem_Ico]
    exact fun i => ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩

/-- A full period hits every residue once. -/
lemma mult_period {M : ℤ} (hM : 0 < M) (u r : ℤ) (hr : r ∈ Ico 0 M) :
    mult M (Ico u (u + M)) r = 1 := by
  rw [mem_Ico] at hr
  unfold mult
  rw [Finset.card_eq_one]
  refine ⟨u + (r - u) % M, ?_⟩
  have h1 := Int.emod_nonneg (r - u) hM.ne'
  have h2 := Int.emod_lt_of_pos (r - u) hM
  have h3 : (u + (r - u) % M) % M = r := by
    rw [Int.add_emod_emod, add_sub_cancel]; exact Int.emod_eq_of_lt hr.1 hr.2
  ext x
  simp only [mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨h4, h5⟩, h6⟩
    have h7 : (x - (u + (r - u) % M)) % M = 0 := by
      rw [Int.sub_emod, h6, h3]; simp
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h7
    have : k = 0 := by
      have a1 : k < 1 := by by_contra hc; push Not at hc; nlinarith
      have a2 : -1 < k := by by_contra hc; push Not at hc; nlinarith
      omega
    subst this; linarith
  · rintro rfl; exact ⟨⟨by omega, by omega⟩, h3⟩

lemma mult_plus {M : ℤ} (hM : 0 < M) {u t r : ℤ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hut : u + t ≤ M)
    (hr : r ∈ Ico 0 M) :
    mult M (Ico u (u + (M + t))) r = 1 + if r ∈ Ico u (u + t) then 1 else 0 := by
  have h1 : Ico u (u + (M + t)) = Ico u (u + M) ∪ Ico (u + M) (u + (M + t)) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have h0 := mult_period hM u r hr
  unfold mult at h0 ⊢
  rw [← h0, h1, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  rw [h0]; congr 1
  rw [mem_Ico] at hr
  have h2 : ∀ x ∈ Ico (u + M) (u + (M + t)), x % M = x - M := fun x hx => by
    rw [mem_Ico] at hx
    rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  split_ifs with h
  · rw [mem_Ico] at h
    rw [Finset.card_eq_one]
    refine ⟨r + M, ?_⟩
    ext x; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h3, h4⟩; rw [h2 x h3] at h4; omega
    · rintro rfl
      have h3 : r + M ∈ Ico (u + M) (u + (M + t)) := by rw [mem_Ico]; omega
      exact ⟨h3, by rw [h2 _ h3]; ring⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx h4
    rw [h2 x hx] at h4; rw [mem_Ico] at hx h; omega

/-- A shorter interval misses a set of residues of the complementary size. -/
lemma mult_minus {M : ℤ} (hM : 0 < M) {u s : ℤ} (hs : 0 ≤ s) (hsM : s ≤ M) :
    ∃ I : Finset ℤ, I ⊆ Ico 0 M ∧ (I.card : ℤ) = M - s ∧
      ∀ r ∈ Ico 0 M, (mult M (Ico u (u + s)) r : ℤ) = 1 - if r ∈ I then 1 else 0 := by
  classical
  have hle : ∀ r ∈ Ico 0 M, mult M (Ico u (u + s)) r ≤ 1 := by
    intro r hr
    rw [← mult_period hM u r hr]
    exact Finset.card_le_card (filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))
  have hv : ∀ r ∈ Ico 0 M, (mult M (Ico u (u + s)) r : ℤ) =
      1 - if r ∈ (Ico 0 M).filter (fun r => mult M (Ico u (u + s)) r = 0) then 1 else 0 := by
    intro r hr
    have := hle r hr
    by_cases h : mult M (Ico u (u + s)) r = 0
    · simp [h, hr]
    · rw [if_neg (by simp [h])]; omega
  refine ⟨_, filter_subset _ _, ?_, hv⟩
  have h1 : (∑ r ∈ Ico 0 M, (mult M (Ico u (u + s)) r : ℤ)) = s := by
    have h2 := Finset.card_eq_sum_card_fiberwise (f := fun x : ℤ => x % M) (s := Ico u (u + s))
      (t := Ico 0 M) (fun x _ => by
        simp only [Finset.mem_coe, mem_Ico]
        exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩)
    have h3 : ((Ico u (u + s)).card : ℤ) = s := by simp [hs]
    refine Eq.trans ?_ h3
    rw [h2]; push_cast; rfl
  rw [Finset.sum_congr rfl hv, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (filter_subset _ _)] at h1
  simp only [sum_const, Int.card_Ico, nsmul_eq_mul, mul_one] at h1
  have : ((M - 0).toNat : ℤ) = M := by omega
  rw [this] at h1; linarith

/-- `∏ (1 + [i ∈ A]) ≤ 1 + |A| + 2^d · #{pairs}`. -/
lemma prod_plus_le {d : ℕ} (e : Fin d → Prop) [DecidablePred e] :
    ∏ i, (1 + (if e i then 1 else 0) : ℤ) ≤ 1 + ∑ i, (if e i then 1 else 0 : ℤ) +
      2 ^ d * ∑ i, ∑ j ∈ univ.erase i, (if e i ∧ e j then 1 else 0 : ℤ) := by
  have hnn : ∀ i, (0 : ℤ) ≤ ∑ j ∈ univ.erase i, (if e i ∧ e j then 1 else 0 : ℤ) := fun i =>
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hnn2 : (0 : ℤ) ≤ ∑ i, (if e i then 1 else 0 : ℤ) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  by_cases h : ∃ i j, i ≠ j ∧ e i ∧ e j
  · obtain ⟨i, j, hij, hi, hj⟩ := h
    have h1 : (1 : ℤ) ≤ ∑ i, ∑ j ∈ univ.erase i, (if e i ∧ e j then 1 else 0 : ℤ) := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => (if e i ∧ e j then 1 else 0 : ℤ))
        (fun j _ => by split_ifs <;> norm_num)
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩))
      simp [hi, hj]
    have h2 : ∏ i, (1 + (if e i then 1 else 0) : ℤ) ≤ ∏ _i : Fin d, (2 : ℤ) :=
      Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> norm_num)
        (fun i _ => by split_ifs <;> norm_num)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h3 : (0 : ℤ) < 2 ^ d := by positivity
    nlinarith
  · push Not at h
    have h0 : (0 : ℤ) ≤ 2 ^ d * ∑ i, ∑ j ∈ univ.erase i, (if e i ∧ e j then 1 else 0 : ℤ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hnn i)
    by_cases hi : ∃ i, e i
    · obtain ⟨i, hi⟩ := hi
      have h1 : ∀ j ∈ univ.erase i, ¬ e j := fun j hj => h i j (Finset.ne_of_mem_erase hj).symm hi
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        Finset.prod_congr rfl (g := fun _ => 1) (fun j hj => by simp [h1 j hj]),
        ← Finset.add_sum_erase _ (fun i => (if e i then 1 else 0 : ℤ)) (Finset.mem_univ i),
        Finset.sum_congr rfl (g := fun _ => 0) (fun j hj => by simp [h1 j hj])]
      simp only [hi, if_true, prod_const_one, sum_const_zero]; linarith
    · push Not at hi
      have : ∏ i, (1 + (if e i then 1 else 0) : ℤ) = 1 := by simp [hi]
      linarith

/-- `∏ (1 - [i ∈ A]) ≤ 1 - |A| + #{pairs}`. -/
lemma prod_minus_le {d : ℕ} (e : Fin d → Prop) [DecidablePred e] :
    ∏ i, (1 - (if e i then 1 else 0) : ℤ) ≤ 1 - ∑ i, (if e i then 1 else 0 : ℤ) +
      ∑ i, ∑ j ∈ univ.erase i, (if e i ∧ e j then 1 else 0 : ℤ) := by
  have hnn : ∀ i, (0 : ℤ) ≤ ∑ j ∈ univ.erase i, (if e i ∧ e j then 1 else 0 : ℤ) := fun i =>
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  by_cases hi : ∃ i, e i
  · obtain ⟨i, hi⟩ := hi
    have h0 : ∏ i, (1 - (if e i then 1 else 0) : ℤ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    have h1 := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase univ (fun i => (if e i then 1 else 0 : ℤ)) (Finset.mem_univ i)
    simp only [hi, true_and, if_true] at h1 h2
    linarith
  · push Not at hi
    simp [hi]

/-- Remove `R` points of `S` so that no fibre of the `f i` loses more than `l`. -/
lemma exists_even_removal {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (S : Finset α) (f : ι → α → ℤ) (l m R : ℕ)
    (hm : ∀ i c, (S.filter (fun z => f i z = c)).card ≤ m)
    (hR : m * (Fintype.card ι * R) < l * (S.card - R)) (hRS : R ≤ S.card) :
    ∃ T ⊆ S, T.card = R ∧ ∀ i c, (T.filter (fun z => f i z = c)).card ≤ l := by
  classical
  have main : ∀ r ≤ R, ∃ T ⊆ S, T.card = r ∧ ∀ i c, (T.filter (fun z => f i z = c)).card ≤ l := by
    intro r
    induction r with
    | zero => intro _; exact ⟨∅, by simp, by simp, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨T, hTS, hTc, hT⟩ := ih (by omega)
      by_cases h : ∃ z ∈ S \ T, ∀ i, (T.filter (fun y => f i y = f i z)).card < l
      · obtain ⟨z, hz, hzl⟩ := h
        rw [mem_sdiff] at hz
        refine ⟨insert z T, insert_subset hz.1 hTS, by rw [card_insert_of_notMem hz.2, hTc], ?_⟩
        intro i c
        rw [filter_insert]
        split_ifs with hc
        · refine (card_insert_le _ _).trans ?_
          rw [← hc]; exact hzl i
        · exact hT i c
      · exfalso
        push Not at h
        -- the full fibres cover `S \ T`
        let V : Finset (ι × ℤ) := (univ : Finset ι).biUnion fun i =>
          ((T.image (f i)).filter (fun c => l ≤ (T.filter (fun y => f i y = c)).card)).image
            (fun c => (i, c))
        have hl : 0 < l := by
          rcases Nat.eq_zero_or_pos l with h0 | h0
          · subst h0; simp at hR
          · exact h0
        have hcov : S \ T ⊆ V.biUnion fun p => S.filter (fun z => f p.1 z = p.2) := by
          intro z hz
          obtain ⟨i, hi⟩ := h z hz
          rw [mem_biUnion]
          refine ⟨(i, f i z), ?_, mem_filter.2 ⟨(mem_sdiff.1 hz).1, rfl⟩⟩
          simp only [V, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
          refine ⟨i, f i z, ⟨?_, hi⟩, rfl⟩
          have : 0 < (T.filter (fun y => f i y = f i z)).card := by omega
          obtain ⟨y, hy⟩ := Finset.card_pos.1 this
          exact ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩
        have h1 : (S \ T).card ≤ V.card * m := by
          refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun p _ => hm _ _
        have h2 : V.card * l ≤ Fintype.card ι * r := by
          have h3 : V.card ≤ ∑ i : ι, ((T.image (f i)).filter
              (fun c => l ≤ (T.filter (fun y => f i y = c)).card)).card :=
            card_biUnion_le.trans (Finset.sum_le_sum fun i _ => card_image_le)
          refine (Nat.mul_le_mul_right l h3).trans ?_
          rw [Finset.sum_mul, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← hTc, Finset.card_eq_sum_card_image (f i) T, ← smul_eq_mul, ← Finset.sum_const]
          refine (Finset.sum_le_sum fun c hc => (mem_filter.1 hc).2).trans ?_
          exact Finset.sum_le_sum_of_subset (filter_subset _ _)
        have h4 : (S \ T).card = S.card - r := by rw [card_sdiff_of_subset hTS, hTc]
        rw [h4] at h1
        have h5 : l * (S.card - R) ≤ l * (S.card - r) := Nat.mul_le_mul_left _ (by omega)
        have h6 : l * (S.card - r) ≤ m * (Fintype.card ι * r) := by
          calc l * (S.card - r) ≤ l * (V.card * m) := Nat.mul_le_mul_left _ h1
            _ = m * (V.card * l) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ h2
        have h7 : m * (Fintype.card ι * r) ≤ m * (Fintype.card ι * R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        omega
  exact main R le_rfl

end DensityShiftD
