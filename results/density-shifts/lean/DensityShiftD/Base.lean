import DensityShiftD.Par

/-!
# The periodic set: definition and sums over cubes
-/

namespace DensityShiftD

open Finset

/-- The periodic set: lattice points `lat` with at most one coordinate in the window, and all
switches in state `false`; `B` points in every slice through the window, at least `B + G` in the
others, `F` in total. -/
structure Base {d : ℕ} (P : Par d) (B G F : ℕ) where
  lat : Finset (Fin d → ℤ)
  sub : lat ⊆ P.box
  lam : ∀ z ∈ lat, Lam P.m z
  one : ∀ z ∈ lat, ∀ i j, z i < P.w → z j < P.w → i = j
  slice_in : ∀ (i : Fin d) (c : ℤ), 0 ≤ c → c < P.w →
    (lat.filter (fun z => z i = c)).card +
      ∑ X ∈ P.I, ((P.box.filter (fun z => z i = c)).filter (IsSw false X)).card = B
  slice_out : ∀ (i : Fin d) (c : ℤ), P.w ≤ c → c < P.M →
    B + G ≤ (lat.filter (fun z => z i = c)).card
  total : lat.card + ∑ X ∈ P.I, (P.box.filter (IsSw false X)).card = F

namespace Base

variable {d : ℕ} {P : Par d} {B G F : ℕ} (b : Base P B G F)

/-- The periodic set as a function on the period box. -/
def q (z : Fin d → ℤ) : ℤ := (if z ∈ b.lat then 1 else 0) + ∑ X ∈ P.I, swv false X z

lemma q_nonneg (z : Fin d → ℤ) : 0 ≤ b.q z := by
  unfold q swv
  have : (0 : ℤ) ≤ ∑ X ∈ P.I, (if IsSw false X z then 1 else 0 : ℤ) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  split_ifs <;> linarith

lemma sum_q (p : (Fin d → ℤ) → Prop) [DecidablePred p] :
    ∑ z ∈ P.box, b.q z * (if p z then 1 else 0) =
      ((b.lat.filter p).card : ℤ) +
        ∑ X ∈ P.I, (((P.box.filter p).filter (IsSw false X)).card : ℤ) := by
  unfold q
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · have h1 : b.lat.filter p = P.box.filter (fun z => z ∈ b.lat ∧ p z) := by
      ext z; simp only [mem_filter]
      exact ⟨fun h => ⟨b.sub h.1, h⟩, fun h => h.2⟩
    rw [h1, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h2 : z ∈ b.lat <;> by_cases h3 : p z <;> simp [h2, h3]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.filter_filter, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold swv
    by_cases h2 : IsSw false X z <;> by_cases h3 : p z <;> simp [h2, h3]

lemma sum_q_total : ∑ z ∈ P.box, b.q z = F := by
  have h := b.sum_q (fun _ => True)
  simp only [if_true, mul_one, filter_true] at h
  have h2 := b.total
  zify at h2; rw [h]; exact h2

lemma slab (i : Fin d) (A : Finset ℤ) :
    ∑ z ∈ P.box, b.q z * (if z i ∈ A then 1 else 0) =
      ∑ c ∈ A, ∑ z ∈ P.box, b.q z * (if z i = c then 1 else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]; congr 1; simp

lemma slab_in (i : Fin d) (A : Finset ℤ) (hA : ∀ c ∈ A, 0 ≤ c ∧ c < P.w) :
    ∑ z ∈ P.box, b.q z * (if z i ∈ A then 1 else 0) = A.card * B := by
  rw [slab, Finset.sum_congr rfl (g := fun _ => (B : ℤ)), Finset.sum_const, nsmul_eq_mul]
  intro c hc
  have h2 := b.slice_in i c (hA c hc).1 (hA c hc).2
  zify at h2; rw [b.sum_q]; exact h2

lemma slab_ge (i : Fin d) (A : Finset ℤ) (hA : A ⊆ Ico 0 (P.M : ℤ)) :
    (A.card * B + G * (A.filter (fun c => (P.w : ℤ) ≤ c)).card : ℤ) ≤
      ∑ z ∈ P.box, b.q z * (if z i ∈ A then 1 else 0) := by
  rw [slab, Finset.card_filter, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c hc => ?_
  have h0 := mem_Ico.1 (hA hc)
  rw [b.sum_q]
  by_cases h : (P.w : ℤ) ≤ c
  · have h1 := b.slice_out i c h h0.2
    have h2 : (0 : ℤ) ≤ ∑ X ∈ P.I,
        (((P.box.filter (fun z => z i = c)).filter (IsSw false X)).card : ℤ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [if_pos h]; push_cast at *; have : (B : ℤ) + G ≤ (b.lat.filter (fun z => z i = c)).card := by
      exact_mod_cast h1
    linarith
  · have h1 := b.slice_in i c h0.1 (by omega)
    zify at h1; rw [if_neg h, h1]; linarith

/-- Points in the intersection of two slabs. -/
lemma pair_le {i j : Fin d} (hij : i ≠ j) (A A' : Finset ℤ) {t : ℕ} (hA : A.card ≤ t)
    (hA' : A'.card ≤ t) :
    ∑ z ∈ P.box, b.q z * (if z i ∈ A ∧ z j ∈ A' then 1 else 0) ≤
      (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ) : ℤ) +
      P.M ^ (d - 3) * P.Q * t * ((A.filter (fun c => (P.w : ℤ) ≤ c)).card +
        (A'.filter (fun c => (P.w : ℤ) ≤ c)).card) := by
  classical
  obtain ⟨k, hki, hkj⟩ := P.exists_ne i j
  rw [b.sum_q]
  have hsw : ∑ X ∈ P.I, ((P.box.filter (fun z => z i ∈ A ∧ z j ∈ A')).filter
      (IsSw false X)).card ≤ 2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ) := by
    have h := P.sw_box_le (P.box.filter (fun z => z i ∈ A ∧ z j ∈ A')) (fun _ => false)
      (fun l => if l = i then A else if l = j then A' else Ico (0 : ℤ) P.M)
      (fun l => if l = i then t else if l = j then t else P.w) k
      (fun l _ => by
        split_ifs
        · exact Or.inl hA
        · exact Or.inl hA'
        · exact Or.inr le_rfl)
      (fun z hz l => by
        rw [mem_filter, Par.mem_box] at hz
        split_ifs with h1 h2
        · rw [h1]; exact hz.2.1
        · rw [h2]; exact hz.2.2
        · exact mem_Ico.2 (hz.1 l))
    rwa [Par.prod_two hij hki hkj] at h
  have hlam : ∀ C C' : Finset ℤ, (P.box.filter (fun z => Lam P.m z ∧
      ∀ l, z l ∈ (if l = i then C else if l = j then C' else Ico (0 : ℤ) P.M))).card ≤
      C.card * C'.card * P.M ^ (d - 3) * P.Q := by
    intro C C'
    have h := P.lam_box_le (fun l => if l = i then C else if l = j then C' else Ico (0 : ℤ) P.M)
      (fun l => if l = i then C.card else if l = j then C'.card else P.M) k
      (fun l _ => by
        split_ifs
        · exact Or.inl le_rfl
        · exact Or.inl le_rfl
        · exact Or.inr le_rfl)
    rwa [Par.prod_two hij hki hkj] at h
  set D := A.filter (fun c => (P.w : ℤ) ≤ c)
  set D' := A'.filter (fun c => (P.w : ℤ) ≤ c)
  have hcov : b.lat.filter (fun z => z i ∈ A ∧ z j ∈ A') ⊆
      (P.box.filter (fun z => Lam P.m z ∧
        ∀ l, z l ∈ (if l = i then D else if l = j then A' else Ico (0 : ℤ) P.M))) ∪
      (P.box.filter (fun z => Lam P.m z ∧
        ∀ l, z l ∈ (if l = i then A else if l = j then D' else Ico (0 : ℤ) P.M))) := by
    intro z hz
    rw [mem_filter] at hz
    have hb := Par.mem_box.1 (b.sub hz.1)
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : (P.w : ℤ) ≤ z i
    · refine Or.inl ⟨b.sub hz.1, b.lam z hz.1, fun l => ?_⟩
      split_ifs with h1 h2
      · rw [h1]; exact mem_filter.2 ⟨hz.2.1, h⟩
      · rw [h2]; exact hz.2.2
      · exact mem_Ico.2 (hb l)
    · refine Or.inr ⟨b.sub hz.1, b.lam z hz.1, fun l => ?_⟩
      split_ifs with h1 h2
      · rw [h1]; exact hz.2.1
      · rw [h2]; refine mem_filter.2 ⟨hz.2.2, ?_⟩
        by_contra h3
        exact hij (b.one z hz.1 i j (by omega) (by omega))
      · exact mem_Ico.2 (hb l)
  have h1 := (card_le_card hcov).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hlam D A') (hlam A D')))
  have h2 : D.card * A'.card * P.M ^ (d - 3) * P.Q + A.card * D'.card * P.M ^ (d - 3) * P.Q ≤
      P.M ^ (d - 3) * P.Q * t * (D.card + D'.card) := by
    have e1 : D.card * A'.card ≤ D.card * t := Nat.mul_le_mul_left _ hA'
    have e2 : A.card * D'.card ≤ t * D'.card := Nat.mul_le_mul_right _ hA
    calc _ ≤ D.card * t * P.M ^ (d - 3) * P.Q + t * D'.card * P.M ^ (d - 3) * P.Q := by gcongr
      _ = _ := by ring
  have h3 := h1.trans h2
  zify at h3 hsw
  push_cast at *
  linarith

lemma swap3 (S : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → Fin d → Fin d → ℤ) :
    ∑ z ∈ S, ∑ i, ∑ j ∈ univ.erase i, f z i j = ∑ i, ∑ j ∈ univ.erase i, ∑ z ∈ S, f z i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma sum_erase_le (f : Fin d → Fin d → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (h : ∀ i j, i ≠ j → f i j ≤ K) : ∑ i, ∑ j ∈ univ.erase i, f i j ≤ d * d * K := by
  have h1 : ∀ i : Fin d, ∑ j ∈ univ.erase i, f i j ≤ d * K := by
    intro i
    refine (Finset.sum_le_sum fun j hj => h i j (Finset.ne_of_mem_erase hj).symm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK
    have := Finset.card_erase_le (s := (univ : Finset (Fin d))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The periodic sum over a cube of side `M + t`. -/
lemma sum_plus (u : Fin d → ℤ) (t : ℕ) (hu : ∀ i, 0 ≤ u i) (hut : ∀ i, u i + t ≤ P.w) :
    ∑ z ∈ P.box, b.q z * ∏ i, (mult P.M (Ico (u i) (u i + (P.M + t))) (z i) : ℤ) ≤
      F + d * (t * B) + 2 ^ d * (d * d * (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ))) := by
  have hM : (0 : ℤ) < P.M := by exact_mod_cast P.M_pos
  have hwM : (P.w : ℤ) < P.M := by exact_mod_cast P.w_lt_M
  have h1 : ∀ z ∈ P.box, b.q z * ∏ i, (mult P.M (Ico (u i) (u i + (P.M + t))) (z i) : ℤ) ≤
      b.q z + ∑ i, b.q z * (if z i ∈ Ico (u i) (u i + t) then 1 else 0) +
        2 ^ d * ∑ i, ∑ j ∈ univ.erase i, b.q z *
          (if z i ∈ Ico (u i) (u i + t) ∧ z j ∈ Ico (u j) (u j + t) then 1 else 0) := by
    intro z hz
    have hz' := Par.mem_box.1 hz
    have h2 : ∏ i, (mult P.M (Ico (u i) (u i + (P.M + t))) (z i) : ℤ) =
        ∏ i, (1 + (if z i ∈ Ico (u i) (u i + t) then 1 else 0) : ℤ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mult_plus hM (hu i) (by positivity) (by have := hut i; omega) (mem_Ico.2 (hz' i))]
      push_cast; rfl
    rw [h2]
    refine (mul_le_mul_of_nonneg_left
      (prod_plus_le (fun i => z i ∈ Ico (u i) (u i + (t : ℤ)))) (b.q_nonneg z)).trans
      (le_of_eq ?_)
    simp only [← Finset.mul_sum]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, b.sum_q_total,
    ← Finset.mul_sum, swap3, Finset.sum_comm (s := P.box)]
  have h3 : ∀ i, ∑ z ∈ P.box, b.q z * (if z i ∈ Ico (u i) (u i + (t : ℤ)) then 1 else 0) =
      t * B := by
    intro i
    rw [b.slab_in i _ (fun c hc => by
      rw [mem_Ico] at hc; have := hu i; have := hut i; omega)]
    simp
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h4 : ∑ i : Fin d, ∑ j ∈ univ.erase i, ∑ z ∈ P.box, b.q z *
      (if z i ∈ Ico (u i) (u i + (t : ℤ)) ∧ z j ∈ Ico (u j) (u j + (t : ℤ)) then 1 else 0) ≤
      d * d * (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ)) := by
    refine sum_erase_le _ _ (by positivity) fun i j hij => ?_
    refine (b.pair_le hij _ _ (t := t) (by simp) (by simp)).trans (le_of_eq ?_)
    have h5 : ∀ i, ((Ico (u i) (u i + (t : ℤ))).filter (fun c => (P.w : ℤ) ≤ c)).card = 0 := by
      intro i
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc; rw [mem_Ico] at hc; have := hut i; omega
    rw [h5, h5]; push_cast; ring
  have h6 : (0 : ℤ) < 2 ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h6.le]

/-- The periodic sum over a cube of side `M`. -/
lemma sum_eq (u : Fin d → ℤ) :
    ∑ z ∈ P.box, b.q z * ∏ i, (mult P.M (Ico (u i) (u i + P.M)) (z i) : ℤ) = F := by
  have hM : (0 : ℤ) < P.M := by exact_mod_cast P.M_pos
  rw [← b.sum_q_total]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Par.mem_box.1 hz
  rw [Finset.prod_eq_one, mul_one]
  intro i _
  rw [mult_period hM _ _ (mem_Ico.2 (hz' i))]; rfl

/-- The periodic sum over a cube of side `M - t`. -/
lemma sum_minus (u : Fin d → ℤ) (t : ℕ) (ht : t ≤ P.M)
    (hG : 2 * d * (P.M ^ (d - 3) * P.Q * t) ≤ G) :
    ∑ z ∈ P.box, b.q z * ∏ i, (mult P.M (Ico (u i) (u i + (P.M - t))) (z i) : ℤ) ≤
      F - d * (t * B) + d * d * (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ)) := by
  have hM : (0 : ℤ) < P.M := by exact_mod_cast P.M_pos
  choose A hA hAc hAm using fun i => mult_minus hM (u := u i) (s := P.M - t) (by omega) (by omega)
  have hAc' : ∀ i, (A i).card = t := fun i => by have := hAc i; omega
  have h1 : ∀ z ∈ P.box, b.q z * ∏ i, (mult P.M (Ico (u i) (u i + (P.M - t))) (z i) : ℤ) ≤
      b.q z - ∑ i, b.q z * (if z i ∈ A i then 1 else 0) +
        ∑ i, ∑ j ∈ univ.erase i, b.q z * (if z i ∈ A i ∧ z j ∈ A j then 1 else 0) := by
    intro z hz
    have hz' := Par.mem_box.1 hz
    rw [Finset.prod_congr rfl fun i _ => hAm i (z i) (mem_Ico.2 (hz' i))]
    refine (mul_le_mul_of_nonneg_left (prod_minus_le (fun i => z i ∈ A i))
      (b.q_nonneg z)).trans (le_of_eq ?_)
    simp only [← Finset.mul_sum]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, b.sum_q_total, swap3,
    Finset.sum_comm (s := P.box)]
  set D : Fin d → ℤ := fun i => (((A i).filter (fun c => (P.w : ℤ) ≤ c)).card : ℤ) with hD
  set H : ℤ := P.M ^ (d - 3) * P.Q * t with hH
  set K : ℤ := 2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ) with hK
  have hH0 : 0 ≤ H := by positivity
  have hD0 : ∀ i, 0 ≤ D i := fun i => by positivity
  have h2 : ∑ i, ((t : ℤ) * B + G * D i) ≤
      ∑ i, ∑ z ∈ P.box, b.q z * (if z i ∈ A i then 1 else 0) :=
    Finset.sum_le_sum fun i _ => by
      have := b.slab_ge i (A i) (hA i); rwa [hAc' i] at this
  have h3 : ∑ i, ∑ j ∈ univ.erase i, ∑ z ∈ P.box, b.q z *
      (if z i ∈ A i ∧ z j ∈ A j then 1 else 0) ≤
      ∑ i, ∑ j ∈ univ.erase i, (K + H * (D i + D j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      b.pair_le (Finset.ne_of_mem_erase hj).symm _ _ (hAc' i).le (hAc' j).le
  have h4 : ∑ i, ∑ j ∈ univ.erase i, (K + H * (D i + D j)) ≤ ∑ i, ∑ j, (K + H * (D i + D j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun j _ _ => by have := hD0 i; have := hD0 j; positivity
  have h5 : ∑ i, ∑ j, (K + H * (D i + D j)) = d * d * K + 2 * d * H * ∑ i, D i := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  have h6 : ∑ i, ((t : ℤ) * B + G * D i) = d * (t * B) + G * ∑ i, D i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
  have h7 : 2 * d * H * ∑ i, D i ≤ G * ∑ i, D i :=
    mul_le_mul_of_nonneg_right (by rw [hH]; exact_mod_cast hG)
      (Finset.sum_nonneg fun i _ => hD0 i)
  linarith

end Base

end DensityShiftD
