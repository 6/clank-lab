import Challenge
import GreedyRanks

namespace GreedyRanks
open Matrix Width

variable {n : ℕ}

private lemma conj_prod (U V L : Matrix (Fin n) (Fin n) ℂ) (hUV : U * V = 1)
    (hVU : V * U = 1) (l : List ℂ) :
    (l.map fun z => U * L * V - z • (1 : Matrix (Fin n) (Fin n) ℂ)).prod =
      U * (l.map fun z => L - z • (1 : Matrix (Fin n) (Fin n) ℂ)).prod * V := by
  induction l with
  | nil => simp [hUV]
  | cons z l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have e : U * L * V - z • (1 : Matrix (Fin n) (Fin n) ℂ) =
        U * (L - z • (1 : Matrix (Fin n) (Fin n) ℂ)) * V := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUV]
    rw [e]
    calc U * (L - z • 1) * V * (U * (l.map fun z => L - z • 1).prod * V)
        = U * (L - z • 1) * (V * U) * (l.map fun z => L - z • 1).prod * V := by
          simp only [mul_assoc]
      _ = _ := by rw [hVU, mul_one]; simp only [mul_assoc]

private lemma diag_prod (w : Fin n → ℂ) (l : List ℂ) :
    (l.map fun z => diagonal w - z • (1 : Matrix (Fin n) (Fin n) ℂ)).prod =
      diagonal (fun x => (l.map fun z => w x - z).prod) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have e : diagonal w - z • (1 : Matrix (Fin n) (Fin n) ℂ) =
        diagonal (fun x => w x - z) := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [e, diagonal_mul_diagonal]

private lemma count_eq {k d : ℕ} (b : Fin n → Fin k)
    (cnt : ∀ i, ((List.finRange n).filter (fun j => b j == i)).length = d) (i : Fin k) :
    (Finset.univ.filter fun x => b x = i).card = d := by
  rw [← cnt i, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter]
  simp [List.toFinset_finRange]

theorem block_ranks {k : ℕ} (D : Width.Mat ℂ n) (hD : Width.Blocks D k) (c : ℂ)
    (hc : c ≠ 0) :
    ∃ (d : ℕ) (ξ : List ℂ), 0 < d ∧ n = k * d ∧ ξ.length = k ∧
      (∀ j ≤ k, r (c • Matrix.of D) ξ j = (k - j) * d) ∧
      (c • Matrix.of D).trace = ∑ j ∈ Finset.range ξ.length,
        ξ.getD j 0 * ((r (c • Matrix.of D) ξ j - r (c • Matrix.of D) ξ (j + 1) : ℕ) : ℂ) := by
  obtain ⟨d, v, b, hd, hn, inj, cnt, P, Q, pq, qp, hsim⟩ := hD
  set U := Matrix.of P
  set V := Matrix.of Q
  have one_eq : Matrix.of (Width.scalar (n := n) (1 : ℂ)) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Width.scalar, Width.diag, one_apply, h]
  have hUV : U * V = 1 := by
    have := congrArg Matrix.of pq
    rw [prod_eq_mul, one_eq] at this
    simpa using this
  have hVU : V * U = 1 := by
    have := congrArg Matrix.of qp
    rw [prod_eq_mul, one_eq] at this
    simpa using this
  set w : Fin n → ℂ := fun x => c * v (b x)
  have hA : c • Matrix.of D = U * diagonal w * V := by
    have h1 := congrArg Matrix.of hsim
    rw [prod_eq_mul, prod_eq_mul] at h1
    simp only [Equiv.apply_symm_apply] at h1
    have h2 : Matrix.of (Width.diag fun j => v (b j)) = diagonal fun x => v (b x) := by
      ext i j
      by_cases h : i = j <;> simp [Width.diag, h]
    rw [h2] at h1
    rw [← h1]
    have h3 : diagonal w = c • diagonal fun x => v (b x) := by
      ext i j
      by_cases h : i = j <;> simp [w, h]
    rw [h3, Matrix.mul_smul, Matrix.smul_mul]
  let g : ℕ → ℂ := fun i => if h : i < k then c * v ⟨i, h⟩ else 0
  let ξ : List ℂ := (List.range k).map g
  have hlen : ξ.length = k := by simp [ξ]
  have hU : IsUnit U.det := isUnit_det_of_left_inverse hVU
  have hV : IsUnit V.det := isUnit_det_of_left_inverse hUV
  have hr : ∀ j ≤ k, r (c • Matrix.of D) ξ j = (k - j) * d := by
    intro j hj
    have hpre : pre (c • Matrix.of D) ξ j =
        U * diagonal (fun x => ((List.range j).map fun i => w x - g i).prod) * V := by
      unfold pre
      rw [hA, conj_prod U V _ hUV hVU, diag_prod]
      congr 3
      ext x
      simp only [ξ, ← List.map_take, List.take_range, Nat.min_eq_left hj, List.map_map,
        Function.comp_def]
    unfold r
    rw [hpre, rank_mul_eq_left_of_isUnit_det _ _ hV,
      rank_mul_eq_right_of_isUnit_det _ _ hU, rank_diagonal]
    have hne : ∀ x, ((List.range j).map fun i => w x - g i).prod ≠ 0 ↔ j ≤ (b x).val := by
      intro x
      rw [Ne, List.prod_eq_zero_iff]
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        apply h (b x).val hlt
        simp [w, g, (b x).isLt]
      · intro h i hi e
        have hik : i < k := lt_of_lt_of_le hi hj
        have e' : c * v (b x) = c * v ⟨i, hik⟩ := by
          have := sub_eq_zero.mp e
          simpa [w, g, hik] using this
        have := inj _ _ (mul_left_cancel₀ hc e')
        rw [this] at h
        simp at h
        omega
    rw [Fintype.card_subtype]
    simp_rw [hne]
    rw [Finset.card_eq_sum_card_fiberwise (f := b) (t := Finset.univ.filter fun i : Fin k => j ≤ i.val)
      (by intro x hx; simpa using (Finset.mem_filter.mp hx).2)]
    have hfib : ∀ i ∈ Finset.univ.filter (fun i : Fin k => j ≤ i.val),
        (Finset.univ.filter (fun x => j ≤ (b x).val) |>.filter fun x => b x = i).card = d := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [← count_eq b cnt i]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hi', h⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    congr 1
    have : (Finset.univ.filter fun i : Fin k => j ≤ i.val) =
        (Finset.Ico j k).attachFin (fun m hm => (Finset.mem_Ico.mp hm).2) := by
      ext i
      simp
    rw [this, Finset.card_attachFin, Nat.card_Ico]
  refine ⟨d, ξ, hd, hn, hlen, hr, ?_⟩
  have htr : (c • Matrix.of D).trace = ∑ i : Fin k, (d : ℂ) * (c * v i) := by
    rw [hA, mul_assoc, trace_mul_comm, mul_assoc, hVU, mul_one, trace_diagonal]
    rw [← Finset.sum_fiberwise Finset.univ b w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => c * v i), Finset.sum_const, count_eq b cnt i,
      nsmul_eq_mul]
    intro x hx
    simp [w, (Finset.mem_filter.mp hx).2]
  rw [htr, hlen, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr i.val i.isLt.le, hr (i.val + 1) i.isLt]
  have hsub : (k - i.val) * d - (k - (i.val + 1)) * d = d := by
    have : k - i.val = (k - (i.val + 1)) + 1 := by omega
    rw [this, Nat.succ_mul, Nat.add_sub_cancel_left]
  rw [hsub, mul_comm]
  simp [ξ, g, i.isLt]

/-- info: 'GreedyRanks.block_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block_ranks

end GreedyRanks
