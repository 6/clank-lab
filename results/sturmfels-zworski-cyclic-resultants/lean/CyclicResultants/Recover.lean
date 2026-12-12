import CyclicResultants.Base
import Mathlib.Tactic.Ring

noncomputable section

open Polynomial

namespace SZ

variable {K : Type} [Field K] {g : ℕ}

private def recoverStage (a w : Fin g → K) (n : ℕ) : K :=
  ∏ z ∈ primitiveRoots n K, V a w (z + z⁻¹)

private theorem recover_resultant [CharZero K] [IsAlgClosed K]
    {f : K[X]} (hf : Pal g f) {n : ℕ} (hn : 0 < n) :
    f.resultant (X ^ n - 1) = ∏ z ∈ nthRootsFinset n (1 : K), f.eval z := by
  classical
  let p : K[X] := X ^ n - 1
  have hp : p.Monic := monic_X_pow_sub_one hn.ne'
  have hnd : (nthRoots n (1 : K)).Nodup :=
    Polynomial.nodup_roots
      (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0) one_ne_zero)
  calc
    f.resultant p = p.resultant f := by
      rw [Polynomial.resultant_comm f p, hf.2.1, mul_assoc, pow_mul]
      simp [pow_two]
    _ = (p.roots.map f.eval).prod := by
      rw [Polynomial.resultant_eq_prod_eval p f _ le_rfl (IsAlgClosed.splits p),
        hp.leadingCoeff, one_pow, one_mul]
    _ = _ := by
      rw [nthRootsFinset_def, ← Multiset.toFinset_eq hnd, Finset.prod_mk]
      simp only [nthRoots, map_one, p]

private theorem recover_products_eq [CharZero K] [IsAlgClosed K]
    {a w v : Fin g → K} {f q : K[X]} (hf : Pal g f) (hq : Pal g q)
    (hw : Represents a w f) (hv : Represents a v q) {n : ℕ}
    (heq : f.resultant (X ^ n - 1) = q.resultant (X ^ n - 1)) (hn : 0 < n) :
    (∏ d ∈ n.divisors, recoverStage a w d) = ∏ d ∈ n.divisors, recoverStage a v d := by
  classical
  let s := nthRootsFinset n (1 : K)
  have hz (z : K) (h : z ∈ s) : z ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero h
  have hscalar : (∏ z ∈ s, z ^ g) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z h => pow_ne_zero _ (hz z h)
  have hfactor (b : Fin g → K) (r : K[X]) (hr : Represents a b r) :
      (∏ z ∈ s, r.eval z) = (∏ z ∈ s, z ^ g) * ∏ z ∈ s, V a b (z + z⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z h => hr z (hz z h)
  have hpartition (b : Fin g → K) :
      (∏ z ∈ s, V a b (z + z⁻¹)) = ∏ d ∈ n.divisors, recoverStage a b d := by
    unfold s recoverStage
    rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, Finset.prod_biUnion]
    intro d _ e _ hne
    exact IsPrimitiveRoot.disjoint hne
  rw [recover_resultant hf hn, recover_resultant hq hn] at heq
  change (∏ z ∈ s, f.eval z) = ∏ z ∈ s, q.eval z at heq
  rw [hfactor w f hw, hfactor v q hv, hpartition w, hpartition v] at heq
  exact mul_left_cancel₀ hscalar heq

private theorem recover_stage_one (a w : Fin g → K) : recoverStage a w 1 = V a w 2 := by
  simp [recoverStage, one_add_one_eq_two]

private theorem recover_primitive_two [CharZero K] :
    primitiveRoots 2 K = {(-1 : K)} := by
  classical
  ext z
  rw [mem_primitiveRoots (by decide), Finset.mem_singleton]
  exact ⟨IsPrimitiveRoot.eq_neg_one_of_two_right, fun h => h.symm ▸
    IsPrimitiveRoot.neg_one 0 (by decide)⟩

private theorem recover_stage_two [CharZero K] (a w : Fin g → K) :
    recoverStage a w 2 = V a w ((-1 : K) + (-1)⁻¹) := by
  simp only [recoverStage, recover_primitive_two, Finset.prod_singleton]

private theorem recover_traces_two [CharZero K] :
    traces K 2 = {(-1 : K) + (-1)⁻¹} := by
  classical
  simp only [traces, recover_primitive_two, Finset.image_singleton]

private theorem recover_stage_ne {a w : Fin g → K}
    (hs : Safe (fun i : Fin g => traces K (i.val + 2)) a w)
    {n : ℕ} (hn : 0 < n) (hng : n ≤ g + 1) : recoverStage a w n ≠ 0 := by
  classical
  by_cases hn1 : n = 1
  · simpa only [hn1, recover_stage_one] using hs.1
  · let i : Fin g := ⟨n - 2, by omega⟩
    have hi : i.val + 2 = n := by dsimp [i]; omega
    have hs' := hs.2 i
    change (∏ x ∈ traces K (i.val + 2), V a w x) ≠ 0 at hs'
    rw [hi] at hs'
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    apply Finset.prod_ne_zero_iff.mp hs' (z + z⁻¹)
    exact Finset.mem_image_of_mem _ hz
private theorem recover_trace_eq (z y : K) (hz : z ≠ 0) (hy : y ≠ 0)
    (h : y + y⁻¹ = z + z⁻¹) : y = z ∨ y = z⁻¹ := by
  have hp : (y - z) * (y - z⁻¹) = 0 := by
    calc
      (y - z) * (y - z⁻¹) = y * y - y * (z + z⁻¹) + z * z⁻¹ := by ring
      _ = 0 := by rw [← h, mul_add, mul_inv_cancel₀ hz, mul_inv_cancel₀ hy]; ring
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem recover_stage_pair {n : ℕ} (hn : 3 ≤ n) (a w : Fin g → K) :
    recoverStage a w n = (∏ x ∈ traces K n, V a w x) ^ 2 := by
  classical
  let t : K → K := fun z => z + z⁻¹
  change (∏ z ∈ primitiveRoots n K, V a w (t z)) =
    (∏ x ∈ traces K n, V a w x) ^ 2
  have hmem (z : K) (hz : z ∈ primitiveRoots n K) : t z ∈ traces K n :=
    Finset.mem_image_of_mem t hz
  rw [← Finset.prod_fiberwise_of_maps_to' hmem, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  have hzprim := isPrimitiveRoot_of_mem_primitiveRoots hz
  have hn0 : n ≠ 0 := by omega
  have hz0 := hzprim.ne_zero hn0
  have hzinv : z⁻¹ ∈ primitiveRoots n K := (mem_primitiveRoots (by omega)).mpr hzprim.inv
  have htrace : t (z⁻¹) = t z := by simp [t, add_comm]
  have hne : z ≠ z⁻¹ := by
    intro h
    apply hzprim.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by omega)
    calc
      z ^ 2 = z * z⁻¹ := by rw [pow_two, ← h]
      _ = 1 := mul_inv_cancel₀ hz0
  have hfiber : (primitiveRoots n K).filter (fun y => t y = t z) = {z, z⁻¹} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, h⟩
      exact recover_trace_eq z y hz0 ((isPrimitiveRoot_of_mem_primitiveRoots hy).ne_zero hn0) h
    · rintro (rfl | rfl)
      · exact ⟨hz, rfl⟩
      · exact ⟨hzinv, htrace⟩
  rw [hfiber, Finset.prod_insert (by simpa using hne), Finset.prod_singleton, pow_two]

private theorem recover_stage_eq [CharZero K] [IsAlgClosed K]
    {a w v : Fin g → K} {f q : K[X]} (hf : Pal g f) (hq : Pal g q)
    (hw : Represents a w f) (hv : Represents a v q)
    (hs : Safe (fun i : Fin g => traces K (i.val + 2)) a w)
    (hc : Counts g f q) :
    ∀ n, 1 ≤ n → n ≤ g + 1 → recoverStage a w n = recoverStage a v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hng
    have hn0 : n ≠ 0 := by omega
    have hnmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
    have hprod := recover_products_eq hf hq hw hv (hc n hn hng) hn
    have hearly : (∏ d ∈ n.divisors.erase n, recoverStage a w d) =
        ∏ d ∈ n.divisors.erase n, recoverStage a v d := by
      apply Finset.prod_congr rfl
      intro d hd
      obtain ⟨hne, hdiv⟩ := Finset.mem_erase.mp hd
      have hle := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hdiv)
      have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdiv) hn
      exact ih d (by omega) hd0 (hle.trans hng)
    have hnearly : (∏ d ∈ n.divisors.erase n, recoverStage a w d) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro d hd
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      exact recover_stage_ne hs (Nat.pos_of_dvd_of_pos hdiv hn)
        ((Nat.le_of_dvd hn hdiv).trans hng)
    rw [← Finset.prod_erase_mul _ _ hnmem, ← Finset.prod_erase_mul _ _ hnmem,
      ← hearly] at hprod
    exact mul_left_cancel₀ hnearly hprod

theorem recover : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : ℕ),
    0 < g → ∀ (S : Fin g → Finset K) (a w v : Fin g → K),
    S = (fun i => traces K (i.val + 2)) → Good S a →
    ∀ f q : K[X], Pal g f → Pal g q → Represents a w f → Represents a v q →
      Safe S a w → Counts g f q → Same S a w v := by
  classical
  intro K _ _ _ g hg S a w v hS ha f q hf hq hw hv hs hc
  subst S
  have hstage := recover_stage_eq hf hq hw hv hs hc
  constructor
  · have heq := hstage 1 (by omega) (by omega)
    rw [recover_stage_one, recover_stage_one] at heq
    have hL (i : Fin g) : L a i 2 = 1 := by
      unfold L
      apply Finset.prod_eq_one
      intro j _
      exact div_self (sub_ne_zero.mpr (ha.away j _ (ha.mem j)).symm)
    simpa only [V, hL, mul_one, add_right_inj] using heq
  · intro i
    have hi : i.val + 2 ≤ g + 1 := by omega
    have heq := hstage (i.val + 2) (by omega) hi
    by_cases hn : i.val + 2 = 2
    · have heq' : recoverStage a w 2 = recoverStage a v 2 := by simpa only [hn] using heq
      rw [recover_stage_two, recover_stage_two] at heq'
      simpa only [P, hn, recover_traces_two, Finset.prod_singleton] using
        congrArg (fun x : K => x ^ 2) heq'
    · simpa only [P, recover_stage_pair (by omega : 3 ≤ i.val + 2)] using heq

end SZ
