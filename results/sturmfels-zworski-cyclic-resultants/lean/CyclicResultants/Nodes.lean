import CyclicResultants.Base
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

noncomputable section

namespace SZ

private theorem nodes_mem_traces {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {x : F} :
    x ∈ traces F n ↔ ∃ z : F, IsPrimitiveRoot z n ∧ z + z⁻¹ = x := by
  classical
  simp only [traces, Finset.mem_image, mem_primitiveRoots hn]

private theorem nodes_eq_or_eq_inv {F : Type} [Field F] {z y : F}
    (hz : z ≠ 0) (hy : y ≠ 0) (h : z + z⁻¹ = y + y⁻¹) :
    z = y ∨ z = y⁻¹ := by
  have hzero : (z - y) * (z - y⁻¹) = 0 := calc
    _ = z * ((z + z⁻¹) - (y + y⁻¹)) + y * y⁻¹ - z * z⁻¹ := by ring
    _ = 0 := by simp [h, mul_inv_cancel₀ hz, mul_inv_cancel₀ hy]
  simpa only [mul_eq_zero, sub_eq_zero] using hzero

private theorem nodes_traces_disjoint {F : Type} [Field F] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    Disjoint (traces F m) (traces F n) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨z, hz, rfl⟩ := (nodes_mem_traces hm).mp hx
  obtain ⟨y, hy, heq⟩ := (nodes_mem_traces hn).mp hy
  have hz0 := (hz.isUnit hm.ne').ne_zero
  have hy0 := (hy.isUnit hn.ne').ne_zero
  rcases nodes_eq_or_eq_inv hz0 hy0 heq.symm with h | h
  · exact hmn (hz.unique (h ▸ hy))
  · exact hmn (hz.unique (h ▸ hy.inv))

private theorem nodes_complex_trace {n : ℕ} (hn : 1 < n) {x : ℂ}
    (hx : x ∈ traces ℂ n) : x.im = 0 ∧ x.re < 2 := by
  obtain ⟨z, hz, rfl⟩ := (nodes_mem_traces (by omega : 0 < n)).mp hx
  have hn0 : n ≠ 0 := by omega
  have hnorm : Complex.normSq z = 1 := by
    apply (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hn0).mp
    rw [← map_pow, hz.pow_eq_one, map_one]
  have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr (hz.ne_one hn))
  rw [Complex.normSq_sub] at hpos
  simp only [hnorm, map_one, mul_one] at hpos
  constructor
  · simp [Complex.add_im, Complex.inv_im, hnorm]
  · simp only [Complex.add_re, Complex.inv_re, hnorm, div_one]
    linarith

private theorem nodes_real_H {g : ℕ} (c : Fin g → ℂ) (hc : ∀ i, (c i).im = 0) :
    H c 2 = Complex.ofRealHom (∏ i, (2 - (c i).re)) := by
  rw [map_prod]
  unfold H
  apply Finset.prod_congr rfl
  intro i _
  change 2 - c i = ((2 - (c i).re : ℝ) : ℂ)
  apply Complex.ext <;> simp [hc i]

private theorem nodes_complex (g : ℕ) :
    ∃ a : Fin g → ℂ, Good (fun i => traces ℂ (i.val + 2)) a := by
  classical
  have hmin (i : Fin g) : ∃ x ∈ traces ℂ (i.val + 2),
      ∀ y ∈ traces ℂ (i.val + 2), x.re ≤ y.re := by
    let : NeZero (i.val + 2) := ⟨by omega⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (i.val + 2)
    exact Finset.exists_min_image _ Complex.re
      ⟨z + z⁻¹, (nodes_mem_traces (by omega)).mpr ⟨z, hz, rfl⟩⟩
  choose a ha hmin using hmin
  refine ⟨a, ⟨ha, ?_, ?_, ?_⟩⟩
  · intro i x hx h
    have hlt := (nodes_complex_trace (by omega) hx).2
    simp [h] at hlt
  · intro i j hij
    refine nodes_traces_disjoint (by omega) (by omega) fun h => hij (Fin.ext ?_)
    omega
  · intro c hc hH
    have ha' (i) := nodes_complex_trace (by omega) (ha i)
    have hc' (i) := nodes_complex_trace (by omega) (hc i)
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ a i := by
      by_contra! he
      exact hne (funext he)
    have hlt : (a i).re < (c i).re := by
      refine lt_of_le_of_ne (hmin i _ (hc i)) fun h => hi ?_
      exact Complex.ext h.symm ((hc' i).1.trans (ha' i).1.symm)
    have hprod : (∏ j, (2 - (c j).re)) < ∏ j, (2 - (a j).re) :=
      Finset.prod_lt_prod₀
        (fun j _ => sub_pos.mpr (hc' j).2)
        (fun j _ => sub_le_sub_left (hmin j _ (hc j)) _)
        ⟨i, Finset.mem_univ _, sub_lt_sub_left hlt _⟩
    rw [nodes_real_H c (fun j => (hc' j).1), nodes_real_H a (fun j => (ha' j).1)] at hH
    exact hprod.ne (Complex.ofRealHom.injective hH)

private theorem nodes_mem_traces_map {F E : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Field E] (j : F →+* E) {n : ℕ} (hn : 0 < n) {x : E} :
    x ∈ traces E n ↔ ∃ y ∈ traces F n, j y = x := by
  rw [nodes_mem_traces hn]
  constructor
  · rintro ⟨z, hz, rfl⟩
    let : NeZero n := ⟨hn.ne'⟩
    obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F n
    obtain ⟨l, _, hl⟩ := (hw.map_of_injective (f := j) j.injective).eq_pow_of_pow_eq_one
      hz.pow_eq_one
    have hmap : j (w ^ l) = z := by simpa only [map_pow] using hl
    have hroot : IsPrimitiveRoot (w ^ l) n :=
      (hmap.symm ▸ hz : IsPrimitiveRoot (j (w ^ l)) n).of_map_of_injective j.injective
    exact ⟨w ^ l + (w ^ l)⁻¹, (nodes_mem_traces hn).mpr ⟨w ^ l, hroot, rfl⟩,
      by rw [map_add, map_inv₀, hmap]⟩
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (nodes_mem_traces hn).mp hy
    exact ⟨j z, hz.map_of_injective j.injective, by rw [map_add, map_inv₀]⟩

private theorem nodes_map_H {F E : Type} [Field F] [Field E] (j : F →+* E)
    {g : ℕ} (a : Fin g → F) : j (H a 2) = H (j ∘ a) 2 := by
  simp [H, map_prod, map_ofNat]

/-- Primitive-root traces admit a choice of nodes with a unique product at 2. -/
theorem nodes : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : ℕ), 0 < g →
    ∃ a : Fin g → K, Good (fun i => traces K (i.val + 2)) a := by
  classical
  intro K _ _ _ g _
  let j : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  let k : AlgebraicClosure ℚ →+* K := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] K).toRingHom
  obtain ⟨b, hb⟩ := nodes_complex g
  have hb' (i : Fin g) := (nodes_mem_traces_map j (by omega)).mp (hb.mem i)
  choose a ha hja using hb'
  have toK (i : Fin g) {x} (hx : x ∈ traces (AlgebraicClosure ℚ) (i.val + 2)) :
      k x ∈ traces K (i.val + 2) :=
    (nodes_mem_traces_map k (by omega)).mpr ⟨x, hx, rfl⟩
  have toComplex (i : Fin g) {x} (hx : x ∈ traces (AlgebraicClosure ℚ) (i.val + 2)) :
      j x ∈ traces ℂ (i.val + 2) :=
    (nodes_mem_traces_map j (by omega)).mpr ⟨x, hx, rfl⟩
  have fromK (i : Fin g) {x} (hx : x ∈ traces K (i.val + 2)) :=
    (nodes_mem_traces_map k (by omega)).mp hx
  refine ⟨k ∘ a, ⟨fun i => toK i (ha i), ?_, ?_, ?_⟩⟩
  · intro i x hx hx2
    obtain ⟨y, hy, rfl⟩ := fromK i hx
    have hy2 : y = 2 := k.injective (by simpa only [map_ofNat] using hx2)
    exact hb.away i _ (toComplex i hy) (by rw [hy2, map_ofNat])
  · intro i l hil
    exact nodes_traces_disjoint (by omega) (by omega) fun h => hil (Fin.ext (by omega))
  · intro c hc hH
    choose d hd hkd using fun i => fromK i (hc i)
    have h : H d 2 = H a 2 := k.injective (by
      simpa only [nodes_map_H, show k ∘ d = c from funext hkd] using hH)
    have hd_eq : j ∘ d = b := hb.extreme _ (fun i => toComplex i (hd i)) (by
      simpa only [nodes_map_H, show j ∘ a = b from funext hja] using congrArg j h)
    funext i
    calc
      c i = k (d i) := (hkd i).symm
      _ = k (a i) := congrArg k (j.injective ((congrFun hd_eq i).trans (hja i).symm))

end SZ
