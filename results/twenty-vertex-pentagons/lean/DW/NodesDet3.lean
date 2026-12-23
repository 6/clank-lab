import DW.NodesDet2

/-!
# Normalized bases exist: the inductive step
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace DW

section
variable {K : Type} [Field K] {a : ℕ → K} {G : Finset ℕ → Submodule K (ℕ → K × K)}

theorem card_erase2 {T : Finset ℕ} {n : ℕ} (hT : T.card = n + 3) {b b' : ℕ} (hb : b ∈ T)
    (hb' : b' ∈ T) (hbb : b ≠ b') : ((T.erase b).erase b').card = n + 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hbb.symm, hb'⟩),
    Finset.card_erase_of_mem hb, hT]; rfl

/-- The relation between the discrepancies at two omitted nodes. -/
theorem double_del (h : Generic a) (hG : ∀ T, GoodAt a G T)
    (hF1 : ∀ T : Finset ℕ, T.Nonempty → vOn a T ∉ AS G T)
    {n : ℕ} {T : Finset ℕ} (hT : T.card = n + 3) (g0 : Fin (n + 2) → ℕ → K × K)
    {b b' : ℕ} (hb : b ∈ T) (hb' : b' ∈ T) (hbb : b ≠ b')
    {F F' : Fin (n + 2) → ℕ → K × K} (hF : NormN a G (n + 1) (T.erase b) F)
    (hF' : NormN a G (n + 1) (T.erase b') F')
    {M M' : Matrix (Fin (n + 2)) (Fin (n + 2)) K}
    (hM : (fun j => del a b (g0 j)) = lc M F) (hM' : (fun j => del a b' (g0 j)) = lc M' F') :
    M.det * ∏ s ∈ (T.erase b).erase b', dd (a b') (a s) =
      M'.det * ∏ s ∈ (T.erase b).erase b', dd (a b) (a s) := by
  set R := (T.erase b).erase b' with hR
  have hR' : (T.erase b').erase b = R := Finset.erase_right_comm
  have hRc : R.card = n + 1 := card_erase2 hT hb hb' hbb
  have hRne : R.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨f1, hf1N, N1, hN1, hN1d⟩ := hF.2 b' (Finset.mem_erase.2 ⟨hbb.symm, hb'⟩)
  obtain ⟨f2, hf2N, N2, hN2, hN2d⟩ := hF'.2 b (Finset.mem_erase.2 ⟨hbb, hb⟩)
  rw [hR'] at hf2N hN2d
  obtain ⟨P, hP, hPd⟩ := NormN_unique h hG n R f2 f1 hRc hf2N hf1N
  set E1 := extM N1 (Pi.single (Fin.last n) (a b'))
  set E2 := extM N2 (Pi.single (Fin.last n) (a b))
  set E0 := extM P 0
  set F1 := snoc' f1 (vOn a R)
  set F2 := snoc' f2 (vOn a R)
  have hD1 : (fun k => del a b' (F k)) = lc E1 F1 := by
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [hF.fam.2.1, del_oneOn, lc_extM_last, sum_single_smul, hf1N.fam.2.1, add_comm]
    | cast k => rw [hN1, lc_extM_cs]
  have hD2 : (fun k => del a b (F' k)) = lc E2 F2 := by
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [hF'.fam.2.1, del_oneOn, hR', lc_extM_last, sum_single_smul, hf2N.fam.2.1, add_comm]
    | cast k => rw [hN2, lc_extM_cs]
  have hD0 : F1 = lc E0 F2 := by
    funext k
    induction k using Fin.lastCases with
    | last => rw [lc_extM_last]; simp [F1]
    | cast k => rw [lc_extM_cs, ← hP]; simp [F1]
  have hX1 : (fun j => del a b' (del a b (g0 j))) = lc (M * E1 * E0) F2 := by
    funext j
    have := lc_map (delL a b') M F j
    simp only [delL_apply] at this
    rw [show del a b (g0 j) = lc M F j from congrFun hM j, this, hD1, lc_lc, hD0, lc_lc]
  have hX2 : (fun j => del a b' (del a b (g0 j))) = lc (M' * E2) F2 := by
    funext j
    rw [del_comm]
    have := lc_map (delL a b) M' F' j
    simp only [delL_apply] at this
    rw [show del a b' (g0 j) = lc M' F' j from congrFun hM' j, this, hD2, lc_lc]
  have hli : LinearIndependent K F2 := by
    refine snoc'_li hf2N.fam.2.2 fun hv => hF1 R hRne ?_
    rwa [(hf2N.fam.span hRc (hG R)).1] at hv
  have e := congrArg Matrix.det (lc_inj hli (hX1.symm.trans hX2))
  simp only [Matrix.det_mul, E1, E2, E0, det_extM, hN1d, hN2d, hPd, mul_one] at e
  exact e

/-- Normalized bases exist. -/
theorem NormN_exists (h : Generic a) (hG : ∀ T, GoodAt a G T)
    (hF1 : ∀ T : Finset ℕ, T.Nonempty → vOn a T ∉ AS G T) :
    ∀ (n : ℕ) (T : Finset ℕ), T.card = n + 1 → ∃ f, NormN a G n T f
  | 0, T, hT => ⟨_, norm0 (Finset.card_pos.1 (by omega))⟩
  | 1, T, hT => norm_two h hG hT
  | n + 2, T, hT => by
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    haveI : FiniteDimensional K (G T) := Submodule.finiteDimensional_of_le (hG T).supp
    have hfr : Module.finrank K (G T) = n + 2 := by have := (hG T).dim hne; omega
    let B := Module.finBasisOfFinrankEq K (G T) hfr
    let g0 : Fin (n + 2) → ℕ → K × K := fun j => (B j : ℕ → K × K)
    have hli0 : LinearIndependent K g0 :=
      B.linearIndependent.map' (G T).subtype (Submodule.ker_subtype _)
    have hmem0 : ∀ j, g0 j ∈ G T := fun j => (B j).2
    have hfam0 := fam_of_li hli0 hmem0 ((hG T).one hne)
    have hspan0 : Submodule.span K (Set.range g0) = G T := by
      have := (hfam0.span hT (hG T)).2
      simpa using this
    have hex : ∀ b ∈ T, ∃ f' : Fin (n + 2) → ℕ → K × K, NormN a G (n + 1) (T.erase b) f' ∧
        ∃ M : Matrix (Fin (n + 2)) (Fin (n + 2)) K,
          (fun j => del a b (g0 j)) = lc M f' ∧ M.det ≠ 0 := by
      intro b hb
      have hcb : (T.erase b).card = n + 2 := by rw [Finset.card_erase_of_mem hb, hT]; rfl
      obtain ⟨f', hf'⟩ := NormN_exists h hG hF1 (n + 1) (T.erase b) hcb
      have hsp := (hf'.fam.span hcb (hG (T.erase b))).1
      have hdel := (hG T).del (by omega) b hb
      have hsp2 : Submodule.span K (Set.range fun j => del a b (g0 j)) = AS G (T.erase b) := by
        rw [← hdel, ← hspan0, Submodule.map_span, ← Set.range_comp]; rfl
      obtain ⟨M, hM⟩ := exists_lc (γ := f') (x := fun j => del a b (g0 j)) fun j => by
        rw [hsp, ← hsp2]; exact Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨N, hN⟩ := exists_lc (γ := fun j => del a b (g0 j)) (x := f') fun j => by
        rw [hsp2, ← hsp]; exact Submodule.subset_span ⟨j, rfl⟩
      refine ⟨f', hf', M, hM, fun h0 => ?_⟩
      have e : lc (N * M) f' = lc 1 f' := by rw [← lc_lc, ← hM, ← hN, lc_one]
      have e2 := congrArg Matrix.det (lc_inj hf'.fam.2.2 e)
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at e2
      exact zero_ne_one e2
    choose! F hFN M hM hMd using hex
    obtain ⟨b0, hb0⟩ := hne
    obtain ⟨lam, hlamdef⟩ : ∃ l, l = (M b0).det / ∏ s ∈ T.erase b0, dd (a b0) (a s) :=
      ⟨_, rfl⟩
    have hlam : ∀ b ∈ T, (M b).det / ∏ s ∈ T.erase b, dd (a b) (a s) = lam := by
      intro b hb
      by_cases hbb : b = b0
      · subst hbb; exact hlamdef.symm
      have e := double_del h hG hF1 hT g0 hb hb0 hbb (hFN b hb) (hFN b0 hb0) (hM b hb)
        (hM b0 hb0)
      have hb0' : b0 ∈ T.erase b := Finset.mem_erase.2 ⟨Ne.symm hbb, hb0⟩
      have hb' : b ∈ T.erase b0 := Finset.mem_erase.2 ⟨hbb, hb⟩
      rw [hlamdef, ← Finset.mul_prod_erase _ _ hb0', ← Finset.mul_prod_erase _ _ hb',
        Finset.erase_right_comm (s := T) (a := b0) (b := b), dd_comm (a b0) (a b)]
      have hA : ∏ x ∈ (T.erase b).erase b0, dd (a b) (a x) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun s hs =>
          dd_ne' h (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))
      have hB : ∏ x ∈ (T.erase b).erase b0, dd (a b0) (a x) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun s hs => dd_ne' h (Finset.ne_of_mem_erase hs)
      have h3 : dd (a b) (a b0) ≠ 0 := dd_ne' h (Ne.symm hbb)
      rw [div_eq_div_iff (mul_ne_zero h3 hA) (mul_ne_zero h3 hB)]
      linear_combination (dd (a b) (a b0)) * e
    have hlam0 : lam ≠ 0 := hlamdef ▸ div_ne_zero (hMd b0 hb0) (prod_dd_ne h T b0)
    let d : Fin (n + 2) → K := fun j => if j = 0 then lam⁻¹ else 1
    have hd : ∀ j, d j ≠ 0 := by intro j; simp only [d]; split_ifs <;> simp [hlam0]
    let g : Fin (n + 2) → ℕ → K × K := lc (Matrix.diagonal d) g0
    have hg : ∀ j, g j = d j • g0 j := lc_diag d g0
    have hli : LinearIndependent K g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hc' : ∑ i, (c i * d i) • g0 i = 0 := by
        rw [← hc]; simp only [hg, smul_smul]
      have := Fintype.linearIndependent_iff.1 hli0 _ hc' j
      exact (mul_eq_zero.1 this).resolve_right (hd j)
    have hgm : ∀ j, g j ∈ G T := fun j => by rw [hg]; exact Submodule.smul_mem _ _ (hmem0 j)
    have hfam : Fam G (n + 2) T (snoc' g (oneOn T)) := fam_of_li hli hgm ((hG T).one ⟨b0, hb0⟩)
    refine ⟨snoc' g (oneOn T), hfam, fun b hb => ?_⟩
    refine ⟨F b, hFN b hb, Matrix.diagonal d * M b, fun j => ?_, ?_⟩
    · rw [snoc'_cs]
      have := lc_map (delL a b) (Matrix.diagonal d) g0 j
      simp only [delL_apply] at this
      rw [this, show (fun k => del a b (g0 k)) = lc (M b) (F b) from hM b hb, lc_lc]
    · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
      have e := hlam b hb
      simp only [d, Fin.succ_ne_zero, ite_true, ite_false, Finset.prod_const_one, mul_one]
      rw [div_eq_iff (prod_dd_ne h T b)] at e
      rw [e]; field_simp

end

end DW
