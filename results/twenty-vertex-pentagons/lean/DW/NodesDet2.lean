import DW.NodesDet1

/-!
# Normalized bases exist
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace DW

section
variable {K : Type} [Field K] {a : ℕ → K} {G : Finset ℕ → Submodule K (ℕ → K × K)}

theorem oneOn_ne_zero' {U : Finset ℕ} (hU : U.Nonempty) : oneOn (K := K) U ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := hU
  have := congrFun h0 i
  simp [oneOn, hi] at this

theorem fam_of_li {n : ℕ} {U : Finset ℕ} {g0 : Fin n → ℕ → K × K}
    (hli : LinearIndependent K g0) (hmem : ∀ j, g0 j ∈ G U) (hone : oneOn U ∉ G U) :
    Fam G n U (snoc' g0 (oneOn U)) := by
  refine ⟨fun j => by simpa using hmem j, by simp, snoc'_li hli fun hv => hone ?_⟩
  exact (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hmem j)) hv

theorem li_one {v : Fin 1 → ℕ → K × K} (hv : v 0 ≠ 0) : LinearIndependent K v :=
  linearIndependent_unique_iff.2 hv

theorem norm0 {U : Finset ℕ} (hU : U.Nonempty) :
    NormN a G 0 U (fun _ => oneOn U) := by
  exact ⟨fun j => j.elim0, rfl, li_one (oneOn_ne_zero' hU)⟩

theorem sum_single_smul {m : ℕ} (i : Fin m) (c : K) (f : Fin m → ℕ → K × K) :
    ∑ l, (Pi.single i c : Fin m → K) l • f l = c • f i := by
  simp [Pi.single_apply, ite_smul]

theorem lc_diag {m : ℕ} (d : Fin m → K) (g : Fin m → ℕ → K × K) (j : Fin m) :
    lc (Matrix.diagonal d) g j = d j • g j := by
  simp [lc, Matrix.diagonal_apply, ite_smul]

/-- Two nodes. -/
theorem norm_two (h : Generic a) (hG : ∀ T, GoodAt a G T) {U : Finset ℕ} (hU : U.card = 2) :
    ∃ f, NormN a G 1 U f := by
  have hne : U.Nonempty := Finset.card_pos.1 (by omega)
  haveI : FiniteDimensional K (G U) := Submodule.finiteDimensional_of_le (hG U).supp
  have hfr : Module.finrank K (G U) = 1 := by have := (hG U).dim hne; omega
  have hbot : G U ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hfr; exact zero_ne_one hfr
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨p, q, hp, hq, hval, hq0⟩ := (hG U).deg (by omega) g hg
  rw [hU] at hp hq hq0
  have hp' := Polynomial.eq_C_of_natDegree_le_zero hp
  have hq' := Polynomial.eq_C_of_natDegree_le_zero hq
  set p0 := p.coeff 0
  set q0 := q.coeff 0
  have hval' : ∀ i ∈ U, g i = (p0, q0) := by
    intro i hi; rw [hval i hi, hp', hq']; simp
  have hp0 : p0 ≠ 0 := by
    intro h0
    apply hg0; funext i
    by_cases hi : i ∈ U
    · rw [hval' i hi, hq0, h0]; simp
    · exact (hG U).supp hg i hi
  set ω := p0⁻¹ • g
  have hω : ω ∈ G U := Submodule.smul_mem _ _ hg
  have hωne : ω ≠ 0 := by
    intro h0; apply hg0
    have := congrArg (fun x => p0 • x) h0
    simpa [ω, smul_smul, mul_inv_cancel₀ hp0] using this
  refine ⟨snoc' (fun _ => ω) (oneOn U), fam_of_li ?_ (fun _ => hω) ((hG U).one hne), ?_⟩
  · exact li_one hωne
  intro b hb
  have hc1 : (U.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb, hU]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hc1
  have hcU : c ∈ U.erase b := by rw [hc]; exact Finset.mem_singleton_self c
  have hcb : c ≠ b := Finset.ne_of_mem_erase hcU
  have hcU' : c ∈ U := Finset.mem_of_mem_erase hcU
  have hUbc : U = insert b {c} := by rw [← hc, Finset.insert_erase hb]
  have hprod : ∏ i ∈ U, -a i = a b * a c := by
    rw [hUbc, Finset.prod_insert (by simpa using hcb.symm), Finset.prod_singleton]; ring
  refine ⟨fun _ => oneOn (U.erase b), norm0 ⟨c, hcU⟩,
    Matrix.of fun _ _ => dd (a b) (a c), ?_, ?_⟩
  · intro j
    simp only [snoc'_cs, lc, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, zero_add, one_smul]
    funext i
    simp only [del, Pi.smul_apply]
    by_cases hib : i = b
    · subst hib; simp [oneOn, hc, hcb.symm]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hib)]
      by_cases hic : i = c
      · subst hic
        have : ω i = (1, a b * a i) := by
          simp only [ω, Pi.smul_apply, hval' i hcU', hq0, hprod, Prod.smul_mk, smul_eq_mul]
          ext <;> field_simp
        rw [this]
        simp only [oneOn, hc, Finset.mem_singleton, ite_true, act, dd, Prod.smul_mk,
          smul_eq_mul, Prod.mk.injEq]
        have := h.ne_zero i
        constructor <;> field_simp <;> ring
      · have hiU : i ∉ U := by
          intro hiU
          have : i ∈ U.erase b := Finset.mem_erase.2 ⟨hib, hiU⟩
          rw [hc, Finset.mem_singleton] at this; exact hic this
        have : ω i = 0 := by simp [ω, (hG U).supp hg i hiU]
        rw [this, act_zero]
        simp [oneOn, hc, hic]
  · rw [Matrix.det_fin_one, hc, Finset.prod_singleton]; rfl

end

end DW
