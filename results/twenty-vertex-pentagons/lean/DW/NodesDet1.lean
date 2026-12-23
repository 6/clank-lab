import DW.NodesL

/-!
# Normalized bases: matrix bookkeeping and uniqueness
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace DW

section
variable {K : Type} [Field K]

/-- Linear combinations by the rows of a matrix. -/
def lc {m l : ℕ} (M : Matrix (Fin m) (Fin l) K) (β : Fin l → ℕ → K × K) : Fin m → ℕ → K × K :=
  fun j => ∑ k, M j k • β k

theorem lc_map {m l : ℕ} (L : (ℕ → K × K) →ₗ[K] (ℕ → K × K)) (M : Matrix (Fin m) (Fin l) K)
    (β : Fin l → ℕ → K × K) (j : Fin m) : L (lc M β j) = lc M (fun k => L (β k)) j := by
  simp [lc, map_sum, map_smul]

theorem lc_lc {m l p : ℕ} (M : Matrix (Fin m) (Fin l) K) (N : Matrix (Fin l) (Fin p) K)
    (γ : Fin p → ℕ → K × K) : lc M (lc N γ) = lc (M * N) γ := by
  funext j
  simp only [lc, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem lc_one {l : ℕ} (γ : Fin l → ℕ → K × K) : lc (1 : Matrix (Fin l) (Fin l) K) γ = γ := by
  funext j; simp [lc, Matrix.one_apply, ite_smul]

theorem coeff_unique {l : ℕ} {γ : Fin l → ℕ → K × K} (hγ : LinearIndependent K γ)
    {c c' : Fin l → K} (h : ∑ k, c k • γ k = ∑ k, c' k • γ k) : c = c' := by
  funext k
  have h2 : ∑ i, (c i - c' i) • γ i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hγ _ h2 k)

theorem lc_inj {m l : ℕ} {γ : Fin l → ℕ → K × K} (hγ : LinearIndependent K γ)
    {M M' : Matrix (Fin m) (Fin l) K} (h : lc M γ = lc M' γ) : M = M' := by
  ext j k
  exact congrFun (coeff_unique hγ (congrFun h j)) k

theorem exists_lc {m l : ℕ} {γ : Fin l → ℕ → K × K} {x : Fin m → ℕ → K × K}
    (h : ∀ j, x j ∈ Submodule.span K (Set.range γ)) :
    ∃ M : Matrix (Fin m) (Fin l) K, x = lc M γ := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (h j)
  exact ⟨Matrix.of c, funext fun j => (hc j).symm⟩

/-- `Fin.snoc` for families of vectors. -/
def snoc' {m : ℕ} (f : Fin m → ℕ → K × K) (v : ℕ → K × K) : Fin (m + 1) → ℕ → K × K :=
  Fin.snoc f v

@[simp] theorem snoc'_cs {m : ℕ} (f : Fin m → ℕ → K × K) (v : ℕ → K × K) (i : Fin m) :
    snoc' f v i.castSucc = f i := by simp [snoc']

@[simp] theorem snoc'_last {m : ℕ} (f : Fin m → ℕ → K × K) (v : ℕ → K × K) :
    snoc' f v (Fin.last m) = v := by simp [snoc']

theorem snoc'_li {m : ℕ} {f : Fin m → ℕ → K × K} {v : ℕ → K × K} (hf : LinearIndependent K f)
    (hv : v ∉ Submodule.span K (Set.range f)) : LinearIndependent K (snoc' f v) :=
  linearIndependent_finSnoc.2 ⟨hf, hv⟩

/-- A block matrix with an extra last row `r, 1` and last column `0, 1`. -/
def extM {m : ℕ} (N : Matrix (Fin m) (Fin m) K) (r : Fin m → K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 r j)
    (fun i' => Fin.lastCases 0 (fun j' => N i' j') j) i

theorem det_last_col {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (h : ∀ i : Fin m, P i.castSucc (Fin.last m) = 0) :
    P.det = P (Fin.last m) (Fin.last m) * (P.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column P (Fin.last m), Fin.sum_univ_castSucc]
  simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last,
    Fin.val_last]
  rw [← two_mul, pow_mul]; simp

theorem det_extM {m : ℕ} (N : Matrix (Fin m) (Fin m) K) (r : Fin m → K) :
    (extM N r).det = N.det := by
  rw [det_last_col]
  · simp only [extM, Matrix.of_apply, Fin.lastCases_last, one_mul]
    congr 1
    ext i j; simp
  · intro i; simp [extM]

theorem lc_extM_cs {m : ℕ} (N : Matrix (Fin m) (Fin m) K) (r : Fin m → K)
    (f : Fin m → ℕ → K × K) (v : ℕ → K × K) (i : Fin m) :
    lc (extM N r) (snoc' f v) i.castSucc = lc N f i := by
  simp [lc, extM, Fin.sum_univ_castSucc]

theorem lc_extM_last {m : ℕ} (N : Matrix (Fin m) (Fin m) K) (r : Fin m → K)
    (f : Fin m → ℕ → K × K) (v : ℕ → K × K) :
    lc (extM N r) (snoc' f v) (Fin.last m) = (∑ l, r l • f l) + v := by
  simp [lc, extM, Fin.sum_univ_castSucc]

variable (a : ℕ → K) (G : Finset ℕ → Submodule K (ℕ → K × K))

/-- A basis of `G U` followed by the constant. -/
def Fam (n : ℕ) (U : Finset ℕ) (f : Fin (n + 1) → ℕ → K × K) : Prop :=
  (∀ j : Fin n, f j.castSucc ∈ G U) ∧ f (Fin.last n) = oneOn U ∧ LinearIndependent K f

/-- Normalized bases. -/
def NormN : (n : ℕ) → Finset ℕ → (Fin (n + 1) → ℕ → K × K) → Prop
  | 0, U, f => Fam G 0 U f
  | n + 1, U, f => Fam G (n + 1) U f ∧ ∀ b ∈ U, ∃ f' : Fin (n + 1) → ℕ → K × K,
      NormN n (U.erase b) f' ∧ ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
        (∀ j : Fin (n + 1), del a b (f j.castSucc) = lc M f' j) ∧
        M.det = ∏ s ∈ U.erase b, dd (a b) (a s)

variable {a G}

theorem NormN.fam {n : ℕ} {U : Finset ℕ} {f : Fin (n + 1) → ℕ → K × K}
    (h : NormN a G n U f) : Fam G n U f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Fam.span {n : ℕ} {U : Finset ℕ} {f : Fin (n + 1) → ℕ → K × K} (hf : Fam G n U f)
    (hU : U.card = n + 1) (hG : GoodAt a G U) :
    Submodule.span K (Set.range f) = AS G U ∧
      Submodule.span K (Set.range (fun j : Fin n => f j.castSucc)) = G U := by
  have hne : U.Nonempty := Finset.card_pos.1 (by omega)
  have hli : LinearIndependent K (fun j : Fin n => f j.castSucc) :=
    hf.2.2.comp _ (Fin.castSucc_injective n)
  haveI : FiniteDimensional K (G U) := Submodule.finiteDimensional_of_le hG.supp
  have h1 : Submodule.span K (Set.range (fun j : Fin n => f j.castSucc)) = G U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hf.1 j
    · rw [finrank_span_eq_card hli]; have := hG.dim hne; simp; omega
  have hr : Set.range f = Set.range (fun j : Fin n => f j.castSucc) ∪ {oneOn U} := by
    ext x; constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => right; exact hf.2.1
      | cast j => left; exact ⟨j, rfl⟩
    · rintro (⟨j, rfl⟩ | h)
      · exact ⟨_, rfl⟩
      · rw [Set.mem_singleton_iff] at h; exact ⟨Fin.last n, hf.2.1.trans h.symm⟩
  refine ⟨?_, h1⟩
  rw [hr, Submodule.span_union, h1]; rfl

theorem dd_ne' {a : ℕ → K} (h : Generic a) {b s : ℕ} (hs : s ≠ b) : dd (a b) (a s) ≠ 0 :=
  h.d_ne s b hs

theorem prod_dd_ne {a : ℕ → K} (h : Generic a) (U : Finset ℕ) (b : ℕ) :
    ∏ s ∈ U.erase b, dd (a b) (a s) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun s hs => dd_ne' h (Finset.ne_of_mem_erase hs)

theorem mem_AS_of_fam {n : ℕ} {U : Finset ℕ} {g : Fin (n + 1) → ℕ → K × K} (hg : Fam G n U g)
    (j : Fin (n + 1)) : g j ∈ AS G U := by
  induction j using Fin.lastCases with
  | last => rw [hg.2.1]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  | cast j => exact Submodule.mem_sup_left (hg.1 j)

/-- Normalized bases agree up to a change of determinant one. -/
theorem NormN_unique (h : Generic a) (hG : ∀ T, GoodAt a G T) :
    ∀ (n : ℕ) (U : Finset ℕ) (f g : Fin (n + 1) → ℕ → K × K), U.card = n + 1 →
      NormN a G n U f → NormN a G n U g →
      ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) K, g = lc P f ∧ P.det = 1
  | 0, U, f, g, _, hf, hg => by
    refine ⟨1, ?_, Matrix.det_one⟩
    rw [lc_one]
    funext j
    have hj : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp)
    rw [hj, hf.2.1, hg.2.1]
  | n + 1, U, f, g, hU, hf, hg => by
    obtain ⟨hfF, hfN⟩ := hf
    obtain ⟨hgF, hgN⟩ := hg
    have hspan := (hfF.span hU (hG U)).1
    obtain ⟨P, hP⟩ := exists_lc (γ := f) (x := g) fun j => by
      rw [hspan]; exact mem_AS_of_fam hgF j
    have hne : U.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨b, hb⟩ := hne
    -- the last column of `P`
    have hexp : ∀ j : Fin (n + 2), g j = (∑ k : Fin (n + 1), P j k.castSucc • f k.castSucc) +
        P j (Fin.last _) • oneOn U := by
      intro j
      rw [hP]; simp only [lc]; rw [Fin.sum_univ_castSucc, hfF.2.1]
    have hcol : ∀ i : Fin (n + 1), P i.castSucc (Fin.last _) = 0 := by
      intro i
      by_contra hc
      apply (hG U).one ⟨b, hb⟩
      have h1 := hexp i.castSucc
      have h2 : P i.castSucc (Fin.last _) • oneOn U =
          g i.castSucc - ∑ k : Fin (n + 1), P i.castSucc k.castSucc • f k.castSucc := by
        rw [h1]; abel
      have h3 : P i.castSucc (Fin.last _) • oneOn U ∈ G U := by
        rw [h2]
        refine Submodule.sub_mem _ (hgF.1 i) (Submodule.sum_mem _ fun k _ => ?_)
        exact Submodule.smul_mem _ _ (hfF.1 k)
      have := Submodule.smul_mem _ (P i.castSucc (Fin.last _))⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have hll : P (Fin.last _) (Fin.last _) = 1 := by
      have e : ∑ k, P (Fin.last _) k • f k =
          ∑ k, (if k = Fin.last (n + 1) then (1 : K) else 0) • f k := by
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hfF.2.1, ← hgF.2.1, hP]; rfl
      have := congrFun (coeff_unique hfF.2.2 e) (Fin.last _)
      simpa using this
    have hdet : P.det = (P.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [det_last_col P hcol, hll, one_mul]
    obtain ⟨f', hf'N, M, hM, hMdet⟩ := hfN b hb
    obtain ⟨g', hg'N, M', hM', hM'det⟩ := hgN b hb
    have hcard : (U.erase b).card = n + 1 := by rw [Finset.card_erase_of_mem hb, hU]; rfl
    obtain ⟨P', hP', hP'det⟩ := NormN_unique h hG n (U.erase b) f' g' hcard hf'N hg'N
    set P0 := P.submatrix Fin.castSucc Fin.castSucc
    have hgcs : (fun j : Fin (n + 1) => g j.castSucc) = lc P0 (fun k => f k.castSucc) := by
      funext j; rw [hexp, hcol, zero_smul, add_zero]; rfl
    have e1 : (fun j : Fin (n + 1) => del a b (g j.castSucc)) = lc (P0 * M) f' := by
      funext j
      have := lc_map (delL a b) P0 (fun k => f k.castSucc) j
      simp only [delL_apply] at this
      rw [show g j.castSucc = lc P0 (fun k => f k.castSucc) j from congrFun hgcs j, this]
      rw [show (fun k => del a b (f k.castSucc)) = lc M f' from funext hM, lc_lc]
    have e2 : (fun j : Fin (n + 1) => del a b (g j.castSucc)) = lc (M' * P') f' := by
      funext j; rw [hM', hP', lc_lc]
    have e3 := lc_inj hf'N.fam.2.2 (e1.symm.trans e2)
    have e4 := congrArg Matrix.det e3
    rw [Matrix.det_mul, Matrix.det_mul, hP'det, mul_one, hMdet, hM'det] at e4
    refine ⟨P, hP, ?_⟩
    rw [hdet]
    have hne := prod_dd_ne h U b
    exact (mul_eq_right₀ hne).1 e4

end

end DW
