import DW.NodesB3

/-!
# Explicit spaces: four nodes
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Polynomial

namespace DW

section Four
variable {K : Type} [Field K]

theorem fin3_forall {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j => by fin_cases j <;> assumption⟩

/-- The determinant of the four-node system, in terms of `e₁, …, e₄`. -/
def Dfun {R : Type} [CommRing R] (e1 e2 e3 e4 : R) : R :=
  (4 - e1) * (1 - 4 * (4 - e1) - e4) + (4 - e3 + (4 - e1) * (e4 - e2))

theorem map_Dfun {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (e1 e2 e3 e4 : R) :
    f (Dfun e1 e2 e3 e4) = Dfun (f e1) (f e2) (f e3) (f e4) := by
  simp [Dfun, map_ofNat]

theorem Dfun_ne {a : ℕ → K} (h : Generic a) (T : Finset ℕ) :
    Dfun (es a T 1) (es a T 2) (es a T 3) (es a T 4) ≠ 0 := by
  have := h.ne_zero_of_const (Dfun (es (fun l => MvPolynomial.X l) T 1)
    (es (fun l => MvPolynomial.X l) T 2) (es (fun l => MvPolynomial.X l) T 3)
    (es (fun l => MvPolynomial.X l) T 4)) (by
      rw [map_Dfun, map_es, map_es, map_es, map_es]
      simp only [MvPolynomial.constantCoeff_X]
      rw [es_zero_nodes T 0, es_zero_nodes T 1, es_zero_nodes T 2, es_zero_nodes T 3]
      norm_num [Dfun])
  have e : MvPolynomial.aeval a (Dfun (es (fun l => MvPolynomial.X (R := ℤ) l) T 1)
      (es (fun l => MvPolynomial.X l) T 2) (es (fun l => MvPolynomial.X l) T 3)
      (es (fun l => MvPolynomial.X l) T 4)) =
      Dfun (MvPolynomial.aeval a (es (fun l => MvPolynomial.X (R := ℤ) l) T 1))
      (MvPolynomial.aeval a (es (fun l => MvPolynomial.X (R := ℤ) l) T 2))
      (MvPolynomial.aeval a (es (fun l => MvPolynomial.X (R := ℤ) l) T 3))
      (MvPolynomial.aeval a (es (fun l => MvPolynomial.X (R := ℤ) l) T 4)) :=
    map_Dfun (MvPolynomial.aeval (R := ℤ) a).toRingHom _ _ _ _
  rw [e, map_es, map_es, map_es, map_es] at this
  simpa only [MvPolynomial.aeval_X] using this

noncomputable def d4 (a : ℕ → K) (T : Finset ℕ) : K := 4 - es a T 1
noncomputable def k4 (a : ℕ → K) (T : Finset ℕ) : K :=
  4 - es a T 3 + (4 - es a T 1) * (es a T 4 - es a T 2)
noncomputable def D4 (a : ℕ → K) (T : Finset ℕ) : K :=
  Dfun (es a T 1) (es a T 2) (es a T 3) (es a T 4)

noncomputable def pp4 (a : ℕ → K) (T : Finset ℕ) : Fin 3 → K[X] :=
  ![C (d4 a T * D4 a T), C (d4 a T * D4 a T) * X, C (d4 a T * D4 a T) * X ^ 2]

noncomputable def qq4 (a : ℕ → K) (T : Finset ℕ) : Fin 3 → K[X] :=
  ![C (-d4 a T ^ 3) * X + C (-d4 a T ^ 2) * X ^ 2,
    C (-d4 a T * k4 a T) * X + C (D4 a T - k4 a T) * X ^ 2,
    C (es a T 4 * d4 a T * D4 a T) +
      C (-d4 a T * (k4 a T * es a T 1 + d4 a T ^ 2 * (es a T 4 - es a T 2))) * X +
      C (D4 a T * es a T 1 - k4 a T * es a T 1 - d4 a T ^ 2 * (es a T 4 - es a T 2)) * X ^ 2]

noncomputable def w4 (a : ℕ → K) (T : Finset ℕ) (j : Fin 3) : ℕ → K × K :=
  wv a T (pp4 a T j) (qq4 a T j)

/-- The space at four nodes. -/
noncomputable def G4' (a : ℕ → K) (T : Finset ℕ) : Submodule K (ℕ → K × K) :=
  Submodule.span K (Set.range (w4 a T))

theorem G4'_supp (a : ℕ → K) (T : Finset ℕ) : G4' a T ≤ suppOn T := by
  rw [G4', Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact wv_mem_suppOn a T _ _

theorem G4'_deg {a : ℕ → K} {T : Finset ℕ} (hT : T.card = 4) :
    ∀ g ∈ G4' a T, DegOK a T g := by
  have : G4' a T ≤ degSub a T := by
    rw [G4', Submodule.span_le, Set.range_subset_iff, fin3_forall]
    refine ⟨?_, ?_, ?_⟩ <;> apply wv_degOK <;> rw [hT] <;>
      simp only [pp4, qq4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, prod_neg_four hT] <;>
      first | compute_degree! | (simp [coeff_X, coeff_C, coeff_X_pow, mul_assoc]; try ring)
  exact fun g hg => this hg

theorem G4'_finrank {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 4) :
    Module.finrank K (G4' a T) = 3 := by
  classical
  rw [G4', finrank_span_eq_card]
  · simp
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : d4 a T * D4 a T ≠ 0 := mul_ne_zero (delta_ne h T) (Dfun_ne h T)
  have hP : (C (g 0) + C (g 1) * X + C (g 2) * X ^ 2 : K[X]) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image a)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have := congrArg Prod.fst (congrFun hg i)
      simp only [Fin.sum_univ_three, w4, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        wv_apply hi, pp4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Prod.smul_mk, Prod.fst_add, smul_eq_mul, eval_C,
        eval_mul, eval_X, eval_pow, Pi.zero_apply, Prod.fst_zero] at this
      have e : d4 a T * D4 a T * eval (a i) (C (g 0) + C (g 1) * X + C (g 2) * X ^ 2) = 0 := by
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]; linear_combination this
      exact (mul_eq_zero.1 e).resolve_left hc
    · rw [Finset.card_image_of_injective _ h.inj, hT]
      calc _ ≤ 2 := by compute_degree!
        _ < 4 := by norm_num
  have c0 := congrArg (fun p => Polynomial.coeff p 0) hP
  have c1 := congrArg (fun p => Polynomial.coeff p 1) hP
  have c2 := congrArg (fun p => Polynomial.coeff p 2) hP
  simp at c0 c1 c2
  intro i; fin_cases i
  · exact c0
  · exact c1
  · exact c2

set_option maxHeartbeats 2000000 in
theorem G4'_del {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 4) :
    ∀ b ∈ T, Submodule.map (delL a b) (G4' a T) ≤
      G3' a (T.erase b) ⊔ Submodule.span K {oneOn (T.erase b)} := by
  intro b hb
  set R := T.erase b with hRdef
  have hR : R.card = 3 := by rw [Finset.card_erase_of_mem hb, hT]
  have hs := cubic_three (a := a) hR
  have t1 : es a T 1 = es a R 1 + a b := by rw [es_insert_erase a hb 0, es_zero]; ring
  have t2 : es a T 2 = es a R 2 + a b * es a R 1 := es_insert_erase a hb 1
  have t3 : es a T 3 = es a R 3 + a b * es a R 2 := es_insert_erase a hb 2
  have t4 : es a T 4 = a b * es a R 3 := by
    rw [es_insert_erase a hb 3, es_eq_zero a (show R.card < 3 + 1 by omega)]; ring
  have mem3 : ∀ α β κ : K, α • w3 a R 0 + β • w3 a R 1 + κ • oneOn R ∈
      G3' a R ⊔ Submodule.span K {oneOn R} := fun α β κ =>
    add_mem (add_mem
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have supp3 : ∀ α β κ : K, α • w3 a R 0 + β • w3 a R 1 + κ • oneOn R ∈ suppOn R :=
    fun α β κ => add_mem (add_mem (Submodule.smul_mem _ _ (wv_mem_suppOn _ _ _ _))
      (Submodule.smul_mem _ _ (wv_mem_suppOn _ _ _ _))) (Submodule.smul_mem _ _
        (oneOn_mem_suppOn R))
  rw [Submodule.map_le_iff_le_comap, G4', Submodule.span_le, Set.range_subset_iff, fin3_forall]
  simp only [SetLike.mem_coe, Submodule.mem_comap, delL_apply]
  refine ⟨?_, ?_, ?_⟩
  · refine del_mem_of (t := (-(es a R 1)^3*(a b)^2 + 4*(es a R 1)^3*(a b) - (es a R 1)^3 - (es a R 1)^2*(es a R 2)*(a b) - 2*(es a R 1)^2*(a b)^3 + 20*(es a R 1)^2*(a b)^2 - 50*(es a R 1)^2*(a b) + 12*(es a R 1)^2 - (es a R 1)*(es a R 2)*(a b)^2 + 8*(es a R 1)*(es a R 2)*(a b) + (es a R 1)*(es a R 3)*(a b) - (es a R 1)*(a b)^4 + 20*(es a R 1)*(a b)^3 - 113*(es a R 1)*(a b)^2 + 204*(es a R 1)*(a b) - 48*(es a R 1) + 4*(es a R 2)*(a b)^2 - 16*(es a R 2)*(a b) + (es a R 3)*(a b)^2 - 4*(es a R 3)*(a b) + 4*(a b)^4 - 48*(a b)^3 + 192*(a b)^2 - 272*(a b) + 64) • w3 a R 0 + ((es a R 1)^2 + 2*(es a R 1)*(a b) - 8*(es a R 1) + (a b)^2 - 8*(a b) + 16) • w3 a R 1 +
      (-(es a R 1)^4 - 3*(es a R 1)^3*(a b) + 16*(es a R 1)^3 - 3*(es a R 1)^2*(a b)^2 + 36*(es a R 1)^2*(a b) - 96*(es a R 1)^2 - (es a R 1)*(a b)^3 + 24*(es a R 1)*(a b)^2 - 144*(es a R 1)*(a b) + 256*(es a R 1) + 4*(a b)^3 - 48*(a b)^2 + 192*(a b) - 256) • oneOn R)
      (4 - es a R 1) (delta_ne h R) (wv_mem_suppOn _ _ _ _) ?_ ?_ ?_
    · exact mem3 _ _ _
    · exact supp3 _ _ _
    · intro i hi
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi
      have hsi := hs i hi
      have hi' : i ∈ R := hi
      simp only [w4, w3, wv_apply hiT, wv_apply hi', pp4, qq4, pp3, qq3, Pi.add_apply,
        Pi.smul_apply, oneOn, ite_eq_left hi', Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, eval_C, eval_X, eval_add, eval_mul, eval_pow, d4, k4, D4, Dfun,
        t1, t2, t3, t4]
      apply act_eq_of (h.ne_zero i)
      · linear_combination (0) * hsi
      · linear_combination ((es a R 1)^3 + 2*(es a R 1)^2*(a b) - 12*(es a R 1)^2 + (es a R 1)*(a b)^2 - 16*(es a R 1)*(a b) + 48*(es a R 1) - 4*(a b)^2 + 32*(a b) - 64) * hsi
  · refine del_mem_of (t := (-(es a R 1)^3*(a b) - (es a R 1)^2*(es a R 2) + (es a R 1)^2*(es a R 3)*(a b) - 2*(es a R 1)^2*(a b)^2 + 8*(es a R 1)^2*(a b) - (es a R 1)*(es a R 2)*(a b) + 8*(es a R 1)*(es a R 2) + 2*(es a R 1)*(es a R 3)*(a b)^2 - 8*(es a R 1)*(es a R 3)*(a b) + (es a R 1)*(es a R 3) - (es a R 1)*(a b)^3 + 8*(es a R 1)*(a b)^2 - 16*(es a R 1)*(a b) - 4*(es a R 1) + 4*(es a R 2)*(a b) - 16*(es a R 2) + (es a R 3)*(a b)^3 - 8*(es a R 3)*(a b)^2 + 17*(es a R 3)*(a b) - 4*(es a R 3) - 4*(a b) + 16) • w3 a R 0 + (-(es a R 1)^3*(a b)^2 + 4*(es a R 1)^3*(a b) - (es a R 1)^2*(es a R 2)*(a b) - 2*(es a R 1)^2*(a b)^3 + 20*(es a R 1)^2*(a b)^2 - 47*(es a R 1)^2*(a b) + 4*(es a R 1)^2 - (es a R 1)*(es a R 2)*(a b)^2 + 8*(es a R 1)*(es a R 2)*(a b) - (es a R 1)*(a b)^4 + 20*(es a R 1)*(a b)^3 - 110*(es a R 1)*(a b)^2 + 188*(es a R 1)*(a b) - 31*(es a R 1) + 4*(es a R 2)*(a b)^2 - 16*(es a R 2)*(a b) + 4*(a b)^4 - 47*(a b)^3 + 184*(a b)^2 - 255*(a b) + 60) • w3 a R 1 +
      ((es a R 1)^4*(es a R 3)*(a b)^2 - 4*(es a R 1)^4*(es a R 3)*(a b) - (es a R 1)^4*(a b) + (es a R 1)^3*(es a R 2)*(es a R 3)*(a b) - (es a R 1)^3*(es a R 2) + 2*(es a R 1)^3*(es a R 3)*(a b)^3 - 24*(es a R 1)^3*(es a R 3)*(a b)^2 + 64*(es a R 1)^3*(es a R 3)*(a b) - 2*(es a R 1)^3*(a b)^2 + 12*(es a R 1)^3*(a b) + (es a R 1)^2*(es a R 2)*(es a R 3)*(a b)^2 - 12*(es a R 1)^2*(es a R 2)*(es a R 3)*(a b) - (es a R 1)^2*(es a R 2)*(a b) + 12*(es a R 1)^2*(es a R 2) - (es a R 1)^2*(es a R 3)^2*(a b) + (es a R 1)^2*(es a R 3)*(a b)^4 - 28*(es a R 1)^2*(es a R 3)*(a b)^3 + 192*(es a R 1)^2*(es a R 3)*(a b)^2 - 380*(es a R 1)^2*(es a R 3)*(a b) + (es a R 1)^2*(es a R 3) - (es a R 1)^2*(a b)^3 + 16*(es a R 1)^2*(a b)^2 - 48*(es a R 1)^2*(a b) - 4*(es a R 1)^2 - 8*(es a R 1)*(es a R 2)*(es a R 3)*(a b)^2 + 48*(es a R 1)*(es a R 2)*(es a R 3)*(a b) + 8*(es a R 1)*(es a R 2)*(a b) - 48*(es a R 1)*(es a R 2) - (es a R 1)*(es a R 3)^2*(a b)^2 + 8*(es a R 1)*(es a R 3)^2*(a b) - 8*(es a R 1)*(es a R 3)*(a b)^4 + 128*(es a R 1)*(es a R 3)*(a b)^3 - 636*(es a R 1)*(es a R 3)*(a b)^2 + 993*(es a R 1)*(es a R 3)*(a b) - 8*(es a R 1)*(es a R 3) + 4*(es a R 1)*(a b)^3 - 32*(es a R 1)*(a b)^2 + 60*(es a R 1)*(a b) + 32*(es a R 1) + 16*(es a R 2)*(es a R 3)*(a b)^2 - 64*(es a R 2)*(es a R 3)*(a b) - 16*(es a R 2)*(a b) + 64*(es a R 2) + 4*(es a R 3)^2*(a b)^2 - 16*(es a R 3)^2*(a b) + 16*(es a R 3)*(a b)^4 - 192*(es a R 3)*(a b)^3 + 752*(es a R 3)*(a b)^2 - 964*(es a R 3)*(a b) + 16*(es a R 3) + 16*(a b) - 64) • oneOn R)
      (4 - es a R 1) (delta_ne h R) (wv_mem_suppOn _ _ _ _) ?_ ?_ ?_
    · exact mem3 _ _ _
    · exact supp3 _ _ _
    · intro i hi
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi
      have hsi := hs i hi
      have hi' : i ∈ R := hi
      simp only [w4, w3, wv_apply hiT, wv_apply hi', pp4, qq4, pp3, qq3, Pi.add_apply,
        Pi.smul_apply, oneOn, ite_eq_left hi', Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, eval_C, eval_X, eval_add, eval_mul, eval_pow, d4, k4, D4, Dfun,
        t1, t2, t3, t4]
      apply act_eq_of (h.ne_zero i)
      · linear_combination (0) * hsi
      · linear_combination (4*(es a R 1)^3 - (es a R 1)^2*(es a R 3)*(a b) + 8*(es a R 1)^2*(a b) - 47*(es a R 1)^2 - (es a R 1)*(es a R 3)*(a b)^2 + 8*(es a R 1)*(es a R 3)*(a b) + 4*(es a R 1)*(a b)^2 - 63*(es a R 1)*(a b) + 184*(es a R 1) + 4*(es a R 3)*(a b)^2 - 16*(es a R 3)*(a b) - 16*(a b)^2 + 124*(a b) - 240) * hsi
  · refine del_mem_of (t := ((es a R 1)^3*(es a R 2)*(a b)^2 - 4*(es a R 1)^3*(es a R 2)*(a b) - 4*(es a R 1)^3*(a b) + (es a R 1)^2*(es a R 2)^2*(a b) + 2*(es a R 1)^2*(es a R 2)*(a b)^3 - 20*(es a R 1)^2*(es a R 2)*(a b)^2 + 48*(es a R 1)^2*(es a R 2)*(a b) - 4*(es a R 1)^2*(es a R 2) + 4*(es a R 1)^2*(es a R 3)*(a b) + (es a R 1)^2*(es a R 3) - 8*(es a R 1)^2*(a b)^2 + 32*(es a R 1)^2*(a b) - 4*(es a R 1)^2 + (es a R 1)*(es a R 2)^2*(a b)^2 - 8*(es a R 1)*(es a R 2)^2*(a b) - (es a R 1)*(es a R 2)*(es a R 3)*(a b) + (es a R 1)*(es a R 2)*(a b)^4 - 20*(es a R 1)*(es a R 2)*(a b)^3 + 112*(es a R 1)*(es a R 2)*(a b)^2 - 192*(es a R 1)*(es a R 2)*(a b) + 32*(es a R 1)*(es a R 2) + 8*(es a R 1)*(es a R 3)*(a b)^2 - 30*(es a R 1)*(es a R 3)*(a b) - 4*(es a R 1)*(es a R 3) - 4*(es a R 1)*(a b)^3 + 32*(es a R 1)*(a b)^2 - 72*(es a R 1)*(a b) + 16*(es a R 1) - 4*(es a R 2)^2*(a b)^2 + 16*(es a R 2)^2*(a b) - (es a R 2)*(es a R 3)*(a b)^2 + 4*(es a R 2)*(es a R 3)*(a b) - 4*(es a R 2)*(a b)^4 + 48*(es a R 2)*(a b)^3 - 188*(es a R 2)*(a b)^2 + 256*(es a R 2)*(a b) - 64*(es a R 2) + 4*(es a R 3)*(a b)^3 - 31*(es a R 3)*(a b)^2 + 60*(es a R 3)*(a b) - 4*(a b)^2 + 16*(a b)) • w3 a R 0 + (-(es a R 1)^4*(a b)^2 + 4*(es a R 1)^4*(a b) - (es a R 1)^3*(es a R 2)*(a b) - 2*(es a R 1)^3*(a b)^3 + 20*(es a R 1)^3*(a b)^2 - 48*(es a R 1)^3*(a b) + 4*(es a R 1)^3 - (es a R 1)^2*(es a R 2)*(a b)^2 + 8*(es a R 1)^2*(es a R 2)*(a b) - (es a R 1)^2*(es a R 2) + (es a R 1)^2*(es a R 3)*(a b) - (es a R 1)^2*(a b)^4 + 20*(es a R 1)^2*(a b)^3 - 112*(es a R 1)^2*(a b)^2 + 200*(es a R 1)^2*(a b) - 31*(es a R 1)^2 + 4*(es a R 1)*(es a R 2)*(a b)^2 - 18*(es a R 1)*(es a R 2)*(a b) + 8*(es a R 1)*(es a R 2) + (es a R 1)*(es a R 3)*(a b)^2 - 8*(es a R 1)*(es a R 3)*(a b) + 4*(es a R 1)*(a b)^4 - 48*(es a R 1)*(a b)^3 + 200*(es a R 1)*(a b)^2 - 302*(es a R 1)*(a b) + 60*(es a R 1) - (es a R 2)*(a b)^2 + 8*(es a R 2)*(a b) - 16*(es a R 2) - 4*(es a R 3)*(a b)^2 + 16*(es a R 3)*(a b) + 4*(a b)^3 - 31*(a b)^2 + 60*(a b)) • w3 a R 1 +
      ((es a R 1)^5*(es a R 3)*(a b)^2 - 4*(es a R 1)^5*(es a R 3)*(a b) + (es a R 1)^4*(es a R 2)*(es a R 3)*(a b) + (es a R 1)^4*(es a R 2)*(a b)^2 - 4*(es a R 1)^4*(es a R 2)*(a b) + 3*(es a R 1)^4*(es a R 3)*(a b)^3 - 32*(es a R 1)^4*(es a R 3)*(a b)^2 + 80*(es a R 1)^4*(es a R 3)*(a b) - 4*(es a R 1)^4*(es a R 3) - 4*(es a R 1)^4*(a b) + (es a R 1)^3*(es a R 2)^2*(a b) + 2*(es a R 1)^3*(es a R 2)*(es a R 3)*(a b)^2 - 16*(es a R 1)^3*(es a R 2)*(es a R 3)*(a b) + (es a R 1)^3*(es a R 2)*(es a R 3) + 2*(es a R 1)^3*(es a R 2)*(a b)^3 - 24*(es a R 1)^3*(es a R 2)*(a b)^2 + 64*(es a R 1)^3*(es a R 2)*(a b) - 4*(es a R 1)^3*(es a R 2) - (es a R 1)^3*(es a R 3)^2*(a b) + 3*(es a R 1)^3*(es a R 3)*(a b)^4 - 60*(es a R 1)^3*(es a R 3)*(a b)^3 + 351*(es a R 1)^3*(es a R 3)*(a b)^2 - 640*(es a R 1)^3*(es a R 3)*(a b) + 64*(es a R 1)^3*(es a R 3) - 8*(es a R 1)^3*(a b)^2 + 48*(es a R 1)^3*(a b) - 4*(es a R 1)^3 + (es a R 1)^2*(es a R 2)^2*(a b)^2 - 12*(es a R 1)^2*(es a R 2)^2*(a b) + (es a R 1)^2*(es a R 2)*(es a R 3)*(a b)^3 - 24*(es a R 1)^2*(es a R 2)*(es a R 3)*(a b)^2 + 96*(es a R 1)^2*(es a R 2)*(es a R 3)*(a b) - 12*(es a R 1)^2*(es a R 2)*(es a R 3) + (es a R 1)^2*(es a R 2)*(a b)^4 - 28*(es a R 1)^2*(es a R 2)*(a b)^3 + 192*(es a R 1)^2*(es a R 2)*(a b)^2 - 384*(es a R 1)^2*(es a R 2)*(a b) + 48*(es a R 1)^2*(es a R 2) - 2*(es a R 1)^2*(es a R 3)^2*(a b)^2 + 12*(es a R 1)^2*(es a R 3)^2*(a b) - (es a R 1)^2*(es a R 3)^2 + (es a R 1)^2*(es a R 3)*(a b)^5 - 40*(es a R 1)^2*(es a R 3)*(a b)^4 + 430*(es a R 1)^2*(es a R 3)*(a b)^3 - 1768*(es a R 1)^2*(es a R 3)*(a b)^2 + 2560*(es a R 1)^2*(es a R 3)*(a b) - 376*(es a R 1)^2*(es a R 3) - 4*(es a R 1)^2*(a b)^3 + 64*(es a R 1)^2*(a b)^2 - 200*(es a R 1)^2*(a b) + 32*(es a R 1)^2 - 8*(es a R 1)*(es a R 2)^2*(a b)^2 + 48*(es a R 1)*(es a R 2)^2*(a b) - 8*(es a R 1)*(es a R 2)*(es a R 3)*(a b)^3 + 95*(es a R 1)*(es a R 2)*(es a R 3)*(a b)^2 - 256*(es a R 1)*(es a R 2)*(es a R 3)*(a b) + 48*(es a R 1)*(es a R 2)*(es a R 3) - 8*(es a R 1)*(es a R 2)*(a b)^4 + 128*(es a R 1)*(es a R 2)*(a b)^3 - 636*(es a R 1)*(es a R 2)*(a b)^2 + 1024*(es a R 1)*(es a R 2)*(a b) - 192*(es a R 1)*(es a R 2) - (es a R 1)*(es a R 3)^2*(a b)^3 + 16*(es a R 1)*(es a R 3)^2*(a b)^2 - 49*(es a R 1)*(es a R 3)^2*(a b) + 8*(es a R 1)*(es a R 3)^2 - 8*(es a R 1)*(es a R 3)*(a b)^5 + 175*(es a R 1)*(es a R 3)*(a b)^4 - 1320*(es a R 1)*(es a R 3)*(a b)^3 + 4208*(es a R 1)*(es a R 3)*(a b)^2 - 5112*(es a R 1)*(es a R 3)*(a b) + 960*(es a R 1)*(es a R 3) + 16*(es a R 1)*(a b)^3 - 132*(es a R 1)*(a b)^2 + 304*(es a R 1)*(a b) - 64*(es a R 1) + 16*(es a R 2)^2*(a b)^2 - 64*(es a R 2)^2*(a b) + 16*(es a R 2)*(es a R 3)*(a b)^3 - 124*(es a R 2)*(es a R 3)*(a b)^2 + 256*(es a R 2)*(es a R 3)*(a b) - 64*(es a R 2)*(es a R 3) + 16*(es a R 2)*(a b)^4 - 192*(es a R 2)*(a b)^3 + 752*(es a R 2)*(a b)^2 - 1024*(es a R 2)*(a b) + 256*(es a R 2) + 4*(es a R 3)^2*(a b)^3 - 32*(es a R 3)^2*(a b)^2 + 68*(es a R 3)^2*(a b) - 16*(es a R 3)^2 + 16*(es a R 3)*(a b)^5 - 252*(es a R 3)*(a b)^4 + 1472*(es a R 3)*(a b)^3 - 3840*(es a R 3)*(a b)^2 + 4064*(es a R 3)*(a b) - 896*(es a R 3) + 16*(a b)^2 - 64*(a b)) • oneOn R)
      (4 - es a R 1) (delta_ne h R) (wv_mem_suppOn _ _ _ _) ?_ ?_ ?_
    · exact mem3 _ _ _
    · exact supp3 _ _ _
    · intro i hi
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi
      have hsi := hs i hi
      have hi' : i ∈ R := hi
      simp only [w4, w3, wv_apply hiT, wv_apply hi', pp4, qq4, pp3, qq3, Pi.add_apply,
        Pi.smul_apply, oneOn, ite_eq_left hi', Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, eval_C, eval_X, eval_add, eval_mul, eval_pow, d4, k4, D4, Dfun,
        t1, t2, t3, t4]
      apply act_eq_of (h.ne_zero i)
      · linear_combination ((es a R 1)^4*(a b)^2 - 4*(es a R 1)^4*(a b) + (es a R 1)^3*(es a R 2)*(a b) + 2*(es a R 1)^3*(a b)^3 - 24*(es a R 1)^3*(a b)^2 + 63*(es a R 1)^3*(a b) + (es a R 1)^2*(es a R 2)*(a b)^2 - 12*(es a R 1)^2*(es a R 2)*(a b) - (es a R 1)^2*(es a R 3)*(a b) + (es a R 1)^2*(a b)^4 - 28*(es a R 1)^2*(a b)^3 + 190*(es a R 1)^2*(a b)^2 - 368*(es a R 1)^2*(a b) - 8*(es a R 1)*(es a R 2)*(a b)^2 + 48*(es a R 1)*(es a R 2)*(a b) - (es a R 1)*(es a R 3)*(a b)^2 + 8*(es a R 1)*(es a R 3)*(a b) - 8*(es a R 1)*(a b)^4 + 127*(es a R 1)*(a b)^3 - 620*(es a R 1)*(a b)^2 + 944*(es a R 1)*(a b) + 16*(es a R 2)*(a b)^2 - 64*(es a R 2)*(a b) + 4*(es a R 3)*(a b)^2 - 16*(es a R 3)*(a b) + 16*(a b)^4 - 188*(a b)^3 + 720*(a b)^2 - 896*(a b)) * hsi
      · linear_combination (16*(es a R 1)^3 - (es a R 1)^2*(es a R 2)*(a b) - 4*(es a R 1)^2*(es a R 3)*(a b) - (es a R 1)^2*(es a R 3) + 32*(es a R 1)^2*(a b) - 184*(es a R 1)^2 - (es a R 1)*(es a R 2)*(a b)^2 + 8*(es a R 1)*(es a R 2)*(a b) - 4*(es a R 1)*(es a R 3)*(a b)^2 + 31*(es a R 1)*(es a R 3)*(a b) + 8*(es a R 1)*(es a R 3) + 16*(es a R 1)*(a b)^2 - 248*(es a R 1)*(a b) + 704*(es a R 1) + 4*(es a R 2)*(a b)^2 - 16*(es a R 2)*(a b) + 16*(es a R 3)*(a b)^2 - 60*(es a R 3)*(a b) - 16*(es a R 3) - 64*(a b)^2 + 480*(a b) - 896) * hsi

end Four

end DW
