import DW.NodesPoly3

/-!
# Consequences of the properties at smaller sets
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Polynomial

namespace DW

section
variable {K : Type} [Field K] [CharZero K] {a : ℕ → K}

theorem dd_ne (h : Generic a) {i j : ℕ} (hij : i ≠ j) : dd (a j) (a i) ≠ 0 := by
  have := h.d_ne i j hij
  unfold dd; exact this

/-- The deletion of one node is injective on the values at the other nodes. -/
theorem del_eq_zero (h : Generic a) {b : ℕ} {g : ℕ → K × K} (hg : del a b g = 0) {i : ℕ}
    (hib : i ≠ b) : g i = 0 := by
  have e := congrFun hg i
  simp only [del, hib, ↓reduceIte, Pi.zero_apply] at e
  apply act_inj (h.ne_zero i) (dd_ne h hib)
  rw [e, act_zero]

theorem AS_le_supp {G : Finset ℕ → Submodule K (ℕ → K × K)} {T : Finset ℕ}
    (hs : G T ≤ suppOn T) : AS G T ≤ suppOn T :=
  sup_le hs ((Submodule.span_singleton_le_iff_mem _ _).2 (oneOn_mem_suppOn T))

/-- Spaces with the degree bounds and the inclusion for deletion are good. -/
theorem good_of_base (h : Generic a) {G : Finset ℕ → Submodule K (ℕ → K × K)} {T : Finset ℕ}
    (hT : 2 ≤ T.card) (hs : G T ≤ suppOn T) (hd : ∀ g ∈ G T, DegOK a T g)
    (hr : Module.finrank K (G T) + 1 = T.card)
    (hdel : ∀ b ∈ T, Submodule.map (delL a b) (G T) ≤ AS G (T.erase b))
    (hsub : ∀ b ∈ T, GoodAt a G (T.erase b)) : GoodAt a G T where
  supp := hs
  dim _ := hr
  one _ hone := oneOn_not_of_deg h.inj hT (hd _ hone)
  deg _ := hd
  del _ b hb := by
    have hsb := hsub b hb
    have hcard : (T.erase b).card = T.card - 1 := Finset.card_erase_of_mem hb
    have hne : (T.erase b).Nonempty := Finset.card_pos.1 (by omega)
    have : FiniteDimensional K (AS G (T.erase b)) :=
      Submodule.finiteDimensional_of_le (AS_le_supp hsb.supp)
    have : FiniteDimensional K (G T) := Submodule.finiteDimensional_of_le hs
    apply Submodule.eq_of_le_of_finrank_eq (hdel b hb)
    rw [finrank_AS hsb.supp (hsb.one hne) (oneOn_ne_zero hne)]
    have hinj : Function.Injective ((delL a b).domRestrict (G T)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      apply Subtype.ext
      have hz : del a b (g : ℕ → K × K) = 0 := hg
      exact eq_zero_of_deg h.inj hT (hs g.2) (hd g g.2) hb
        (fun i _ hib => del_eq_zero h hz hib)
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]
    have := hsb.dim hne
    omega

/-- `E_T = A_T + ⟨v⟩`. -/
def ES (G : Finset ℕ → Submodule K (ℕ → K × K)) (a : ℕ → K) (T : Finset ℕ) :
    Submodule K (ℕ → K × K) :=
  AS G T ⊔ Submodule.span K {vOn a T}

theorem map_AS_le {G : Finset ℕ → Submodule K (ℕ → K × K)} {U : Finset ℕ}
    (hU : GoodAt a G U) (h2 : 2 ≤ U.card) {b : ℕ} (hb : b ∈ U) :
    Submodule.map (delL a b) (AS G U) ≤ ES G a (U.erase b) := by
  rw [AS, Submodule.map_sup, Submodule.map_span, Set.image_singleton, hU.del h2 b hb]
  apply sup_le le_sup_left
  rw [Submodule.span_singleton_le_iff_mem, delL_apply, del_oneOn]
  apply Submodule.add_mem
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

theorem ES_le_map {G : Finset ℕ → Submodule K (ℕ → K × K)} {U : Finset ℕ}
    (hU : GoodAt a G U) (h2 : 2 ≤ U.card) {b : ℕ} (hb : b ∈ U) :
    ES G a (U.erase b) ≤ Submodule.map (delL a b) (AS G U) := by
  have h1 : AS G (U.erase b) ≤ Submodule.map (delL a b) (AS G U) := by
    rw [← hU.del h2 b hb]
    exact Submodule.map_mono le_sup_left
  apply sup_le h1
  rw [Submodule.span_singleton_le_iff_mem]
  have e : vOn a (U.erase b) = delL a b (oneOn U) - a b • oneOn (U.erase b) := by
    rw [delL_apply, del_oneOn]; abel
  rw [e]
  apply Submodule.sub_mem
  · exact Submodule.mem_map_of_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.smul_mem _ _ (h1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

/-- An element of `A_U` vanishing after deleting a node is zero. -/
theorem inj_AS (h : Generic a) {G : Finset ℕ → Submodule K (ℕ → K × K)} {U : Finset ℕ}
    (hU : GoodAt a G U) (h2 : 2 ≤ U.card) {b : ℕ} (hb : b ∈ U) (hUb : GoodAt a G (U.erase b))
    {w : ℕ → K × K} (hw : w ∈ AS G U) (hz : del a b w = 0) : w = 0 := by
  obtain ⟨y, hy, z, hz', rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.1 hz'
  have hcard : (U.erase b).card = U.card - 1 := Finset.card_erase_of_mem hb
  have hne : (U.erase b).Nonempty := Finset.card_pos.1 (by omega)
  have hdy : del a b y ∈ AS G (U.erase b) := by
    rw [← hU.del h2 b hb]; exact Submodule.mem_map_of_mem hy
  have hsum : del a b y + κ • (vOn a (U.erase b) + a b • oneOn (U.erase b)) = 0 := by
    rw [← del_oneOn, ← delL_apply, ← delL_apply, ← map_smul, ← map_add, delL_apply]; exact hz
  have hκ : κ = 0 := by
    by_contra hκ
    apply vOn_not_mem h.ne_zero h.inj hUb hne
    have e : vOn a (U.erase b) = -κ⁻¹ • del a b y - a b • oneOn (U.erase b) := by
      have : κ • vOn a (U.erase b) = -del a b y - (κ * a b) • oneOn (U.erase b) := by
        rw [← sub_eq_zero, ← hsum, smul_add, smul_smul]; abel
      rw [← inv_smul_smul₀ hκ (vOn a (U.erase b)), this, smul_sub, smul_smul, inv_mul_cancel_left₀ hκ,
        smul_neg]
      module
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hdy)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  subst hκ
  simp only [zero_smul, add_zero] at hsum ⊢
  exact eq_zero_of_deg h.inj h2 (hU.supp hy) (hU.deg h2 y hy) hb
    (fun i _ hib => del_eq_zero h hsum hib)

/-- The small-size genericity facts used for `F2`. -/
theorem gen_two (h : Generic a) {U : Finset ℕ} (hU : U.card = 2) :
    (4 + (PT a U).coeff 1) * (1 - (PT a U).coeff 0) ≠ 0 := by
  have hne : U.Nonempty := Finset.card_pos.1 (by omega)
  have c1 : (PT a U).coeff 1 = -∑ i ∈ U, a i := by
    have := PT_coeff_pred a (T := U) (by omega); rwa [hU] at this
  rw [c1, PT_coeff_zero]
  apply mul_ne_zero
  · have := h.ne_zero_of_const (MvPolynomial.C 4 - ∑ i ∈ U, MvPolynomial.X i) (by
      rw [map_sub, MvPolynomial.constantCoeff_C, map_sum]; simp)
    simpa [map_sum, sub_eq_add_neg] using this
  · have := h.ne_zero_of_const (MvPolynomial.C 1 - ∏ i ∈ U, -MvPolynomial.X i) (by
      rw [map_sub, MvPolynomial.constantCoeff_C, map_prod]; simp [hU])
    simpa [map_prod] using this

theorem gen_three (h : Generic a) {U : Finset ℕ} (hU : U.card = 3) :
    4 + (PT a U).coeff 0 ≠ 0 := by
  have hne : U.Nonempty := Finset.card_pos.1 (by omega)
  rw [PT_coeff_zero]
  have := h.ne_zero_of_const (MvPolynomial.C 4 + ∏ i ∈ U, -MvPolynomial.X i) (by
    rw [map_add, MvPolynomial.constantCoeff_C, map_prod]; simp [hU])
  simpa [map_prod] using this

/-- An element of `E_U` vanishing after deleting a node is zero (needs `|U| ≥ 3`). -/
theorem inj_ES (h : Generic a) {G : Finset ℕ → Submodule K (ℕ → K × K)} {U : Finset ℕ}
    (hU : GoodAt a G U) (h3 : 3 ≤ U.card) {b : ℕ} (hb : b ∈ U) (hUb : GoodAt a G (U.erase b))
    {w : ℕ → K × K} (hw : w ∈ ES G a U) (hz : del a b w = 0) : w = 0 := by
  obtain ⟨x, hx, z, hz', rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.1 hz'
  obtain ⟨y, hy, z2, hz2, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨κ, rfl⟩ := Submodule.mem_span_singleton.1 hz2
  have hcard : (U.erase b).card = U.card - 1 := Finset.card_erase_of_mem hb
  have hdy : del a b y ∈ AS G (U.erase b) := by
    rw [← hU.del (by omega) b hb]; exact Submodule.mem_map_of_mem hy
  have hsum : del a b y + κ • (vOn a (U.erase b) + a b • oneOn (U.erase b)) +
      lam • (v2On a (U.erase b) + a b • vOn a (U.erase b)) = 0 := by
    rw [← del_oneOn, ← del_vOn, ← delL_apply, ← delL_apply, ← delL_apply, ← map_smul, ← map_smul,
      ← map_add, ← map_add, delL_apply]; exact hz
  have hm : lam • v2On a (U.erase b) + (κ + lam * a b) • vOn a (U.erase b) ∈ AS G (U.erase b) := by
    have e : lam • v2On a (U.erase b) + (κ + lam * a b) • vOn a (U.erase b) =
        -del a b y - (κ * a b) • oneOn (U.erase b) := by
      rw [← sub_eq_zero, ← hsum, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hdy)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  obtain ⟨hlam, hκ⟩ := F2 h.ne_zero h.inj hUb (by omega) (gen_two h) (gen_three h) hm
  rw [hlam, zero_mul, add_zero] at hκ
  subst hlam hκ
  simp only [zero_smul, add_zero] at hsum ⊢
  exact eq_zero_of_deg h.inj (by omega) (hU.supp hy) (hU.deg (by omega) y hy) hb
    (fun i _ hib => del_eq_zero h hsum hib)

end

end DW
