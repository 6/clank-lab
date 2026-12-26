import Hurwitz.Cnt

/-! The rank of `ℂ[x]` over `ℂ[G]` is the product of the degrees. -/

open MvPolynomial

namespace Bez

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `ℂ[x]`, seen as an algebra over the polynomial ring in the `G_j`. -/
def AA (_ : κ → MvPolynomial ι ℂ) : Type := MvPolynomial ι ℂ

variable (G : κ → MvPolynomial ι ℂ)

noncomputable instance : CommRing (AA G) := inferInstanceAs (CommRing (MvPolynomial ι ℂ))
instance : IsDomain (AA G) := inferInstanceAs (IsDomain (MvPolynomial ι ℂ))
noncomputable instance : Algebra ℂ (AA G) := inferInstanceAs (Algebra ℂ (MvPolynomial ι ℂ))
noncomputable instance instAlgAA : Algebra (MvPolynomial κ ℂ) (AA G) :=
  RingHom.toAlgebra ((aeval G : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial ι ℂ) :
    MvPolynomial κ ℂ →+* MvPolynomial ι ℂ)

lemma algebraMap_AA (Q : MvPolynomial κ ℂ) :
    (algebraMap (MvPolynomial κ ℂ) (AA G) Q) = (aeval G Q : MvPolynomial ι ℂ) := rfl

variable {G} in
/-- The underlying polynomial. -/
def val (a : AA G) : MvPolynomial ι ℂ := a

variable {G} in
/-- A polynomial as an element of the algebra. -/
def mk (a : MvPolynomial ι ℂ) : AA G := a

lemma smul_AA (Q : MvPolynomial κ ℂ) (a : AA G) :
    Q • a = mk ((aeval G Q : MvPolynomial ι ℂ) * val a) := rfl

instance : IsScalarTower ℂ (MvPolynomial κ ℂ) (AA G) := by
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  rw [algebraMap_AA]
  exact ((aeval G).commutes r).symm

variable {G} {D : κ → ℕ}

/-- Finiteness. -/
lemma finite_AA (hhom : ∀ j, (G j).IsHomogeneous (D j)) (hD : ∀ j, 0 < D j)
    (hz : ∀ x : ι → ℂ, (∀ j, eval x (G j) = 0) → x = 0) :
    Module.Finite (MvPolynomial κ ℂ) (AA G) := by
  obtain ⟨K, hK⟩ := exists_span hhom hD hz
  have hfin := Ex.finite (w := (1 : ι → ℕ)) (fun _ => one_pos) K
  refine ⟨Submodule.fg_def.2 ⟨Set.range fun α : Ex (1 : ι → ℕ) K => (mk (monomial α.1 (1 : ℂ)) : AA G),
    Set.finite_range _, ?_⟩⟩
  rw [eq_top_iff]
  intro q _
  have h : val q ∈ Submodule.span ℂ _ := hK _ (val q) le_rfl
  suffices ∀ p ∈ Sp G D K (val q).totalDegree, mk p ∈ Submodule.span (MvPolynomial κ ℂ)
      (Set.range fun α : Ex (1 : ι → ℕ) K => (mk (monomial α.1 (1 : ℂ)) : AA G)) from this _ h
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨α, β, h1, -, rfl⟩ := hp
    have : (mk (monomial α 1 * aeval G (monomial β (1 : ℂ))) : AA G) =
        (monomial β (1 : ℂ) : MvPolynomial κ ℂ) • (mk (monomial α (1 : ℂ)) : AA G) := by
      rw [smul_AA, mul_comm]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, h1⟩, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add p q _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul r p _ h =>
    have : (mk (r • p) : AA G) = (C r : MvPolynomial κ ℂ) • (mk p : AA G) := by
      rw [smul_AA, aeval_C, smul_eq_C_mul]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ h

/-- The `G_j` are algebraically independent. -/
lemma injective_AA (e : ι ≃ κ) [Module.Finite (MvPolynomial κ ℂ) (AA G)] :
    Function.Injective (algebraMap (MvPolynomial κ ℂ) (AA G)) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range G)) (MvPolynomial ι ℂ) := by
    refine ⟨fun a => ?_⟩
    have h1 : IsIntegral (MvPolynomial κ ℂ) (mk a : AA G) := Algebra.IsIntegral.isIntegral _
    have h2 : IsIntegral (Algebra.adjoin ℂ (Set.range G)) a := by
      obtain ⟨p, hp, h3⟩ := h1
      let ψ : MvPolynomial κ ℂ →+* Algebra.adjoin ℂ (Set.range G) :=
        ((aeval G : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial ι ℂ).codRestrict _ fun Q => by
          rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩ : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom
      refine ⟨p.map ψ, hp.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact h3
    exact h2.isAlgebraic
  have htr := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ G (by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_congr e])
  exact htr.1

/-- Upper bound for the rank. -/
lemma rank_upper {m₀ r : ℕ} (hhom : ∀ j, (G j).IsHomogeneous (D j)) (hD : ∀ j, 0 < D j)
    {b : Fin r → AA G} (hb : LinearIndependent (MvPolynomial κ ℂ) b)
    (hc : ∀ i, (val (b i)).totalDegree ≤ m₀) (m : ℕ) :
    r * Nat.card (Ex D m) ≤ Nat.card (Ex (1 : ι → ℕ) (m + m₀)) := by
  classical
  have := @Fintype.ofFinite (Ex D m) (Ex.finite hD m)
  have := @Fintype.ofFinite (Ex (1 : ι → ℕ) (m + m₀)) (Ex.finite (fun _ => one_pos) _)
  have h1 : LinearIndependent ℂ fun β : Ex D m => (monomial β.1 (1 : ℂ) : MvPolynomial κ ℂ) := by
    have := (basisMonomials κ ℂ).linearIndependent.comp (fun β : Ex D m => β.1) Subtype.val_injective
    simpa [Function.comp_def, coe_basisMonomials] using this
  have h2 := linearIndependent_smul h1 hb
  let u : Ex (1 : ι → ℕ) (m + m₀) → AA G := fun α => mk (monomial α.1 (1 : ℂ))
  have h3 := linearIndependent_le_span' _ h2
    (Set.range u) ?_
  · rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_fin] at h3
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]
    exact h3.trans (Fintype.card_range_le _)
  · rintro _ ⟨⟨β, i⟩, rfl⟩
    change ((aeval G (monomial β.1 (1 : ℂ)) : MvPolynomial ι ℂ) * val (b i)) ∈
      (Submodule.span ℂ (Set.range fun α : Ex (1 : ι → ℕ) (m + m₀) => monomial α.1 (1 : ℂ)) :
        Submodule ℂ (MvPolynomial ι ℂ))
    set q : MvPolynomial ι ℂ := aeval G (monomial β.1 (1 : ℂ)) * val (b i)
    have hq : q.totalDegree ≤ m + m₀ := by
      refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hc i))
      rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) β.2)
      exact (totalDegree_pow _ _).trans (by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (hhom j).totalDegree_le)
    rw [q.as_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [show monomial α (q.coeff α) = q.coeff α • monomial α (1 : ℂ) by rw [smul_monomial]; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨α, by rw [wt_one_eq]; exact (le_totalDegree hα).trans hq⟩, rfl⟩)

/-- A maximal independent family spans up to a denominator. -/
lemma exists_denom [Module.Finite (MvPolynomial κ ℂ) (AA G)] {r : ℕ}
    (hr : r = Module.finrank (MvPolynomial κ ℂ) (AA G))
    {b : Fin r → AA G} (hb : LinearIndependent (MvPolynomial κ ℂ) b) (a : AA G) :
    ∃ q : MvPolynomial κ ℂ, q ≠ 0 ∧ ∃ p : Fin r → MvPolynomial κ ℂ, q • a = ∑ i, p i • b i := by
  have h1 : ¬ LinearIndependent (MvPolynomial κ ℂ) (Fin.cons a b : Fin (r + 1) → AA G) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this; omega
  rw [Fintype.not_linearIndependent_iff] at h1
  obtain ⟨g, hg, i, hi⟩ := h1
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ] at hg
  refine ⟨g 0, fun h0 => ?_, fun i => -g i.succ, ?_⟩
  · rw [h0, zero_smul, zero_add] at hg
    have h2 := Fintype.linearIndependent_iff.1 hb _ hg
    refine hi ?_
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
    · rw [h]; exact h0
    · rw [h]; exact h2 j
  · simp only [neg_smul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hg

/-- Lower bound for the rank. -/
lemma rank_lower (hhom : ∀ j, (G j).IsHomogeneous (D j)) (hD : ∀ j, 0 < D j)
    (hz : ∀ x : ι → ℂ, (∀ j, eval x (G j) = 0) → x = 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial κ ℂ) (AA G)))
    [Module.Finite (MvPolynomial κ ℂ) (AA G)] {r : ℕ}
    (hr : r = Module.finrank (MvPolynomial κ ℂ) (AA G))
    {b : Fin r → AA G} (hb : LinearIndependent (MvPolynomial κ ℂ) b) :
    ∃ c, ∀ m, Nat.card (Ex (1 : ι → ℕ) m) ≤ r * Nat.card (Ex D (m + c)) := by
  classical
  obtain ⟨K, hK⟩ := exists_span hhom hD hz
  have := @Fintype.ofFinite (Ex (1 : ι → ℕ) K) (Ex.finite (fun _ => one_pos) _)
  choose q hq0 p hp using fun α : Ex (1 : ι → ℕ) K =>
    exists_denom hr hb (mk (monomial α.1 (1 : ℂ)))
  -- common denominator
  let q₀ := ∏ α, q α
  have hq₀ : q₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun α _ => hq0 α
  let p₀ : Ex (1 : ι → ℕ) K → Fin r → MvPolynomial κ ℂ := fun α i => (∏ α' ∈ Finset.univ.erase α, q α') * p α i
  have hp₀ : ∀ α : Ex (1 : ι → ℕ) K, q₀ • (mk (monomial α.1 (1 : ℂ)) : AA G) =
      ∑ i, p₀ α i • b i := fun α => by
    have h1 : q₀ = (∏ α' ∈ Finset.univ.erase α, q α') * q α :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ α)).symm
    rw [h1, mul_smul, hp α, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
  -- a bound for the weights
  obtain ⟨c, hc⟩ : ∃ c, ∀ α i, ∀ γ ∈ (p₀ α i).support, wt D γ ≤ c := by
    refine ⟨∑ α, ∑ i, ∑ γ ∈ (p₀ α i).support, wt D γ, fun α i γ hγ => ?_⟩
    calc wt D γ ≤ ∑ γ ∈ (p₀ α i).support, wt D γ :=
          Finset.single_le_sum (f := fun γ => wt D γ) (fun _ _ => Nat.zero_le _) hγ
      _ ≤ ∑ i, ∑ γ ∈ (p₀ α i).support, wt D γ :=
          Finset.single_le_sum (f := fun i => ∑ γ ∈ (p₀ α i).support, wt D γ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun α => ∑ i, ∑ γ ∈ (p₀ α i).support, wt D γ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
  refine ⟨c, fun m => ?_⟩
  have := @Fintype.ofFinite (Ex D (m + c)) (Ex.finite hD _)
  have := @Fintype.ofFinite (Ex (1 : ι → ℕ) m) (Ex.finite (fun _ => one_pos) _)
  -- multiplication by the denominator
  have hG0 : (aeval G q₀ : MvPolynomial ι ℂ) ≠ 0 := fun h =>
    hq₀ (hinj (by rw [algebraMap_AA, h, map_zero]; rfl))
  let μ : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := LinearMap.mulLeft ℂ (aeval G q₀)
  have hμ : LinearMap.ker μ = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx =>
    (mul_eq_zero.1 hx).resolve_left hG0
  have h1 : LinearIndependent ℂ fun α : Ex (1 : ι → ℕ) m => μ (monomial α.1 (1 : ℂ)) := by
    have := ((basisMonomials ι ℂ).linearIndependent.comp (fun β : Ex (1 : ι → ℕ) m => β.1)
      Subtype.val_injective).map' μ hμ
    simpa [Function.comp_def, coe_basisMonomials] using this
  let w : Fin r × Ex D (m + c) → MvPolynomial ι ℂ := fun x =>
    aeval G (monomial x.2.1 (1 : ℂ)) * val (b x.1)
  have h3 := linearIndependent_le_span' _ h1 (Set.range w) ?_
  · rw [Cardinal.mk_fintype, Nat.cast_le] at h3
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine (h3.trans (Fintype.card_range_le _)).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin]
  · rintro _ ⟨α, rfl⟩
    have h4 : (monomial α.1 (1 : ℂ) : MvPolynomial ι ℂ) ∈ Sp G D K m :=
      hK m _ (by
        rw [totalDegree_monomial _ one_ne_zero]
        have := α.2; rw [wt_one_eq] at this; exact this)
    -- the denominator maps the span into the span of `w`
    have key : ∀ x ∈ Sp G D K m, μ x ∈ Submodule.span ℂ (Set.range w) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul r x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
      | mem x hx =>
        obtain ⟨α', β, hα', hβ, rfl⟩ := hx
        have h5 := hp₀ ⟨α', hα'⟩
        have h6 : (aeval G q₀ : MvPolynomial ι ℂ) * monomial α' 1 =
            ∑ i, (aeval G (p₀ ⟨α', hα'⟩ i) : MvPolynomial ι ℂ) * val (b i) := h5
        have h7 : μ (monomial α' 1 * aeval G (monomial β (1 : ℂ))) =
            ∑ i, (aeval G (monomial β 1 * p₀ ⟨α', hα'⟩ i) : MvPolynomial ι ℂ) *
              val (b i) := by
          change (aeval G q₀ : MvPolynomial ι ℂ) * (monomial α' 1 * aeval G (monomial β (1 : ℂ))) = _
          rw [← mul_assoc, h6, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul (aeval G) (monomial β (1 : ℂ))]; ring
        rw [h7]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [(p₀ ⟨α', hα'⟩ i).as_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun γ hγ => ?_
        rw [monomial_mul_monomial, one_mul]
        set z := (p₀ ⟨α', hα'⟩ i).coeff γ
        rw [show monomial (β + γ) z = z • monomial (β + γ) (1 : ℂ) by rw [smul_monomial]; simp,
          map_smul, smul_mul_assoc]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, ⟨β + γ, ?_⟩), rfl⟩)
        rw [wt_add]
        have := hc _ i γ hγ
        omega
    exact key _ h4

/-- **The rank is the product of the degrees.** -/
theorem finrank_eq (e : ι ≃ κ) (hhom : ∀ j, (G j).IsHomogeneous (D j)) (hD : ∀ j, 0 < D j)
    (hz : ∀ x : ι → ℂ, (∀ j, eval x (G j) = 0) → x = 0) :
    Module.finrank (MvPolynomial κ ℂ) (AA G) = ∏ j, D j := by
  classical
  have := finite_AA hhom hD hz
  have hinj := injective_AA (G := G) e
  obtain ⟨r, hr⟩ : ∃ r, r = Module.finrank (MvPolynomial κ ℂ) (AA G) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank hr.le
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ i, (val (b i)).totalDegree ≤ m₀ := ⟨_, fun i =>
    Finset.single_le_sum (f := fun i => (val (b i)).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  rw [← hr]
  refine le_antisymm ?_ ?_
  · have h := rank_upper hhom hD hb hm₀
    refine le_of_growth (ι := ι) (c := m₀) fun m => ?_
    calc r * Nat.card (Ex (1 : ι → ℕ) m) ≤ r * ((∏ j, D j) * Nat.card (Ex D m)) := by
          rw [card_congr e]; exact Nat.mul_le_mul_left _ (card_upper hD m)
      _ = (∏ j, D j) * (r * Nat.card (Ex D m)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h m)
  · obtain ⟨c, h⟩ := rank_lower hhom hD hz hinj hr hb
    refine le_of_growth (ι := ι) (c := c + ∑ j, D j) fun m => ?_
    calc (∏ j, D j) * Nat.card (Ex (1 : ι → ℕ) m)
        ≤ (∏ j, D j) * (r * Nat.card (Ex D (m + c))) := Nat.mul_le_mul_left _ (h m)
      _ = r * ((∏ j, D j) * Nat.card (Ex D (m + c))) := by ring
      _ ≤ r * Nat.card (Ex (1 : κ → ℕ) (m + c + ∑ j, D j)) :=
          Nat.mul_le_mul_left _ (card_lower hD _)
      _ = _ := by rw [← card_congr e, add_assoc]

end Bez
