import DW.LimitColumns
import DW.LimitValues

/-! # The coalescing limit: `NodeStatement → LimitStatement` -/

open PowerSeries Finset

namespace DW.Limit

/-- A moment sequence with prescribed first two members. -/
noncomputable def mkF (f0 f1 : ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => f0
  | 1 => f1
  | m + 2 => (1 - 4 * X + X ^ 2) * mkF f0 f1 (m + 1) - X ^ 2 * mkF f0 f1 m

theorem mkF_rec (f0 f1 : ℚ⟦X⟧) : Rec (mkF f0 f1) := fun m => by rw [mkF]

/-- The limit determinant is one for `F 1 = 1`, `F 0 = X^(n-1)`. -/
theorem limDet_mkF (n : ℕ) : limDet n (mkF (X ^ (n - 1)) 1) = 1 := by
  rw [limDet]
  convert Matrix.det_one (n := Fin n) (R := ℚ) using 2
  ext1 r j
  have hr := r.2
  have hj := j.2
  rw [Matrix.of_apply, Matrix.one_apply, limCol, show mkF (X ^ (n - 1)) 1 1 = 1 from rfl,
    show mkF (X ^ (n - 1)) 1 0 = X ^ (n - 1) from rfl]
  split_ifs with h1 h2 h2
  · subst h2
    rw [map_add, mul_one, coeff_X_pow_self, map_sum, sum_eq_zero, add_zero]
    intro l _
    rw [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · have h3 : (r : ℕ) ≠ j := fun h => h2 (Fin.ext h)
    rw [map_add, mul_one, coeff_X_pow, ite_eq_right h3, map_sum, sum_eq_zero, add_zero]
    intro l _
    rw [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · subst h2
    rw [coeff_X_pow, ite_eq_left (by omega)]
  · have h3 : (r : ℕ) ≠ j := fun h => h2 (Fin.ext h)
    rw [coeff_X_pow, ite_eq_right (by omega)]

theorem limit_succ (h : NodeStatement) (n : ℕ) (hn : 1 ≤ n) :
    ∃ c : ℚ, ∀ F, Rec F → L n F (kern n) = c * limDet n F := by
  classical
  obtain ⟨G, hG⟩ := h KK node node_generic
  have ha : Function.Injective (nd KK alpha) := node_generic.inj
  have h0 : ∀ i, nd KK alpha i ≠ 0 := node_generic.ne_zero
  change Spaces (nd KK alpha) G at hG
  set f := algebraMap k0⟦X⟧ KK with hf
  -- the convergent columns
  have hcols : ∃ q : ℕ → Polynomial k0⟦X⟧, ∀ l, l + 1 < n → (q l).natDegree ≤ n - 2 ∧
      ptK (nd KK alpha) (range n) ((Polynomial.X ^ l : Polynomial k0⟦X⟧).map f) ((q l).map f) ∈
        G (range n) ∧
      constantCoeff ((q l).coeff 0) = 0 ∧
      ∀ i, constantCoeff ((q l).coeff (i + 1)) = (Mat (n - 2) i l : k0) := by
    have : ∀ l, ∃ q : Polynomial k0⟦X⟧, l + 1 < n → q.natDegree ≤ n - 2 ∧
      ptK (nd KK alpha) (range n) ((Polynomial.X ^ l : Polynomial k0⟦X⟧).map f) (q.map f) ∈
        G (range n) ∧
      constantCoeff (q.coeff 0) = 0 ∧
      ∀ i, constantCoeff (q.coeff (i + 1)) = (Mat (n - 2) i l : k0) := by
      intro l
      by_cases hl : l + 1 < n
      · obtain ⟨q, hq⟩ := exists_col ha h0 hG (m := n - 2) (T := range n)
          (by rw [card_range]; omega) (j := l) (by omega)
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose q hq using this
    exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := hcols
  let E : ℕ → ℕ → KK × KK := fun l => if l + 1 < n then
    ptK (nd KK alpha) (range n) ((Polynomial.X ^ l : Polynomial k0⟦X⟧).map f) ((q l).map f)
    else oneOn (range n)
  obtain ⟨g, hg, hg1, hdet⟩ := hG.det n hn
  -- the given columns are combinations of these
  have hcomb : ∃ B : Matrix (Fin n) (Fin n) KK, ∀ j : Fin n, g j = ∑ l : Fin n, B l j • E l := by
    have : ∀ j : Fin n, ∃ b : Fin n → KK, g j = ∑ l : Fin n, b l • E l := by
      intro j
      by_cases hj : (j : ℕ) + 1 < n
      swap
      · refine ⟨Pi.single j 1, ?_⟩
        rw [sum_eq_single j]
        · simp only [E, hj, ite_false, Pi.single_eq_same, one_smul]
          rw [← hg1]; congr 1; omega
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · simp
      · have hgj := hg j hj
        obtain ⟨P, Q, hP, -, hv, -⟩ := hG.deg (range n) (by rw [card_range]; omega) _ hgj
        rw [card_range] at hP
        refine ⟨fun l => if (l : ℕ) + 1 < n then P.coeff l else 0, ?_⟩
        have hmem : g j - ∑ l : Fin n, (if (l : ℕ) + 1 < n then P.coeff l else 0) • E l ∈
            G (range n) := by
          refine Submodule.sub_mem _ hgj (Submodule.sum_mem _ fun l _ => ?_)
          by_cases hl : (l : ℕ) + 1 < n
          · simp only [E, hl, ite_true]
            exact Submodule.smul_mem _ _ (hq l hl).2.1
          · simp [hl]
        refine sub_eq_zero.1 (fst_inj ha h0 hG (m := n - 2) (by rw [card_range]; omega) hmem ?_)
        intro i hi
        rw [Pi.sub_apply, Prod.fst_sub, hv i hi, Finset.sum_apply, Prod.fst_sum, sub_eq_zero]
        show P.eval (nd KK alpha i) = _
        rw [Polynomial.eval_eq_sum_range' (show P.natDegree < n by omega),
          ← Fin.sum_univ_eq_sum_range (fun l => P.coeff l * nd KK alpha i ^ l)]
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : (l : ℕ) + 1 < n
        · simp [E, hl, ptK, mem_range.1 hi]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [hl]
    choose b hb using this
    exact ⟨Matrix.of fun l j => b j l, hb⟩
  obtain ⟨B, hB⟩ := hcomb
  let al : Fin n → k0 := fun i => alpha i
  have hal : Function.Injective al := fun i j h => Fin.ext (alpha_inj h)
  -- the determinant of the convergent columns
  have hE : ∀ F, ∃ D : k0⟦X⟧,
      Matrix.det (Matrix.of fun i l : Fin n => phi KK F (alpha i) (E l i)) = f (lead al * D) ∧
      constantCoeff D = algebraMap ℚ k0 (limDet n F) := by
    intro F
    let u : Fin n → Fin n → k0⟦X⟧ := fun l i => if (l : ℕ) + 1 < n then
      ev (al i) (X ^ (l : ℕ) * F 1) + ∑ t ∈ range (n - 2 + 1), (q l).coeff t * ev (al i) (X ^ t * F 0)
      else ev (al i) (F 0)
    let c : Fin n → Fin n → k0⟦X⟧ := fun l r => if (l : ℕ) + 1 < n then
      C (algebraMap ℚ k0 (coeff (r : ℕ) (X ^ (l : ℕ) * F 1))) +
        ∑ t ∈ range (n - 2 + 1), (q l).coeff t * C (algebraMap ℚ k0 (coeff (r : ℕ) (X ^ t * F 0)))
      else C (algebraMap ℚ k0 (coeff (r : ℕ) (F 0)))
    have hgood : ∀ l, Good al (u l) (c l) := by
      intro l
      by_cases hl : (l : ℕ) + 1 < n
      · simp only [u, c, hl, ite_true]
        exact (good_ev al _).add (good_sum _ (fun t i => (q l).coeff t * ev (al i) (X ^ t * F 0))
          (fun t r => (q l).coeff t * C (algebraMap ℚ k0 (coeff (r : ℕ) (X ^ t * F 0))))
          fun t _ => (good_ev al _).smul _)
      · simp only [u, c, hl, ite_false]
        exact good_ev al _
    obtain ⟨D, h1, h2⟩ := det_good hal u c hgood
    refine ⟨D, ?_, ?_⟩
    · rw [← h1, RingHom.map_det]
      congr 1
      ext1 i l
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, phi_apply]
      by_cases hl : (l : ℕ) + 1 < n
      · have hi : (i : ℕ) ∈ range n := mem_range.2 i.2
        simp only [E, u, hl, ite_true, ptK, hi]
        rw [eval_nd, eval_nd, ← map_mul f, ← map_mul f, ← map_add f, Polynomial.eval_pow,
          Polynomial.eval_X, map_mul (ev _), map_pow, ev_X,
          Polynomial.eval_eq_sum_range' (show (q l).natDegree < n - 2 + 1 by
            have := (hq l hl).1; omega), mul_sum]
        congr 2
        · rw [mul_comm]; rfl
        · refine sum_congr rfl fun t _ => ?_
          rw [map_mul (ev _), map_pow, ev_X]
          show _ * (_ * (C (alpha i) * X) ^ t) = _
          ring
      · have hi : (i : ℕ) ∈ range n := mem_range.2 i.2
        simp only [E, u, hl, ite_false, oneOn, hi, ite_true]
        simp [al, hf]
    · rw [h2, limDet, RingHom.map_det]
      congr 1
      ext1 r l
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, limCol, c]
      by_cases hl : (l : ℕ) + 1 < n
      · obtain ⟨-, -, q0, q1⟩ := hq l hl
        simp only [hl, ite_true]
        rw [map_add, map_add, map_add, constantCoeff_C, map_sum, map_sum, map_sum, sum_range_succ',
          map_mul constantCoeff, q0, zero_mul, add_zero]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        rw [map_mul constantCoeff, q1, constantCoeff_C, mul_assoc (C _), coeff_C_mul,
          map_mul (algebraMap ℚ k0), eq_ratCast (algebraMap ℚ k0) (Mat _ _ _)]
      · simp only [hl, ite_false, constantCoeff_C]
  -- comparison at the nodes, with a factor independent of `F`
  have key : ∀ F, Rec F → ∃ D D' : k0⟦X⟧, f D = f D' * B.det ∧
      constantCoeff D = algebraMap ℚ k0 (L n F (kern n)) ∧
      constantCoeff D' = algebraMap ℚ k0 (limDet n F) := by
    intro F hF
    obtain ⟨D, h1, h2⟩ := nodeL_lead (K := KK) (n := n) alpha_inj hF (kern n)
    obtain ⟨D', h1', h2'⟩ := hE F
    refine ⟨D, D', ?_, h2, h2'⟩
    have hk : MvPolynomial.map (algebraMap ℚ KK) (kern n) = kernR KK n := by
      simp [kern, kernR, map_prod]
    have h3 := hdet fun i => phi KK F (alpha i)
    have h4 : (Matrix.of fun i j : Fin n => phi KK F (alpha i) (g j i)) =
        (Matrix.of fun i l : Fin n => phi KK F (alpha i) (E l i)) * B := by
      ext1 i j
      rw [Matrix.of_apply, Matrix.mul_apply, hB j, Finset.sum_apply, map_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Pi.smul_apply, map_smul, smul_eq_mul, mul_comm]; rfl
    rw [h4, Matrix.det_mul, h1'] at h3
    rw [hk] at h1
    have h5 : f (lead al * D') * B.det = f (lead al * D) := h3.trans h1
    rw [map_mul, map_mul, mul_assoc] at h5
    exact (mul_left_cancel₀ (by
      rw [Ne, hf, IsFractionRing.to_map_eq_zero_iff]; exact lead_ne hal) h5).symm
  -- the factor is integral
  obtain ⟨D1, D1', e1, e2, e3⟩ := key _ (mkF_rec (X ^ (n - 1)) 1)
  rw [limDet_mkF, map_one] at e3
  have hu : D1' * D1'⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [e3]; exact one_ne_zero)
  have hBd : B.det = f (D1 * D1'⁻¹) := by
    rw [map_mul, e1, mul_right_comm, ← map_mul, hu, map_one, one_mul]
  have hc : constantCoeff (D1 * D1'⁻¹) =
      algebraMap ℚ k0 (L n (mkF (X ^ (n - 1)) 1) (kern n)) := by
    have := congrArg constantCoeff hu
    rw [map_mul, e3, one_mul, map_one] at this
    rw [map_mul, this, mul_one, e2]
  refine ⟨L n (mkF (X ^ (n - 1)) 1) (kern n), fun F hF => ?_⟩
  obtain ⟨D, D', d1, d2, d3⟩ := key F hF
  rw [hBd, ← map_mul] at d1
  have := congrArg constantCoeff (IsFractionRing.injective k0⟦X⟧ KK d1)
  rw [map_mul, d2, d3, hc, ← map_mul] at this
  rw [(algebraMap ℚ k0).injective this, mul_comm]

end DW.Limit

namespace DW

/-- Letting the nodes tend to zero. -/
theorem limit_of_nodes (h : NodeStatement) : LimitStatement := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨L 0 (fun _ => 0) (kern 0), fun F _ => ?_⟩
    have e : kern 0 = MvPolynomial.basisMonomials (Fin 0 × Bool) ℚ 0 := by
      simp [kern, kernR, MvPolynomial.coe_basisMonomials]
    rw [e]
    simp [L, limDet]
  · exact Limit.limit_succ h n hn

end DW

