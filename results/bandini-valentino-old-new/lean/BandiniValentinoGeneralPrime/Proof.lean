import BandiniValentinoGeneralPrime.Carlitz
import BandiniValentinoGeneralPrime.Hecke

/-!
# Main Proof: General-Prime Contraction, $\infty$-adic Eigenvalue Bounds, and Injectivity of $T_P^2 - P^k I$

Completes Steps 4–8 of the proof and proves the remaining four frozen headline theorems:
- `claimContraction`: $2 N_{e_r}^{\mathrm{tilt}}((T_P^{\mathrm{BV}} c)(e_r)) \le (d(n+2) - (q-1)) + 2 N_{W_2}(c)$.
- `claimEigenvalueBound`: $2 d_\infty(\lambda) \le d(n+2) - (q-1) < d(n+2)$.
- `claimDeVriesEigenvalueBound`: $2 d_\infty(\lambda_{\mathrm{dV}}) \le d n - (q-1) < d n$.
- `claimNoExceptionalSquare`: $(T_P^{\mathrm{BV}})^2 c = P^{n+2} c \implies c = 0$,
  unconditionally settling Bandini–Valentino's general-prime oldform/newform direct-sum conjecture
  for every prime ideal $\mathfrak{p} = (P) \triangleleft \mathbb{F}_q[t]$ of arbitrary degree $d \ge 1$
  via Bandini–Valentino (*J. Number Theory* 237 (2022), Corollary 2.10).
-/

namespace BandiniValentinoGeneralPrime

open scoped Polynomial BigOperators Matrix

section Step4UpTerm

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra (RatFunc F) L]

/-- **Step 4 (UP term bound):** For any $r_1 \in \mathbb{N}$ and $r \in \{r_1, r_1 + 1\}$,
the UP term $P^{n+2-m} \gamma_\infty^{-1} \cdot c(\gamma_\infty e_{r_1})$ satisfies
$2 N_{v_r}(\omega_\infty) + (q - 1) r \le (d(n+2) - (q - 1)) + 2 N_{W_2}(c)$. -/
lemma up_term_bound (ν : InftyDegree F L) {P : F[X]} (hPirr : Irreducible P)
    {n : ℕ} {m : ℤ} (c : GL2ACochain F n m L) (r₁ r : ℕ) (hr : r = r₁ ∨ r = r₁ + 1) :
    let hP := hPirr.ne_zero
    let scale : L := algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m))
    doubledVertexNorm ν m (rayMat r)
        (scale • symAct n m (heckeUp P hP)⁻¹ (c.toFun (heckeUp P hP * rayMat r₁))) +
        ((((Fintype.card F - 1 : ℕ) : ℝ) * (r : ℝ) : ℝ) : WithBot ℝ) ≤
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        doubledW2Norm ν c := by
  intro hP scale
  have hPpos : 1 ≤ P.natDegree := irreducible_natDegree_pos hPirr
  have hPK_ne : algebraMap F[X] (RatFunc F) P ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hP
  obtain ⟨u₁, hu₁, heq₁⟩ := heckeUp_mul_rayMat hP r₁
  obtain ⟨ur, hur, heqr⟩ := heckeUp_mul_rayMat hP r
  have hscale_deg : ν.deg scale =
      (((((n + 2 : ℤ) - m) * (P.natDegree : ℤ) : ℤ) : ℝ) : WithBot ℝ) := by
    dsimp only [scale]
    rw [ν.deg_algebraMap_zpow hPK_ne, RatFunc.intDegree_polynomial]
  have hdet_up_inv : RatFunc.intDegree (heckeUp P hP)⁻¹.det.1 = -(P.natDegree : ℤ) := by
    have hd : (heckeUp P hP).det.1 = algebraMap F[X] (RatFunc F) P := by
      simp [heckeUp, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two_of]
    have hinv : (heckeUp P hP)⁻¹.det.1 = (heckeUp P hP).det.1⁻¹ := by
      simp [Matrix.GeneralLinearGroup.det]
    rw [hinv, hd]
    have hk := degK_inv _ hPK_ne
    rw [degK_of_ne_zero (inv_ne_zero hPK_ne), RatFunc.intDegree_polynomial] at hk
    exact WithBot.coe_injective hk
  have hrew_ray : rayMat r = (heckeUp P hP)⁻¹ * (heckeUp P hP * rayMat r) := by group
  have hnorm_eq : doubledVertexNorm ν m (rayMat r)
        (scale • symAct n m (heckeUp P hP)⁻¹ (c.toFun (heckeUp P hP * rayMat r₁))) =
      (((P.natDegree * (n + 2) : ℤ) : ℝ) : WithBot ℝ) +
        doubledVertexNorm ν m (rayMat (r + P.natDegree)) (c.toFun (rayMat (r₁ + P.natDegree))) := by
    rw [doubledVertexNorm_smul, hscale_deg]
    conv_lhs =>
      arg 2
      rw [hrew_ray, doubledVertexNorm_equivariant, hdet_up_inv, heq₁,
        c.right_iwahori _ _ (isZTimesIwahori_of_isIwahori hu₁), heqr]
    have hdrop_ur : doubledVertexNorm ν m (rayMat (r + P.natDegree) * ur) (c.toFun (rayMat (r₁ + P.natDegree))) =
        doubledVertexNorm ν m (rayMat (r + P.natDegree)) (c.toFun (rayMat (r₁ + P.natDegree))) := by
      have := doubledVertexNorm_mul_scalarGL_gl2OInfty ν m (rayMat (r + P.natDegree)) 1 hur.1
        (c.toFun (rayMat (r₁ + P.natDegree)))
      simpa [scalarGL_one] using this
    rw [hdrop_ur]
    cases hv : doubledVertexNorm ν m (rayMat (r + P.natDegree)) (c.toFun (rayMat (r₁ + P.natDegree))) with
    | bot => simp
    | coe x =>
      simp only [← WithBot.coe_add]
      congr 1
      push_cast
      ring
  rw [hnorm_eq]
  have hbound_w2 :
      doubledVertexNorm ν m (rayMat (r + P.natDegree)) (c.toFun (rayMat (r₁ + P.natDegree))) +
        ((((Fintype.card F - 1 : ℕ) : ℝ) * ((r + P.natDegree : ℕ) : ℝ) : ℝ) : WithBot ℝ) ≤
      doubledW2Norm ν c := by
    have hle := doubledRayEdgeNorm_le_doubledW2Norm ν c (r₁ + P.natDegree)
    rcases hr with rfl | rfl
    · exact le_trans (le_max_left _ _) hle
    · have hadd : r₁ + 1 + P.natDegree = r₁ + P.natDegree + 1 := by omega
      rw [hadd]
      exact le_trans (le_max_right _ _) hle
  have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos
  cases hv : doubledVertexNorm ν m (rayMat (r + P.natDegree)) (c.toFun (rayMat (r₁ + P.natDegree))) with
  | bot => simp
  | coe x =>
    rw [hv] at hbound_w2
    cases hw : doubledW2Norm ν c with
    | bot =>
      rw [hw, ← WithBot.coe_add] at hbound_w2
      exact absurd (le_bot_iff.mp hbound_w2) WithBot.coe_ne_bot
    | coe y =>
      rw [hw, ← WithBot.coe_add] at hbound_w2
      have hxy : x + ((Fintype.card F - 1 : ℕ) : ℝ) * ((r + P.natDegree : ℕ) : ℝ) ≤ y :=
        WithBot.coe_le_coe.mp hbound_w2
      simp only [← WithBot.coe_add]
      apply WithBot.coe_le_coe.mpr
      have hq1_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
        rw [Nat.cast_sub hq_ge]; simp
      have hq1_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_ge
        linarith
      have hPd : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hPpos
      have hprod : ((Fintype.card F : ℝ) - 1) * 1 ≤ ((Fintype.card F : ℝ) - 1) * (P.natDegree : ℝ) :=
        mul_le_mul_of_nonneg_left hPd hq1_nonneg
      rw [hq1_cast] at hxy ⊢
      push_cast at hxy ⊢
      linarith

end Step4UpTerm

section Step5And6CarlitzCoset

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra (RatFunc F) L]

omit [Fintype F] in
/-- Matrix identity: `heckeDown P hP (b + f) = heckeDown P hP b * gl2AToK (gl2AUnip f)`. -/
lemma heckeDown_add_eq_mul_unip {P : F[X]} (hP : P ≠ 0) (b f : F[X]) :
    heckeDown P hP (b + f) = heckeDown P hP b * gl2AToK (gl2AUnip f) := by
  apply Units.ext
  apply Matrix.ext; intro i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [heckeDown, gl2AToK, gl2AUnip, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Action of $\sum_{\deg f \le s} \begin{pmatrix} 1 & -f t^{-r} \\ 0 & 1 \end{pmatrix}$ on
$\tilde{\omega}$ contracts `baseNorm` via Carlitz's Lemma 6.1 whenever $s \le r$. -/
lemma baseNorm_carlitz_unip_sum_le (ν : InftyDegree F L) {n : ℕ} (m : ℤ)
    (r s : ℕ) (hsr : s ≤ r) (ω : Fin (n + 1) → L) :
    let η : Fin (n + 1) → L :=
      ∑ lo : Fin (s + 1) → F,
        symAct n m ((rayMat r)⁻¹ * gl2AToK (gl2AUnip (-polyOfVec lo)) * rayMat r) ω
    baseNorm ν η + baseNorm ν η ≤
      ((-(((Fintype.card F - 1 : ℕ) : ℤ) * ((s * (s + 1) + 2 * (r - s) * (s + 1) : ℕ) : ℤ) : ℤ) : ℝ) : WithBot ℝ) +
        (baseNorm ν ω + baseNorm ν ω) := by
  intro η
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  -- Evaluate η i explicitly using binomial expansion of (X + (-f t^{-r}) Y)^i * Y^{n - i}
  have hη_eval : ∀ i : Fin (n + 1),
      η i = ∑ k ∈ Finset.range ((i : ℕ) + 1),
        algebraMap (RatFunc F) L
          (((Nat.choose (i : ℕ) k : RatFunc F) *
            algebraMap F[X] (RatFunc F) (carlitzSum F s k) *
            ((RatFunc.X : RatFunc F)⁻¹ ^ r) ^ k)) *
          ω ⟨(i : ℕ) - k, by omega⟩ := by
    intro i
    dsimp only [η]
    rw [Finset.sum_apply]
    have hterm : ∀ lo : Fin (s + 1) → F,
        symAct n m ((rayMat r)⁻¹ * gl2AToK (gl2AUnip (-polyOfVec lo)) * rayMat r) ω i =
          ∑ k ∈ Finset.range ((i : ℕ) + 1),
            algebraMap (RatFunc F) L
              ((Nat.choose (i : ℕ) k : RatFunc F) *
                algebraMap F[X] (RatFunc F) ((-polyOfVec lo) ^ k) *
                ((RatFunc.X : RatFunc F)⁻¹ ^ r) ^ k) *
              ω ⟨(i : ℕ) - k, by omega⟩ := by
      intro lo
      set g := (rayMat (F := F) r)⁻¹ * gl2AToK (gl2AUnip (-polyOfVec lo)) * rayMat r
      have hgmat : g.1 = !![1, algebraMap F[X] (RatFunc F) (-polyOfVec lo) * (RatFunc.X : RatFunc F)⁻¹ ^ r; 0, 1] :=
        rayMat_inv_mul_gl2AUnip_mul_rayMat r (-polyOfVec lo)
      have hgdet : g.det.1 = 1 := by
        have h1 : g.1.det = 1 := by rw [hgmat]; simp
        exact h1
      rw [symAct_eq_substMat, hgdet, one_zpow, map_one, one_mul, substMat_monomXY]
      set c_lo : RatFunc F := algebraMap F[X] (RatFunc F) (-polyOfVec lo) * (RatFunc.X : RatFunc F)⁻¹ ^ r
      have hlin0 : matLinForm g.1 0 = MvPolynomial.X 0 + MvPolynomial.C c_lo * MvPolynomial.X 1 := by
        unfold matLinForm; rw [hgmat]; simp [c_lo]
      have hlin1 : matLinForm g.1 1 = MvPolynomial.X 1 := by
        unfold matLinForm; rw [hgmat]; simp
      rw [hlin0, hlin1, add_comm (MvPolynomial.X 0), add_pow, Finset.sum_mul, evalHom_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpoly_eq :
          (MvPolynomial.C c_lo * MvPolynomial.X 1) ^ k * MvPolynomial.X 0 ^ ((i : ℕ) - k) *
              ((Nat.choose (i : ℕ) k : ℕ) : MvPolynomial (Fin 2) (RatFunc F)) *
              MvPolynomial.X 1 ^ (n - (i : ℕ)) =
            MvPolynomial.C ((Nat.choose (i : ℕ) k : RatFunc F) * c_lo ^ k) *
              monomXY F n ⟨(i : ℕ) - k, by omega⟩ := by
        unfold monomXY
        have hexp : k + (n - (i : ℕ)) = n - ((i : ℕ) - k) := by omega
        have hCnat : ((Nat.choose (i : ℕ) k : ℕ) : MvPolynomial (Fin 2) (RatFunc F)) =
            MvPolynomial.C (Nat.choose (i : ℕ) k : RatFunc F) := by simp
        rw [mul_pow, ← map_pow, hCnat, map_mul, ← hexp, pow_add]
        ring
      rw [hpoly_eq, evalHom_C_mul, evalHom_monomXY]
      congr 2
      dsimp only [c_lo]
      rw [mul_pow, map_pow]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum]
    rfl
  -- Now bound each coordinate ν.deg (η i) + ν.deg (η i)
  set shiftR : ℝ := -((((Fintype.card F - 1 : ℕ) : ℤ) *
      ((s * (s + 1) + 2 * (r - s) * (s + 1) : ℕ) : ℤ) : ℤ) : ℝ)
  have hcoord : ∀ i : Fin (n + 1),
      ν.deg (η i) + ν.deg (η i) ≤ (shiftR : WithBot ℝ) + (baseNorm ν ω + baseNorm ν ω) := by
    intro i
    rw [hη_eval i]
    -- Bound each summand k in Finset.range (i + 1)
    have hterm_le : ∀ k ∈ Finset.range ((i : ℕ) + 1),
        ν.deg (algebraMap (RatFunc F) L
            ((Nat.choose (i : ℕ) k : RatFunc F) *
              algebraMap F[X] (RatFunc F) (carlitzSum F s k) *
              ((RatFunc.X : RatFunc F)⁻¹ ^ r) ^ k) *
            ω ⟨(i : ℕ) - k, by omega⟩) ≤
          ((shiftR / 2 : ℝ) : WithBot ℝ) + baseNorm ν ω := by
      intro k _
      by_cases hcs : carlitzSum F s k = 0
      · rw [hcs, map_zero, mul_zero, zero_mul, map_zero, zero_mul, ν.deg_zero]
        exact bot_le
      · by_cases hch : (Nat.choose (i : ℕ) k : RatFunc F) = 0
        · rw [hch, zero_mul, zero_mul, map_zero, zero_mul, ν.deg_zero]
          exact bot_le
        · obtain ⟨_, hle_k, hdeg_cs⟩ := carlitzSum_bound s k hcs
          rw [ν.deg_mul, map_mul, map_mul, ν.deg_mul, ν.deg_mul]
          -- deg(choose i k) = 0 (nonzero constant in F ⊂ RatFunc F)
          have hch_eq : (Nat.choose (i : ℕ) k : RatFunc F) =
              algebraMap F[X] (RatFunc F) (Polynomial.C (Nat.choose (i : ℕ) k : F)) := by
            simp
          have hch_C_ne : Polynomial.C (Nat.choose (i : ℕ) k : F) ≠ 0 := by
            intro h0; apply hch; rw [hch_eq, h0, map_zero]
          have hdeg_ch : ν.deg (algebraMap (RatFunc F) L (Nat.choose (i : ℕ) k : RatFunc F)) = (0 : ℝ) := by
            rw [hch_eq, ν.deg_algebraMap_poly _ hch_C_ne, Polynomial.natDegree_C]; simp
          have hdeg_csk : ν.deg (algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) (carlitzSum F s k))) =
              (((carlitzSum F s k).natDegree : ℝ) : WithBot ℝ) :=
            ν.deg_algebraMap_poly _ hcs
          have hpow_eq : ((RatFunc.X : RatFunc F)⁻¹ ^ r) ^ k = (RatFunc.X : RatFunc F) ^ (-((r * k : ℕ) : ℤ)) := by
            rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg]
          have hdeg_pow : ν.deg (algebraMap (RatFunc F) L (((RatFunc.X : RatFunc F)⁻¹ ^ r) ^ k)) =
              (((-((r * k : ℕ) : ℤ) : ℤ) : ℝ) : WithBot ℝ) := by
            rw [hpow_eq, ν.deg_algebraMap_zpow hX, RatFunc.intDegree_X, mul_one]
          rw [hdeg_ch, hdeg_csk, hdeg_pow, WithBot.coe_zero, zero_add]
          have hω_le := deg_le_baseNorm ν ω ⟨(i : ℕ) - k, by omega⟩
          refine le_trans (add_le_add le_rfl hω_le) ?_
          refine add_le_add ?_ le_rfl
          rw [← WithBot.coe_add]
          apply WithBot.coe_le_coe.mpr
          -- Need: (carlitzSum F s k).natDegree - r * k ≤ shiftR / 2
          -- i.e. 2 * deg(cs) - 2*r*k ≤ - (q-1) * (s*(s+1) + 2*(r-s)*(s+1))
          have hle_k_R : ((s + 1 : ℕ) : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast hle_k
          have hdeg_cs_R : 2 * ((carlitzSum F s k).natDegree : ℝ) +
              ((s * (s + 1) : ℕ) : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ) ≤
              2 * (s : ℝ) * (k : ℝ) := by
            have h' : 2 * (carlitzSum F s k).natDegree + s * (s + 1) * (Fintype.card F - 1) ≤ 2 * s * k := hdeg_cs
            exact_mod_cast h'
          have hrs_R : (0 : ℝ) ≤ (r : ℝ) - (s : ℝ) := by
            have : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
            linarith
          have hmul_rs : ((r : ℝ) - (s : ℝ)) * (((s + 1 : ℕ) : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) ≤
              ((r : ℝ) - (s : ℝ)) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hle_k_R hrs_R
          have hsub_cast : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub hsr
          dsimp only [shiftR]
          push_cast at hmul_rs hdeg_cs_R ⊢
          rw [hsub_cast]
          linarith
    have hsum_le := ν.deg_sum_le (Finset.range ((i : ℕ) + 1)) _ (((shiftR / 2 : ℝ) : WithBot ℝ) + baseNorm ν ω) hterm_le
    have h2 := add_le_add hsum_le hsum_le
    refine le_trans h2 ?_
    cases hb : baseNorm ν ω with
    | bot => simp
    | coe x =>
      simp only [← WithBot.coe_add]
      apply WithBot.coe_le_coe.mpr
      linarith
  -- Upgrade from coordinate bound to baseNorm ν η + baseNorm ν η
  have hhalf : baseNorm ν η ≤ ((shiftR / 2 : ℝ) : WithBot ℝ) + baseNorm ν ω := by
    rw [baseNorm_le_iff]
    intro i
    have hi := hcoord i
    cases hd : ν.deg (η i) with
    | bot => exact bot_le
    | coe x =>
      rw [hd] at hi
      cases hb : baseNorm ν ω with
      | bot =>
        rw [hb, WithBot.add_bot, WithBot.add_bot] at hi
        simp only [← WithBot.coe_add] at hi
        exact absurd (le_bot_iff.mp hi) WithBot.coe_ne_bot
      | coe y =>
        rw [hb] at hi
        simp only [← WithBot.coe_add] at hi
        have hxy : x + x ≤ shiftR + (y + y) := WithBot.coe_le_coe.mp hi
        rw [← WithBot.coe_add]
        exact WithBot.coe_le_coe.mpr (by linarith)
  have h2 := add_le_add hhalf hhalf
  refine le_trans h2 ?_
  cases hb : baseNorm ν ω with
  | bot => simp
  | coe y =>
    simp only [← WithBot.coe_add]
    apply WithBot.coe_le_coe.mpr
    dsimp only [shiftR]
    linarith

/-- **Step 6 (General single-coset bound):** Covers Cases A1, A2, A3, and B (every case except
$r = r_1 = 0$ and $h(\gamma_b v_0) = 0$). -/
lemma coset_sum_bound_general (ν : InftyDegree F L) {P : F[X]} (hPirr : Irreducible P)
    {n : ℕ} {m : ℤ} (c : GL2ACochain F n m L)
    (b : F[X]) (r₁ r : ℕ) (hr : r = r₁ ∨ r = r₁ + 1)
    (γv : GL (Fin 2) F[X]) (r' : ℕ) (lamv : (RatFunc F)ˣ) {uv : GL (Fin 2) (RatFunc F)}
    (huv : IsGL2OInfty uv)
    (hgv : heckeDown P hPirr.ne_zero b * rayMat r = gl2AToK γv * rayMat r' * scalarGL lamv * uv)
    (hnotA4 : ¬ (r = 0 ∧ r₁ = 0 ∧ r' = 0)) :
    let hP := hPirr.ne_zero
    let s := min r₁ (P.natDegree - 1)
    let scale : L := algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m))
    let ω : Fin (n + 1) → L :=
      scale • symAct n m (heckeDown P hP b)⁻¹ (c.toFun (heckeDown P hP b * rayMat r₁))
    let η : Fin (n + 1) → L :=
      ∑ lo : Fin (s + 1) → F, symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo))) ω
    doubledVertexNorm ν m (rayMat r) η +
        ((((Fintype.card F - 1 : ℕ) : ℝ) * (r : ℝ) : ℝ) : WithBot ℝ) ≤
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        doubledW2Norm ν c := by
  intro hP s scale ω η
  have hPpos : 1 ≤ P.natDegree := irreducible_natDegree_pos hPirr
  have hsr : s ≤ r := by
    dsimp only [s]
    rcases hr with rfl | rfl <;> omega
  have hPK_ne : algebraMap F[X] (RatFunc F) P ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hP
  -- 1. Apply Carlitz bound on symAct (rayMat r)⁻¹ η
  have hcarlitz :
      doubledVertexNorm ν m (rayMat r) η ≤
        ((-(((Fintype.card F - 1 : ℕ) : ℤ) * ((s * (s + 1) + 2 * (r - s) * (s + 1) : ℕ) : ℤ) : ℤ) : ℝ) : WithBot ℝ) +
          doubledVertexNorm ν m (rayMat r) ω := by
    unfold doubledVertexNorm
    have hact_η : symAct n m (rayMat (F := F) r)⁻¹ η =
        ∑ lo : Fin (s + 1) → F,
          symAct n m ((rayMat (F := F) r)⁻¹ * gl2AToK (gl2AUnip (-polyOfVec lo)) * rayMat (F := F) r)
            (symAct n m (rayMat (F := F) r)⁻¹ ω) := by
      dsimp only [η]
      rw [symAct_sum]
      refine Finset.sum_congr rfl fun lo _ => ?_
      rw [← symAct_mul, ← symAct_mul]
      congr 1
      group
    rw [hact_η]
    have hb := baseNorm_carlitz_unip_sum_le ν m r s hsr (symAct n m (rayMat (F := F) r)⁻¹ ω)
    refine le_trans (add_le_add le_rfl hb) ?_
    cases hx : baseNorm ν (symAct n m (rayMat (F := F) r)⁻¹ ω) with
    | bot => simp
    | coe x =>
      simp only [← WithBot.coe_add]
      apply WithBot.coe_le_coe.mpr
      linarith
  -- 2. Compute doubledVertexNorm ν m (rayMat r) ω via equivariance
  have hω_norm :
      doubledVertexNorm ν m (rayMat r) ω =
        (((P.natDegree * (n + 2) : ℤ) : ℝ) : WithBot ℝ) +
          doubledVertexNorm ν m (heckeDown P hP b * rayMat r) (c.toFun (heckeDown P hP b * rayMat r₁)) := by
    dsimp only [ω, scale]
    rw [doubledVertexNorm_smul, ν.deg_algebraMap_zpow hPK_ne, RatFunc.intDegree_polynomial]
    have hrew : rayMat r = (heckeDown P hP b)⁻¹ * (heckeDown P hP b * rayMat r) := by group
    have hdet_inv : RatFunc.intDegree (heckeDown P hP b)⁻¹.det.1 = -(P.natDegree : ℤ) := by
      have hd : (heckeDown P hP b).det.1 = algebraMap F[X] (RatFunc F) P := by
        simp [heckeDown, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two_of]
      have hinv : (heckeDown P hP b)⁻¹.det.1 = (heckeDown P hP b).det.1⁻¹ := by
        simp [Matrix.GeneralLinearGroup.det]
      rw [hinv, hd]
      have hk := degK_inv _ hPK_ne
      rw [degK_of_ne_zero (inv_ne_zero hPK_ne), RatFunc.intDegree_polynomial] at hk
      exact WithBot.coe_injective hk
    conv_lhs =>
      arg 2
      rw [hrew, doubledVertexNorm_equivariant, hdet_inv]
    cases hv : doubledVertexNorm ν m (heckeDown P hP b * rayMat r) (c.toFun (heckeDown P hP b * rayMat r₁)) with
    | bot => simp
    | coe x =>
      simp only [← WithBot.coe_add]
      congr 1
      push_cast
      ring
  -- 3. Bound doubledVertexNorm of c at heckeDown b * rayMat r using height r'
  have hc_w2 :
      doubledVertexNorm ν m (heckeDown P hP b * rayMat r) (c.toFun (heckeDown P hP b * rayMat r₁)) +
        ((((Fintype.card F - 1 : ℕ) : ℝ) * (r' : ℝ) : ℝ) : WithBot ℝ) ≤
      doubledW2Norm ν c := by
    rcases hr with rfl | rfl
    · exact doubledVertexNorm_cochain_le_doubledW2Norm ν c (heckeDown P hP b * rayMat r) γv r' lamv huv hgv
    · have hray_succ : rayMat (F := F) (r₁ + 1) = rayMat r₁ * rayMat 1 := by
        apply Units.ext; ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [rayMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      have hgv' : (heckeDown P hP b * rayMat r₁) * rayMat 1 = gl2AToK γv * rayMat r' * scalarGL lamv * uv := by
        rw [mul_assoc, ← hray_succ]; exact hgv
      have hbd := doubledVertexNorm_cochain_target_le_doubledW2Norm ν c
        (heckeDown P hP b * rayMat r₁) γv r' lamv huv hgv'
      rwa [mul_assoc, ← hray_succ] at hbd
  -- 4. Arithmetic key: E(r, s) = r - r' - s(s+1) - 2(r - s)(s+1) ≤ -1!
  have hdrop : (r : ℤ) - (r' : ℤ) ≤ (P.natDegree : ℤ) :=
    height_drop_le hP b r r' γv lamv huv hgv
  have hE_le : (r : ℤ) - (r' : ℤ) - ((s * (s + 1) + 2 * (r - s) * (s + 1) : ℕ) : ℤ) ≤ -1 := by
    by_cases hcase : r₁ ≤ P.natDegree - 1
    · have hs_eq : s = r₁ := min_eq_left hcase
      rw [hs_eq]
      rcases hr with rfl | rfl
      · -- Case A2 / A3: r = r₁
        have hsub0 : r - r = 0 := Nat.sub_self r
        rw [hsub0]
        by_cases hr0 : r = 0
        · subst hr0
          have hr'_pos : 1 ≤ r' := by
            by_contra h0
            exact hnotA4 ⟨rfl, rfl, by omega⟩
          push_cast; omega
        · have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
          push_cast; nlinarith
      · -- Case A1: r = r₁ + 1
        have hsub1 : r₁ + 1 - r₁ = 1 := by omega
        rw [hsub1]
        push_cast; nlinarith
    · -- Case B: r₁ ≥ d, so s = d - 1, s + 1 = d, r - s ≥ 1
      have hs_eq : s = P.natDegree - 1 := min_eq_right (by omega)
      have hs1 : s + 1 = P.natDegree := by omega
      have hrs1 : 1 ≤ r - s := by
        rcases hr with rfl | rfl <;> omega
      have hquad : (P.natDegree : ℤ) + 1 ≤ ((s * (s + 1) + 2 * (r - s) * (s + 1) : ℕ) : ℤ) := by
        have hnat : P.natDegree + 1 ≤ s * (s + 1) + 2 * (r - s) * (s + 1) := by
          rw [hs1]
          have h2 : 2 * P.natDegree ≤ 2 * (r - s) * P.natDegree := by
            have := Nat.mul_le_mul_right P.natDegree (show 2 ≤ 2 * (r - s) by omega)
            linarith
          nlinarith
        exact_mod_cast hnat
      omega
  -- 5. Combine all bounds in WithBot ℝ
  rw [hω_norm] at hcarlitz
  have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos
  refine le_trans (add_le_add hcarlitz le_rfl) ?_
  cases hv : doubledVertexNorm ν m (heckeDown P hP b * rayMat r) (c.toFun (heckeDown P hP b * rayMat r₁)) with
  | bot => simp
  | coe x =>
    rw [hv] at hc_w2
    cases hw : doubledW2Norm ν c with
    | bot =>
      rw [hw, ← WithBot.coe_add] at hc_w2
      exact absurd (le_bot_iff.mp hc_w2) WithBot.coe_ne_bot
    | coe y =>
      rw [hw, ← WithBot.coe_add] at hc_w2
      have hxy : x + ((Fintype.card F - 1 : ℕ) : ℝ) * (r' : ℝ) ≤ y := WithBot.coe_le_coe.mp hc_w2
      simp only [← WithBot.coe_add]
      apply WithBot.coe_le_coe.mpr
      have hq1_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
        rw [Nat.cast_sub hq_ge]; simp
      have hq1_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_ge
        linarith
      have hE_R : (r : ℝ) - (r' : ℝ) - ((s * (s + 1) + 2 * (r - s) * (s + 1) : ℕ) : ℝ) ≤ -1 := by
        exact_mod_cast hE_le
      have hmulE : ((Fintype.card F : ℝ) - 1) *
          ((r : ℝ) - (r' : ℝ) - ((s * (s + 1) + 2 * (r - s) * (s + 1) : ℕ) : ℝ)) ≤
          ((Fintype.card F : ℝ) - 1) * (-1) :=
        mul_le_mul_of_nonneg_left hE_R hq1_nonneg
      push_cast at hmulE hxy ⊢
      rw [hq1_cast] at hxy ⊢
      linarith

end Step5And6CarlitzCoset

section Step7HeightZero

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra (RatFunc F) L]

/-- Evaluation of a polynomial-coefficient linear form at $f \in F$ (as an algebra hom
`(F[X])[f][X, Y] → K[X, Y]`). -/
noncomputable def evalFPolyToK (f : F) :
    Polynomial F[X] →+* RatFunc F :=
  (algebraMap F[X] (RatFunc F)).comp (Polynomial.evalRingHom (Polynomial.C f))

/-- Homomorphism lifting `evalFPolyToK f` to `MvPolynomial (Fin 2) (Polynomial F[X]) → MvPolynomial (Fin 2) (RatFunc F)`. -/
noncomputable def mapEvalF (f : F) :
    MvPolynomial (Fin 2) (Polynomial F[X]) →+* MvPolynomial (Fin 2) (RatFunc F) :=
  MvPolynomial.map (evalFPolyToK f)

omit [Fintype F] in
lemma weighted_mvpoly_mul {W₁ W₂ : ℕ} {P Q : MvPolynomial (Fin 2) (Polynomial F[X])}
    (hP : ∀ d, WeightedDegLe W₁ (P.coeff d)) (hQ : ∀ d, WeightedDegLe W₂ (Q.coeff d)) :
    ∀ d, WeightedDegLe (W₁ + W₂) ((P * Q).coeff d) := by
  intro d
  rw [MvPolynomial.coeff_mul]
  have hsum : ∀ (s : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)))
      (g : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → Polynomial F[X]),
      (∀ x ∈ s, WeightedDegLe (W₁ + W₂) (g x)) → WeightedDegLe (W₁ + W₂) (∑ x ∈ s, g x) := by
    classical
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp [WeightedDegLe.zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))
  exact hsum _ _ fun x _ => (hP x.1).mul (hQ x.2)

omit [Fintype F] in
lemma weighted_mvpoly_pow {W : ℕ} {P : MvPolynomial (Fin 2) (Polynomial F[X])}
    (hP : ∀ d, WeightedDegLe W (P.coeff d)) :
    ∀ k d, WeightedDegLe (k * W) ((P ^ k).coeff d)
  | 0, d => by
    rw [pow_zero, MvPolynomial.coeff_one, zero_mul]
    split_ifs
    · exact WeightedDegLe.C (by intro _; simp)
    · exact WeightedDegLe.zero 0
  | k + 1, d => by
    rw [pow_succ, Nat.succ_mul]
    exact weighted_mvpoly_mul (weighted_mvpoly_pow hP k) hP d

omit [Fintype F] in
/-- Standalone matrix evaluation lemma for Step 7 (abstracting `M : Matrix (Fin 2) (Fin 2) F[X]`
so `ring` never unfolds `let`-bound matrices). -/
private lemma unip_conj_Mpoly_eval (M : Matrix (Fin 2) (Fin 2) F[X]) (c₁ f : F) (a b' : Fin 2) :
    ((gl2AUnip (-Polynomial.C f)).1 * M * (gl2AUnip (Polynomial.C (c₁ * f))).1) a b' =
      (!![Polynomial.C (M 0 0) - Polynomial.C (M 1 0) * Polynomial.X,
          Polynomial.C (M 0 1) + Polynomial.C (Polynomial.C c₁ * M 0 0 - M 1 1) * Polynomial.X -
            Polynomial.C (Polynomial.C c₁ * M 1 0) * Polynomial.X ^ 2;
          Polynomial.C (M 1 0),
          Polynomial.C (M 1 1) + Polynomial.C (Polynomial.C c₁ * M 1 0) * Polynomial.X] a b').eval
        (Polynomial.C f) := by
  have hu1 : (gl2AUnip (-Polynomial.C f)).1 = !![1, -Polynomial.C f; 0, 1] := rfl
  have hu2 : (gl2AUnip (Polynomial.C (c₁ * f))).1 = !![1, Polynomial.C (c₁ * f); 0, 1] := rfl
  rw [hu1, hu2]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b' with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.C_mul,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;> ring

/-- **Step 7 (Final subcase A4: $r = r_1 = 0$ and $h(\gamma_b v_0) = 0$):**
Uses the $H'(f) = U_{-f} H' V_f$ weighted-degree ($2\deg_t + \deg_f \le d$) trick together with
`weighted_eval_sum_deg_le` from `Carlitz.lean`. -/
lemma coset_sum_bound_height_zero (ν : InftyDegree F L) {P : F[X]} (hPirr : Irreducible P)
    {n : ℕ} {m : ℤ} (c : GL2ACochain F n m L)
    (b : F[X])
    (γv : GL (Fin 2) F[X]) (lamv : (RatFunc F)ˣ) {uv : GL (Fin 2) (RatFunc F)}
    (huv : IsGL2OInfty uv)
    (hgv : heckeDown P hPirr.ne_zero b * rayMat 0 = gl2AToK γv * rayMat 0 * scalarGL lamv * uv) :
    let hP := hPirr.ne_zero
    let scale : L := algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m))
    let ω : Fin (n + 1) → L :=
      scale • symAct n m (heckeDown P hP b)⁻¹ (c.toFun (heckeDown P hP b * rayMat 0))
    let η : Fin (n + 1) → L :=
      ∑ lo : Fin 1 → F, symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo))) ω
    doubledVertexNorm ν m (rayMat 0) η ≤
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        doubledW2Norm ν c := by
  intro hP scale ω η
  have hPpos : 1 ≤ P.natDegree := irreducible_natDegree_pos hPirr
  have hray0 : rayMat (F := F) 0 = 1 := by
    apply Units.ext; ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [rayMat]
  rw [hray0, mul_one, mul_one] at hgv
  -- 1. Apply serre_edge_reduction to heckeDown P hP b; since height = 0, it MUST be γ * rayMat 0 * (lam * u) with IsIwahori u!
  obtain ⟨γ, r2, h_iw, hh_iw, hcase⟩ := serre_edge_reduction (heckeDown P hP b)
  rcases hh_iw with ⟨lam, u, hu, rfl⟩
  have hgb_eq : heckeDown P hP b = gl2AToK γ * scalarGL lam * u := by
    rcases hcase with h1 | h1
    · -- r2 = 0 by rayMat_height_unique
      have hrel : rayMat (F := F) 0 =
          gl2AToK (γv⁻¹ * γ) * rayMat r2 * scalarGL (lam * lamv⁻¹) * (u * uv⁻¹) := by
        have hsame : gl2AToK γv * scalarGL lamv * uv = gl2AToK γ * rayMat r2 * (scalarGL lam * u) :=
          hgv.symm.trans h1
        rw [map_mul, map_inv, scalarGL_mul, hray0]
        have h3 : (1 : GL (Fin 2) (RatFunc F)) =
            (gl2AToK γv)⁻¹ * (gl2AToK γ * rayMat r2 * (scalarGL lam * u)) * uv⁻¹ * scalarGL lamv⁻¹ := by
          rw [← scalarGL_inv, ← hsame]; group
        rw [h3]
        calc (gl2AToK γv)⁻¹ * (gl2AToK γ * rayMat r2 * (scalarGL lam * u)) * uv⁻¹ * scalarGL lamv⁻¹
            = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat r2 * scalarGL lam * (u * uv⁻¹ * scalarGL lamv⁻¹) := by group
          _ = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat r2 * scalarGL lam * (scalarGL lamv⁻¹ * (u * uv⁻¹)) := by
                rw [← scalarGL_mul_comm lamv⁻¹ (u * uv⁻¹)]
          _ = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat r2 * (scalarGL lam * scalarGL lamv⁻¹) * (u * uv⁻¹) := by group
      have hr2_0 : 0 = r2 := rayMat_height_unique (γv⁻¹ * γ) (lam * lamv⁻¹)
        (isGL2OInfty_mul hu.1 (isGL2OInfty_inv huv)) hrel
      rw [← hr2_0, hray0, mul_one] at h1
      rw [h1]; group
    · -- Impossible: flipMat gives height r2 + 1 ≠ 0!
      exfalso
      have hflip_eq : rayMat (F := F) r2 * flipMat = rayMat (r2 + 1) * gl2AToK gl2ASwap := by
        apply Units.ext; ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [rayMat, flipMat, gl2AToK, gl2ASwap, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      have hswap_gl2O : IsGL2OInfty (gl2AToK (gl2ASwap (F := F))) := by
        refine ⟨fun i j => ?_, ?_⟩
        · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp [gl2AToK, gl2ASwap, isOInfty_one, isOInfty_zero]
        · rw [degK_of_ne_zero (gl2AToK (gl2ASwap (F := F))).det.ne_zero, gl2AToK_det_intDegree]
      have hrel : rayMat (F := F) 0 =
          gl2AToK (γv⁻¹ * γ) * rayMat (r2 + 1) * scalarGL (lam * lamv⁻¹) * (gl2AToK gl2ASwap * u * uv⁻¹) := by
        have hsame : gl2AToK γv * scalarGL lamv * uv = gl2AToK γ * rayMat r2 * flipMat * (scalarGL lam * u) :=
          hgv.symm.trans h1
        rw [mul_assoc (gl2AToK γ), hflip_eq] at hsame
        rw [map_mul, map_inv, scalarGL_mul, hray0]
        have h3 : (1 : GL (Fin 2) (RatFunc F)) =
            (gl2AToK γv)⁻¹ * (gl2AToK γ * (rayMat (r2 + 1) * gl2AToK gl2ASwap) * (scalarGL lam * u)) *
              uv⁻¹ * scalarGL lamv⁻¹ := by
          rw [← scalarGL_inv, ← hsame]; group
        rw [h3]
        calc (gl2AToK γv)⁻¹ * (gl2AToK γ * (rayMat (r2 + 1) * gl2AToK gl2ASwap) * (scalarGL lam * u)) *
                uv⁻¹ * scalarGL lamv⁻¹
            = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat (r2 + 1) * (gl2AToK gl2ASwap * scalarGL lam) *
                (u * uv⁻¹ * scalarGL lamv⁻¹) := by group
          _ = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat (r2 + 1) * (scalarGL lam * gl2AToK gl2ASwap) *
                (scalarGL lamv⁻¹ * (u * uv⁻¹)) := by
                rw [← scalarGL_mul_comm lam (gl2AToK gl2ASwap), ← scalarGL_mul_comm lamv⁻¹ (u * uv⁻¹)]
          _ = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat (r2 + 1) * scalarGL lam *
                (gl2AToK gl2ASwap * scalarGL lamv⁻¹) * (u * uv⁻¹) := by group
          _ = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat (r2 + 1) * scalarGL lam *
                (scalarGL lamv⁻¹ * gl2AToK gl2ASwap) * (u * uv⁻¹) := by
                rw [← scalarGL_mul_comm lamv⁻¹ (gl2AToK gl2ASwap)]
          _ = (gl2AToK γv)⁻¹ * gl2AToK γ * rayMat (r2 + 1) * (scalarGL lam * scalarGL lamv⁻¹) *
                (gl2AToK gl2ASwap * u * uv⁻¹) := by group
      have h0eq : 0 = r2 + 1 := rayMat_height_unique (γv⁻¹ * γ) (lam * lamv⁻¹)
        (isGL2OInfty_mul (isGL2OInfty_mul hswap_gl2O hu.1) (isGL2OInfty_inv huv)) hrel
      omega
  -- 2. Define H = adj(gamma_b) * γ ∈ M_2(F[X]) and deduce d = 2e and degree pattern of H
  let adj_gb : Matrix (Fin 2) (Fin 2) F[X] := !![P, -b; 0, 1]
  let H : Matrix (Fin 2) (Fin 2) F[X] := adj_gb * γ.1
  have hPK_ne : algebraMap F[X] (RatFunc F) P ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hP
  have hgb_inv_mat : (heckeDown P hP b)⁻¹.1 =
      (algebraMap F[X] (RatFunc F) P)⁻¹ • adj_gb.map (algebraMap F[X] (RatFunc F)) := by
    have hmul : (heckeDown P hP b).1 *
        ((algebraMap F[X] (RatFunc F) P)⁻¹ • adj_gb.map (algebraMap F[X] (RatFunc F))) = 1 := by
      have hD_val : (heckeDown P hP b).1 =
          !![1, algebraMap F[X] (RatFunc F) b; 0, algebraMap F[X] (RatFunc F) P] := rfl
      rw [hD_val]
      apply Matrix.ext; intro i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [adj_gb, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hPK_ne,
          inv_mul_cancel₀ hPK_ne]
      ring
    have h2 : (heckeDown P hP b)⁻¹.1 * ((heckeDown P hP b).1 *
        ((algebraMap F[X] (RatFunc F) P)⁻¹ • adj_gb.map (algebraMap F[X] (RatFunc F)))) =
        (heckeDown P hP b)⁻¹.1 := by
      rw [hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc] at h2
    have h3 : (heckeDown P hP b)⁻¹.1 * (heckeDown P hP b).1 = 1 := by
      change ((heckeDown P hP b)⁻¹ * heckeDown P hP b).1 = 1; rw [inv_mul_cancel]; rfl
    rw [h3, Matrix.one_mul] at h2
    exact h2.symm
  have hH_rel : ∀ i j : Fin 2,
      algebraMap F[X] (RatFunc F) (H i j) =
        (algebraMap F[X] (RatFunc F) P * lam.1⁻¹) * u⁻¹.1 i j := by
    have hmat_eq : (heckeDown P hP b)⁻¹ * gl2AToK γ = scalarGL lam⁻¹ * u⁻¹ := by
      have h1 : (heckeDown P hP b)⁻¹ * gl2AToK γ = (scalarGL lam * u)⁻¹ := by
        rw [hgb_eq]; group
      rw [h1, mul_inv_rev, scalarGL_inv, ← scalarGL_mul_comm]
    intro i j
    have h1 := congrArg (fun M : GL (Fin 2) (RatFunc F) => M.1 i j) hmat_eq
    change ((heckeDown P hP b)⁻¹.1 * (gl2AToK γ).1) i j = ((scalarGL lam⁻¹).1 * u⁻¹.1) i j at h1
    rw [hgb_inv_mat] at h1
    have h2 : ((algebraMap F[X] (RatFunc F) P)⁻¹ • adj_gb.map (algebraMap F[X] (RatFunc F)) *
        (gl2AToK γ).1) i j =
        (algebraMap F[X] (RatFunc F) P)⁻¹ * algebraMap F[X] (RatFunc F) (H i j) := by
      have hγ : ∀ a c : Fin 2, (gl2AToK γ).1 a c = algebraMap F[X] (RatFunc F) (γ.1 a c) := fun _ _ => rfl
      simp only [Matrix.smul_apply, smul_eq_mul, H, Matrix.mul_apply,
        map_sum, map_mul, Matrix.map_apply, hγ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h3 : ((scalarGL lam⁻¹).1 * u⁻¹.1) i j = lam.1⁻¹ * u⁻¹.1 i j := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h2, h3] at h1
    have h4 := congrArg (fun z => algebraMap F[X] (RatFunc F) P * z) h1
    rw [mul_inv_cancel_left₀ hPK_ne, ← mul_assoc] at h4
    exact h4
  -- Deduce e := deg(P * lam⁻¹), d = 2*e, and exact degrees of H entries
  have huinv_iw : IsIwahori u⁻¹ := isIwahori_inv hu
  set Plam : RatFunc F := algebraMap F[X] (RatFunc F) P * lam.1⁻¹
  have hPlam_ne : Plam ≠ 0 := mul_ne_zero hPK_ne (inv_ne_zero lam.ne_zero)
  have hH_det_deg : RatFunc.intDegree (algebraMap F[X] (RatFunc F) H.det) = (P.natDegree : ℤ) := by
    have hHdet : H.det = P * γ.det.1 := by
      dsimp only [H, adj_gb]
      rw [Matrix.det_mul, Matrix.det_fin_two_of]
      simp [Matrix.GeneralLinearGroup.det]
    have hγdeg0 : γ.det.1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit γ.det.isUnit
    rw [hHdet, RatFunc.intDegree_polynomial, Polynomial.natDegree_mul hP γ.det.ne_zero, hγdeg0, add_zero]
  have hH_det_Plam : RatFunc.intDegree (algebraMap F[X] (RatFunc F) H.det) = 2 * RatFunc.intDegree Plam := by
    have hdet_eq : algebraMap F[X] (RatFunc F) H.det = Plam ^ 2 * u⁻¹.det.1 := by
      have huinv_det : u⁻¹.det.1 = u⁻¹.1 0 0 * u⁻¹.1 1 1 - u⁻¹.1 0 1 * u⁻¹.1 1 0 := Matrix.det_fin_two u⁻¹.1
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul,
        hH_rel 0 0, hH_rel 1 1, hH_rel 0 1, hH_rel 1 0, huinv_det]
      dsimp only [Plam]; ring
    have huinv_det0 : RatFunc.intDegree u⁻¹.det.1 = 0 := by
      have := huinv_iw.1.2
      rw [degK_of_ne_zero u⁻¹.det.ne_zero] at this
      exact WithBot.coe_injective this
    rw [hdet_eq, RatFunc.intDegree_mul (pow_ne_zero 2 hPlam_ne) u⁻¹.det.ne_zero, huinv_det0, add_zero,
      pow_two, RatFunc.intDegree_mul hPlam_ne hPlam_ne]
    ring
  have hPlam_pos : 1 ≤ RatFunc.intDegree Plam := by omega
  set e : ℕ := (RatFunc.intDegree Plam).toNat
  have he_int : (e : ℤ) = RatFunc.intDegree Plam := Int.toNat_of_nonneg (by omega)
  have hd_eq : P.natDegree = 2 * e := by omega
  have he_pos : 1 ≤ e := by omega
  -- Since u⁻¹ ∈ Iwahori, degK(u⁻¹ 1 0) ≤ -1 and degK(det u⁻¹) = 0 force degK(u⁻¹ 0 0) = 0 and degK(u⁻¹ 1 1) = 0!
  have huinv_diag0 : degK (u⁻¹.1 0 0) = (0 : ℤ) ∧ degK (u⁻¹.1 1 1) = (0 : ℤ) := by
    have h00_le : degK (u⁻¹.1 0 0) ≤ (0 : ℤ) := huinv_iw.1.1 0 0
    have h11_le : degK (u⁻¹.1 1 1) ≤ (0 : ℤ) := huinv_iw.1.1 1 1
    have hprod_ge : ((0 : ℤ) : WithBot ℤ) ≤ degK (u⁻¹.1 0 0) + degK (u⁻¹.1 1 1) := by
      have hdet0 : degK (u⁻¹.1 0 0 * u⁻¹.1 1 1 - u⁻¹.1 0 1 * u⁻¹.1 1 0) = (0 : ℤ) := by
        rw [← Matrix.det_fin_two]; exact huinv_iw.1.2
      have hsub := degK_sub_le (u⁻¹.1 0 0 * u⁻¹.1 1 1) (u⁻¹.1 0 1 * u⁻¹.1 1 0)
      rw [hdet0, degK_mul, degK_mul] at hsub
      have h01_10 : degK (u⁻¹.1 0 1) + degK (u⁻¹.1 1 0) ≤ (-1 : ℤ) :=
        (add_le_add (huinv_iw.1.1 0 1) huinv_iw.2).trans (by simp)
      rcases max_choice (degK (u⁻¹.1 0 0) + degK (u⁻¹.1 1 1)) (degK (u⁻¹.1 0 1) + degK (u⁻¹.1 1 0)) with hm | hm
      · rwa [hm] at hsub
      · rw [hm] at hsub
        have hbad : ((0 : ℤ) : WithBot ℤ) ≤ ((-1 : ℤ) : WithBot ℤ) := le_trans hsub h01_10
        exact absurd (WithBot.coe_le_coe.mp hbad) (by omega)
    constructor
    · apply le_antisymm h00_le
      cases h0 : degK (u⁻¹.1 0 0) with
      | bot => rw [h0, WithBot.bot_add] at hprod_ge; exact absurd (le_bot_iff.mp hprod_ge) WithBot.coe_ne_bot
      | coe a =>
        cases h1 : degK (u⁻¹.1 1 1) with
        | bot => rw [h1, WithBot.add_bot] at hprod_ge; exact absurd (le_bot_iff.mp hprod_ge) WithBot.coe_ne_bot
        | coe b =>
          rw [h0, h1, ← WithBot.coe_add] at hprod_ge
          rw [h1] at h11_le
          have ha : 0 ≤ a + b := WithBot.coe_le_coe.mp hprod_ge
          have hb : b ≤ 0 := WithBot.coe_le_coe.mp h11_le
          exact WithBot.coe_le_coe.mpr (by omega)
    · apply le_antisymm h11_le
      cases h0 : degK (u⁻¹.1 0 0) with
      | bot => rw [h0, WithBot.bot_add] at hprod_ge; exact absurd (le_bot_iff.mp hprod_ge) WithBot.coe_ne_bot
      | coe a =>
        cases h1 : degK (u⁻¹.1 1 1) with
        | bot => rw [h1, WithBot.add_bot] at hprod_ge; exact absurd (le_bot_iff.mp hprod_ge) WithBot.coe_ne_bot
        | coe b =>
          rw [h0, h1, ← WithBot.coe_add] at hprod_ge
          rw [h0] at h00_le
          have ha : 0 ≤ a + b := WithBot.coe_le_coe.mp hprod_ge
          have ha0 : a ≤ 0 := WithBot.coe_le_coe.mp h00_le
          exact WithBot.coe_le_coe.mpr (by omega)
  -- Translate to polynomial degrees of H
  have hH_deg_eq : ∀ (i j : Fin 2), degK (u⁻¹.1 i j) = (0 : ℤ) → H i j ≠ 0 ∧ (H i j).natDegree = e := by
    intro i j hij
    have hdegK : degK (algebraMap F[X] (RatFunc F) (H i j)) = (e : ℤ) := by
      rw [hH_rel i j, degK_mul, degK_of_ne_zero hPlam_ne, hij, ← he_int]
      simp
    have hne : H i j ≠ 0 := by
      intro h0; rw [h0, map_zero, degK_zero] at hdegK
      exact absurd hdegK.symm WithBot.coe_ne_bot
    rw [degK_algebraMap_poly_of_ne_zero hne] at hdegK
    exact ⟨hne, by have := WithBot.coe_injective hdegK; omega⟩
  have hH_deg_le : ∀ (i j : Fin 2) (k : ℤ), degK (u⁻¹.1 i j) ≤ k →
      H i j = 0 ∨ ((H i j).natDegree : ℤ) ≤ (e : ℤ) + k := by
    intro i j k hij
    by_cases h0 : H i j = 0
    · exact Or.inl h0
    · right
      have h1 : degK (algebraMap F[X] (RatFunc F) (H i j)) ≤ ((e : ℤ) + k : ℤ) := by
        rw [hH_rel i j, degK_mul, degK_of_ne_zero hPlam_ne, ← he_int, WithBot.coe_add]
        exact add_le_add le_rfl hij
      rw [degK_algebraMap_poly_of_ne_zero h0] at h1
      exact WithBot.coe_le_coe.mp h1
  obtain ⟨hH00_ne, hH00_deg⟩ := hH_deg_eq 0 0 huinv_diag0.1
  obtain ⟨hH11_ne, hH11_deg⟩ := hH_deg_eq 1 1 huinv_diag0.2
  have hH10_le : H 1 0 = 0 ∨ (H 1 0).natDegree ≤ e - 1 := by
    rcases hH_deg_le 1 0 (-1) huinv_iw.2 with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (by omega)
  have hH01_le : (H 0 1).natDegree ≤ e := by
    rcases hH_deg_le 0 1 0 (huinv_iw.1.1 0 1) with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · omega
  -- 3. Normalize H' := H * U_0 so deg(H' 0 1) ≤ e - 1
  have hlc00_ne : (H 0 0).coeff e ≠ 0 := by
    rw [← hH00_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hH00_ne
  let c₀ : F := -((H 0 1).coeff e / (H 0 0).coeff e)
  let U₀ : GL (Fin 2) F[X] := gl2AUnip (Polynomial.C c₀)
  let γ' : GL (Fin 2) F[X] := γ * U₀
  let H' : Matrix (Fin 2) (Fin 2) F[X] := H * U₀.1
  have hH'00 : H' 0 0 = H 0 0 := by simp [H', U₀, gl2AUnip, Matrix.mul_apply, Fin.sum_univ_two]
  have hH'10 : H' 1 0 = H 1 0 := by simp [H', U₀, gl2AUnip, Matrix.mul_apply, Fin.sum_univ_two]
  have hH'01 : H' 0 1 = H 0 1 + Polynomial.C c₀ * H 0 0 := by
    simp only [H', U₀, gl2AUnip, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; ring
  have hH'11 : H' 1 1 = H 1 1 + Polynomial.C c₀ * H 1 0 := by
    simp only [H', U₀, gl2AUnip, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; ring
  have hH'01_le : H' 0 1 = 0 ∨ (H' 0 1).natDegree ≤ e - 1 := by
    by_cases h0 : H' 0 1 = 0
    · exact Or.inl h0
    · right
      have hle_e : (H' 0 1).natDegree ≤ e := by
        rw [hH'01]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hH01_le ?_)
        exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add, hH00_deg])
      have hcoeff_e : (H' 0 1).coeff e = 0 := by
        rw [hH'01, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        dsimp only [c₀]
        field_simp [hlc00_ne]; ring
      have hne_e : (H' 0 1).natDegree ≠ e := by
        intro heq
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff_e)
      omega
  have hH'11_deg : (H' 1 1).natDegree = e := by
    rw [hH'11]
    have hlt : (Polynomial.C c₀ * H 1 0).natDegree < (H 1 1).natDegree := by
      rw [hH11_deg]
      rcases hH10_le with h0 | hle
      · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
      · have := Polynomial.natDegree_mul_le (p := Polynomial.C c₀) (q := H 1 0)
        rw [Polynomial.natDegree_C, zero_add] at this
        omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hH11_deg]
  have hH'00_deg : (H' 0 0).natDegree = e := by rw [hH'00, hH00_deg]
  have hH'10_le : H' 1 0 = 0 ∨ (H' 1 0).natDegree ≤ e - 1 := by rw [hH'10]; exact hH10_le
  -- 4. Choose c₁ = lc_e(H' 1 1) / lc_e(H' 0 0) so deg(c₁ * H' 0 0 - H' 1 1) ≤ e - 1!
  have hlc'00_ne : (H' 0 0).coeff e ≠ 0 := by rw [hH'00]; exact hlc00_ne
  let c₁ : F := (H' 1 1).coeff e / (H' 0 0).coeff e
  have hdiff_le : Polynomial.C c₁ * H' 0 0 - H' 1 1 = 0 ∨
      (Polynomial.C c₁ * H' 0 0 - H' 1 1).natDegree ≤ e - 1 := by
    by_cases h0 : Polynomial.C c₁ * H' 0 0 - H' 1 1 = 0
    · exact Or.inl h0
    · right
      have hle_e : (Polynomial.C c₁ * H' 0 0 - H' 1 1).natDegree ≤ e := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by rw [hH'11_deg]))
        exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add, hH'00_deg])
      have hce : (Polynomial.C c₁ * H' 0 0 - H' 1 1).coeff e = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        dsimp only [c₁]; field_simp [hlc'00_ne]; ring
      have hne_e : (Polynomial.C c₁ * H' 0 0 - H' 1 1).natDegree ≠ e := by
        intro heq
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 (by rw [Polynomial.leadingCoeff, heq]; exact hce)
      omega
  -- 5. Rewrite η as a sum over f : F using V_f = gl2AUnip (C (c₁ * f)) fixing c(rayMat 0)!
  have hU0_fix : c.toFun (heckeDown P hP b * rayMat 0) = symAct n m (gl2AToK γ') (c.toFun (rayMat 0)) := by
    have hU0_iw : IsIwahori (gl2AToK U₀) := by
      have := isIwahori_rayMat_conj_unip (r := 0) (f := Polynomial.C c₀) (Or.inr (by simp [Polynomial.natDegree_C]))
      simpa [hray0] using this
    have hgb' : heckeDown P hP b = gl2AToK γ' * (scalarGL lam * ((gl2AToK U₀)⁻¹ * u)) := by
      dsimp only [γ']; rw [hgb_eq, map_mul]
      calc gl2AToK γ * scalarGL lam * u
          = gl2AToK γ * (scalarGL lam * gl2AToK U₀) * ((gl2AToK U₀)⁻¹ * u) := by group
        _ = gl2AToK γ * (gl2AToK U₀ * scalarGL lam) * ((gl2AToK U₀)⁻¹ * u) := by
              rw [scalarGL_mul_comm lam (gl2AToK U₀)]
        _ = gl2AToK γ * gl2AToK U₀ * (scalarGL lam * ((gl2AToK U₀)⁻¹ * u)) := by group
    rw [hray0, mul_one, hgb', c.right_iwahori _ _ ⟨lam, (gl2AToK U₀)⁻¹ * u, isIwahori_mul (isIwahori_inv hU0_iw) hu, rfl⟩]
    have := c.left_gamma γ' 1
    simpa [hray0] using this
  have hVf_fix : ∀ f : F, symAct n m (gl2AToK (gl2AUnip (Polynomial.C (c₁ * f)))) (c.toFun (rayMat 0)) =
      c.toFun (rayMat 0) := by
    intro f
    have hVf_iw : IsIwahori (gl2AToK (gl2AUnip (Polynomial.C (c₁ * f)))) := by
      have := isIwahori_rayMat_conj_unip (r := 0) (f := Polynomial.C (c₁ * f))
        (Or.inr (by rw [Polynomial.natDegree_C]))
      simpa [hray0] using this
    have h1 := c.left_gamma (gl2AUnip (Polynomial.C (c₁ * f))) (rayMat 0)
    rw [hray0, mul_one] at h1
    have h2 := c.right_iwahori 1 _ (isZTimesIwahori_of_isIwahori hVf_iw)
    rw [one_mul] at h2
    rw [← hray0] at h2
    rw [hray0, ← h1, h2, hray0]
  -- Build polynomial matrix Mpoly in (F[X])[f] with WeightedDegLe d entries
  let Mpoly : Matrix (Fin 2) (Fin 2) (Polynomial F[X]) :=
    !![Polynomial.C (H' 0 0) - Polynomial.C (H' 1 0) * Polynomial.X,
       Polynomial.C (H' 0 1) + Polynomial.C (Polynomial.C c₁ * H' 0 0 - H' 1 1) * Polynomial.X -
         Polynomial.C (Polynomial.C c₁ * H' 1 0) * Polynomial.X ^ 2;
       Polynomial.C (H' 1 0),
       Polynomial.C (H' 1 1) + Polynomial.C (Polynomial.C c₁ * H' 1 0) * Polynomial.X]
  have hMpoly_wt : ∀ a b : Fin 2, WeightedDegLe P.natDegree (Mpoly a b) := by
    intro a b
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      dsimp only [Mpoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · -- (0,0): C(H' 0 0) - C(H' 1 0) * X
      refine (WeightedDegLe.C (fun _ => by rw [hH'00_deg, hd_eq])).sub ?_
      simpa [pow_one] using WeightedDegLe.C_mul_X_pow (k := 1) (W := P.natDegree) (p := H' 1 0)
        (fun hne => by rcases hH'10_le with h0 | hle; exact absurd h0 hne; omega)
    · -- (0,1): C(H' 0 1) + C(C c₁ * H' 0 0 - H' 1 1) * X - C(C c₁ * H' 1 0) * X^2
      refine ((WeightedDegLe.C (fun hne => by rcases hH'01_le with h0 | hle; exact absurd h0 hne; omega)).add ?_).sub ?_
      · simpa [pow_one] using WeightedDegLe.C_mul_X_pow (k := 1) (W := P.natDegree)
          (p := Polynomial.C c₁ * H' 0 0 - H' 1 1)
          (fun hne => by rcases hdiff_le with h0 | hle; exact absurd h0 hne; omega)
      · exact WeightedDegLe.C_mul_X_pow (k := 2) (W := P.natDegree) (p := Polynomial.C c₁ * H' 1 0)
          (fun hne => by
            have h10ne : H' 1 0 ≠ 0 := right_ne_zero_of_mul hne
            rcases hH'10_le with h0 | hle
            · exact absurd h0 h10ne
            · have hmul := Polynomial.natDegree_mul_le (p := Polynomial.C c₁) (q := H' 1 0)
              rw [Polynomial.natDegree_C, zero_add] at hmul
              omega)
    · -- (1,0): C(H' 1 0)
      exact WeightedDegLe.C (fun hne => by rcases hH'10_le with h0 | hle; exact absurd h0 hne; omega)
    · -- (1,1): C(H' 1 1) + C(C c₁ * H' 1 0) * X
      refine (WeightedDegLe.C (fun _ => by rw [hH'11_deg, hd_eq])).add ?_
      simpa [pow_one] using WeightedDegLe.C_mul_X_pow (k := 1) (W := P.natDegree) (p := Polynomial.C c₁ * H' 1 0)
        (fun hne => by
          have h10ne : H' 1 0 ≠ 0 := right_ne_zero_of_mul hne
          rcases hH'10_le with h0 | hle
          · exact absurd h0 h10ne
          · have hmul := Polynomial.natDegree_mul_le (p := Polynomial.C c₁) (q := H' 1 0)
            rw [Polynomial.natDegree_C, zero_add] at hmul
            omega)
  -- Express η i in terms of Mpoly evaluated at f : F and summed over F!
  let linP (r : Fin 2) : MvPolynomial (Fin 2) (Polynomial F[X]) :=
    MvPolynomial.C (Mpoly r 0) * MvPolynomial.X 0 + MvPolynomial.C (Mpoly r 1) * MvPolynomial.X 1
  have hlinP_wt : ∀ r : Fin 2, ∀ d, WeightedDegLe P.natDegree ((linP r).coeff d) := by
    intro r d
    dsimp only [linP]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    refine WeightedDegLe.add ?_ ?_
    · split_ifs
      · simpa using hMpoly_wt r 0
      · simp [WeightedDegLe.zero]
    · split_ifs
      · simpa using hMpoly_wt r 1
      · simp [WeightedDegLe.zero]
  have hη_formula : ∀ i : Fin (n + 1),
      η i = algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) γ'.det.1) ^ ((1 : ℤ) - m) *
          algebraMap F[X] (RatFunc F) P) *
        ∑ j : Fin (n + 1),
          algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F)
            (∑ f : F, (((linP 0) ^ (i : ℕ) * (linP 1) ^ (n - (i : ℕ))).coeff (monomExp n j)).eval (Polynomial.C f))) *
            c.toFun (rayMat 0) j := by
    intro i
    dsimp only [η, ω]
    rw [Finset.sum_apply]
    -- Reindex Fin 1 → F by F
    have hreidx : (∑ lo : Fin 1 → F, symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
        (scale • symAct n m (heckeDown P hP b)⁻¹ (c.toFun (heckeDown P hP b * rayMat 0))) i) =
        ∑ f : F, symAct n m (gl2AToK (gl2AUnip (-Polynomial.C f)))
          (scale • symAct n m (heckeDown P hP b)⁻¹ (c.toFun (heckeDown P hP b * rayMat 0))) i := by
      let e1 : F ≃ (Fin 1 → F) := (Equiv.funUnique (Fin 1) F).symm
      refine (Fintype.sum_equiv e1 _ _ fun f => ?_).symm
      have : polyOfVec (e1 f) = Polynomial.C f := by simp [polyOfVec, e1]
      rw [this]
    rw [hreidx, hU0_fix]
    have hterm_f : ∀ f : F,
        symAct n m (gl2AToK (gl2AUnip (-Polynomial.C f)))
          (scale • symAct n m (heckeDown P hP b)⁻¹ (symAct n m (gl2AToK γ') (c.toFun (rayMat 0)))) i =
        algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) γ'.det.1) ^ ((1 : ℤ) - m) *
            algebraMap F[X] (RatFunc F) P) *
          ∑ j : Fin (n + 1),
            algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F)
              ((((linP 0) ^ (i : ℕ) * (linP 1) ^ (n - (i : ℕ))).coeff (monomExp n j)).eval (Polynomial.C f))) *
              c.toFun (rayMat 0) j := by
      intro f
      set Gf : GL (Fin 2) (RatFunc F) :=
        gl2AToK (gl2AUnip (-Polynomial.C f)) * (heckeDown P hP b)⁻¹ * gl2AToK γ' *
          gl2AToK (gl2AUnip (Polynomial.C (c₁ * f)))
      have hlhs : symAct n m (gl2AToK (gl2AUnip (-Polynomial.C f)))
          (scale • symAct n m (heckeDown P hP b)⁻¹ (symAct n m (gl2AToK γ') (c.toFun (rayMat 0)))) =
          scale • symAct n m Gf (c.toFun (rayMat 0)) := by
        rw [symAct_smul]
        congr 1
        conv_lhs => rw [← hVf_fix f]
        rw [← symAct_mul, ← symAct_mul, ← symAct_mul]
      rw [hlhs, Pi.smul_apply, smul_eq_mul, symAct_eq_substMat]
      -- Compute Gf.1 = P_K⁻¹ • (Mpoly evaluated at f)
      have hGf_mat : ∀ a b' : Fin 2,
          Gf.1 a b' = (algebraMap F[X] (RatFunc F) P)⁻¹ * evalFPolyToK f (Mpoly a b') := by
        have hGf_poly : Gf.1 = (algebraMap F[X] (RatFunc F) P)⁻¹ •
            (((gl2AUnip (-Polynomial.C f)).1 * H' * (gl2AUnip (Polynomial.C (c₁ * f))).1).map
              (algebraMap F[X] (RatFunc F))) := by
          have h1 : Gf.1 = (gl2AToK (gl2AUnip (-Polynomial.C f))).1 * (heckeDown P hP b)⁻¹.1 *
              (gl2AToK γ').1 * (gl2AToK (gl2AUnip (Polynomial.C (c₁ * f)))).1 := rfl
          have hmap : ∀ g : GL (Fin 2) F[X], (gl2AToK g).1 = g.1.map (algebraMap F[X] (RatFunc F)) := fun _ => rfl
          rw [h1, hgb_inv_mat, hmap, hmap, hmap, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          refine congrArg ((algebraMap F[X] (RatFunc F) P)⁻¹ • ·) ?_
          have hγ'val : γ'.1 = γ.1 * U₀.1 := rfl
          rw [hγ'val, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
          refine congrArg (fun M : Matrix (Fin 2) (Fin 2) F[X] => M.map (algebraMap F[X] (RatFunc F))) ?_
          dsimp only [H', H]
          simp only [Matrix.mul_assoc]
        intro a b'
        rw [hGf_poly, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
        refine congrArg ((algebraMap F[X] (RatFunc F) P)⁻¹ * ·) ?_
        dsimp only [evalFPolyToK]
        simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom]
        exact congrArg (algebraMap F[X] (RatFunc F)) (unip_conj_Mpoly_eval H' c₁ f a b')
      -- Determinant of Gf is P_K⁻¹ * γ'.det
      have hGf_det : Gf.det.1 = (algebraMap F[X] (RatFunc F) P)⁻¹ * algebraMap F[X] (RatFunc F) γ'.det.1 := by
        have h1 : Gf.det.1 = (gl2AToK (gl2AUnip (-Polynomial.C f))).det.1 * (heckeDown P hP b)⁻¹.det.1 *
            (gl2AToK γ').det.1 * (gl2AToK (gl2AUnip (Polynomial.C (c₁ * f)))).det.1 := by
          simp [Gf, Matrix.GeneralLinearGroup.det]
        have hu1 : (gl2AToK (gl2AUnip (-Polynomial.C f))).det.1 = 1 := by
          change ((gl2AToK (gl2AUnip (-Polynomial.C f))).1).det = 1
          rw [Matrix.det_fin_two]
          simp [gl2AToK, gl2AUnip]
        have hu2 : (gl2AToK (gl2AUnip (Polynomial.C (c₁ * f)))).det.1 = 1 := by
          change ((gl2AToK (gl2AUnip (Polynomial.C (c₁ * f)))).1).det = 1
          rw [Matrix.det_fin_two]
          simp [gl2AToK, gl2AUnip]
        have hgb_inv_det : (heckeDown P hP b)⁻¹.det.1 = (algebraMap F[X] (RatFunc F) P)⁻¹ := by
          have : (heckeDown P hP b)⁻¹.det.1 = (heckeDown P hP b).det.1⁻¹ := by
            simp [Matrix.GeneralLinearGroup.det]
          rw [this]; simp [heckeDown, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two_of]
        have hγ'_det : (gl2AToK γ').det.1 = algebraMap F[X] (RatFunc F) γ'.det.1 := by
          simp [gl2AToK, Matrix.GeneralLinearGroup.det, RingHom.map_det]
        rw [h1, hu1, hu2, hgb_inv_det, hγ'_det, one_mul, mul_one]
      -- Relation between substMat Gf.1 and mapEvalF f (linP 0 ^ i * linP 1 ^ (n - i))
      have hlin_eq : ∀ r : Fin 2,
          matLinForm Gf.1 r = MvPolynomial.C (algebraMap F[X] (RatFunc F) P)⁻¹ * mapEvalF f (linP r) := by
        intro r
        unfold matLinForm mapEvalF linP
        simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hGf_mat]
        ring
      have hsub_eq : substMat Gf.1 (monomXY F n i) =
          MvPolynomial.C ((algebraMap F[X] (RatFunc F) P)⁻¹ ^ n) *
            mapEvalF f ((linP 0) ^ (i : ℕ) * (linP 1) ^ (n - (i : ℕ))) := by
        rw [substMat_monomXY, hlin_eq 0, hlin_eq 1, mul_pow, mul_pow, mul_mul_mul_comm,
          ← map_pow, ← map_pow, ← map_mul]
        have hpow : (algebraMap F[X] (RatFunc F) P)⁻¹ ^ (i : ℕ) *
            (algebraMap F[X] (RatFunc F) P)⁻¹ ^ (n - (i : ℕ)) =
            (algebraMap F[X] (RatFunc F) P)⁻¹ ^ n := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
        rw [hpow, map_mul, map_pow (mapEvalF f), map_pow (mapEvalF f)]
      rw [hsub_eq, evalHom_C_mul, hGf_det]
      have hscalar_comb :
          scale * algebraMap (RatFunc F) L (((algebraMap F[X] (RatFunc F) P)⁻¹ *
              algebraMap F[X] (RatFunc F) γ'.det.1) ^ ((1 : ℤ) - m)) *
            algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P)⁻¹ ^ n) =
          algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) γ'.det.1) ^ ((1 : ℤ) - m) *
            algebraMap F[X] (RatFunc F) P) := by
        dsimp only [scale]
        rw [← map_mul, ← map_mul]
        congr 1
        rw [mul_zpow, inv_zpow, inv_pow, ← zpow_natCast _ n, ← zpow_neg, ← zpow_neg]
        have hPcomb : (algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m) *
            (algebraMap F[X] (RatFunc F) P) ^ (-((1 : ℤ) - m)) *
            (algebraMap F[X] (RatFunc F) P) ^ (-(n : ℤ)) =
            algebraMap F[X] (RatFunc F) P := by
          rw [← zpow_add₀ hPK_ne, ← zpow_add₀ hPK_ne]
          have hexp : (n + 2 : ℤ) - m + -((1 : ℤ) - m) + -(n : ℤ) = 1 := by ring
          rw [hexp, zpow_one]
        calc
          (algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m) *
              ((algebraMap F[X] (RatFunc F) P) ^ (-((1 : ℤ) - m)) *
                (algebraMap F[X] (RatFunc F) γ'.det.1) ^ ((1 : ℤ) - m)) *
              (algebraMap F[X] (RatFunc F) P) ^ (-(n : ℤ))
              = (algebraMap F[X] (RatFunc F) γ'.det.1) ^ ((1 : ℤ) - m) *
                  ((algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m) *
                    (algebraMap F[X] (RatFunc F) P) ^ (-((1 : ℤ) - m)) *
                    (algebraMap F[X] (RatFunc F) P) ^ (-(n : ℤ))) := by ring
          _ = _ := by rw [hPcomb]
      rw [← mul_assoc, ← mul_assoc, hscalar_comb]
      refine congrArg (_ * ·) ?_
      unfold evalHom
      refine Finset.sum_congr rfl fun j _ => ?_
      change algebraMap (RatFunc F) L ((mapEvalF f ((linP 0) ^ (i : ℕ) * (linP 1) ^ (n - (i : ℕ)))).coeff (monomExp n j)) *
          c.toFun (rayMat 0) j = _
      dsimp only [mapEvalF, evalFPolyToK]
      rw [MvPolynomial.coeff_map]
      rfl
    simp_rw [hterm_f]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← map_sum]
  -- 6. Apply weighted_eval_sum_deg_le to every (i, j) coefficient!
  have hη_base :
      baseNorm ν η + baseNorm ν η ≤
        ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
          (baseNorm ν (c.toFun (rayMat 0)) + baseNorm ν (c.toFun (rayMat 0))) := by
    have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos
    set B : ℝ := (((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ)
    have hhalf : baseNorm ν η ≤ ((B / 2 : ℝ) : WithBot ℝ) + baseNorm ν (c.toFun (rayMat 0)) := by
      rw [baseNorm_le_iff]
      intro i
      rw [hη_formula i, ν.deg_mul, map_mul, ν.deg_mul]
      have hγ'det0 : RatFunc.intDegree (algebraMap F[X] (RatFunc F) γ'.det.1) = 0 := by
        rw [RatFunc.intDegree_polynomial, Polynomial.natDegree_eq_zero_of_isUnit γ'.det.isUnit]
        rfl
      have hγ'K_ne : algebraMap F[X] (RatFunc F) γ'.det.1 ≠ 0 :=
        (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
          (IsFractionRing.injective F[X] (RatFunc F))).2 γ'.det.ne_zero
      rw [ν.deg_algebraMap_zpow hγ'K_ne, hγ'det0, mul_zero, Int.cast_zero, WithBot.coe_zero, zero_add,
        ν.deg_algebraMap_poly _ hP]
      have hsum_le : ν.deg (∑ j : Fin (n + 1),
          algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F)
            (∑ f : F, (((linP 0) ^ (i : ℕ) * (linP 1) ^ (n - (i : ℕ))).coeff (monomExp n j)).eval (Polynomial.C f))) *
            c.toFun (rayMat 0) j) ≤
          (((B / 2 - (P.natDegree : ℝ) : ℝ) : WithBot ℝ) + baseNorm ν (c.toFun (rayMat 0))) := by
        refine ν.deg_sum_le Finset.univ _ _ fun j _ => ?_
        set Qij : Polynomial F[X] := ((linP 0) ^ (i : ℕ) * (linP 1) ^ (n - (i : ℕ))).coeff (monomExp n j)
        by_cases hsum0 : (∑ f : F, Qij.eval (Polynomial.C f)) = 0
        · rw [hsum0, map_zero, map_zero, zero_mul, ν.deg_zero]; exact bot_le
        · have hQ_wt : WeightedDegLe (n * P.natDegree) Qij := by
            have hm := weighted_mvpoly_mul
              (weighted_mvpoly_pow (hlinP_wt 0) (i : ℕ))
              (weighted_mvpoly_pow (hlinP_wt 1) (n - (i : ℕ))) (monomExp n j)
            have hexp : (i : ℕ) * P.natDegree + (n - (i : ℕ)) * P.natDegree = n * P.natDegree := by
              rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
            rwa [hexp] at hm
          have hdeg_sum := weighted_eval_sum_deg_le hQ_wt hsum0
          rw [ν.deg_mul, ν.deg_algebraMap_poly _ hsum0]
          refine le_trans (add_le_add le_rfl (deg_le_baseNorm ν (c.toFun (rayMat 0)) j)) ?_
          refine add_le_add ?_ le_rfl
          apply WithBot.coe_le_coe.mpr
          have hdeg_R : 2 * ((∑ f : F, Qij.eval (Polynomial.C f)).natDegree : ℝ) +
              ((Fintype.card F - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (P.natDegree : ℝ) := by
            exact_mod_cast hdeg_sum
          have hq1_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
            rw [Nat.cast_sub hq_ge]; simp
          rw [hq1_cast] at hdeg_R
          dsimp only [B]
          push_cast
          linarith
      refine le_trans (add_le_add le_rfl hsum_le) ?_
      cases hb : baseNorm ν (c.toFun (rayMat 0)) with
      | bot => simp
      | coe x =>
        simp only [← WithBot.coe_add]
        apply WithBot.coe_le_coe.mpr
        linarith
    have h2 := add_le_add hhalf hhalf
    refine le_trans h2 ?_
    cases hb : baseNorm ν (c.toFun (rayMat 0)) with
    | bot => simp
    | coe x =>
      simp only [← WithBot.coe_add]
      apply WithBot.coe_le_coe.mpr
      dsimp only [B]
      linarith
  -- Convert baseNorm at rayMat 0 = 1 to doubledVertexNorm at rayMat 0 ≤ doubledW2Norm ν c
  have hdvn0 : ∀ v : Fin (n + 1) → L,
      doubledVertexNorm ν m (rayMat 0) v = baseNorm ν v + baseNorm ν v := by
    intro v
    unfold doubledVertexNorm
    rw [hray0, inv_one, symAct_one]
    have hd1 : (1 : GL (Fin 2) (RatFunc F)).det.1 = 1 := by simp [Matrix.GeneralLinearGroup.det]
    rw [hd1, RatFunc.intDegree_one]
    simp
  rw [hdvn0 η]
  refine le_trans hη_base (add_le_add le_rfl ?_)
  rw [← hdvn0 (c.toFun (rayMat 0))]
  have hle0 := le_trans (le_max_left _ _) (doubledRayEdgeNorm_le_doubledW2Norm ν c 0)
  simpa using hle0

end Step7HeightZero

section MainTheorems

variable {F L : Type} [Field F] [Fintype F] [Field L] [Algebra (RatFunc F) L]

private lemma sum_fin_succ_eq_fin_one {F α : Type*} [Fintype F] [AddCommMonoid α]
    {s : ℕ} (hs : s = 0) (f : ∀ d : ℕ, (Fin d → F) → α) :
    (∑ lo : Fin (s + 1) → F, f (s + 1) lo) = ∑ lo : Fin 1 → F, f 1 lo := by
  subst hs; rfl

/-- **Main Theorem 2 (`claimContraction`):** Complete proof combining Steps 4, 5, 6, and 7. -/
theorem claimContraction : ClaimContraction := by
  intro F _ _ L _ _ ν P hPmon hPirr n m c r₁
  have hP : P ≠ 0 := hPirr.ne_zero
  have hPpos : 1 ≤ P.natDegree := irreducible_natDegree_pos hPirr
  unfold doubledRayEdgeNorm
  dsimp only
  -- Prove the tilted vertex bound for both endpoints r = r₁ and r = r₁ + 1
  have hvertex : ∀ r : ℕ, (r = r₁ ∨ r = r₁ + 1) →
      doubledVertexNorm ν m (rayMat r) (heckeTPFun m P hP c.toFun (rayMat r₁)) +
          ((((Fintype.card F - 1 : ℕ) : ℝ) * (r : ℝ) : ℝ) : WithBot ℝ) ≤
        ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
          doubledW2Norm ν c := by
    intro r hr
    unfold heckeTPFun
    dsimp only
    set scale : L := algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m))
    rw [smul_add, Finset.smul_sum]
    have hsplit_up_down :
        doubledVertexNorm ν m (rayMat r)
          (scale • symAct n m (heckeUp P hP)⁻¹ (c.toFun (heckeUp P hP * rayMat r₁)) +
            ∑ v : Fin P.natDegree → F,
              scale • symAct n m (heckeDown P hP (polyOfVec v))⁻¹
                (c.toFun (heckeDown P hP (polyOfVec v) * rayMat r₁))) ≤
        max (doubledVertexNorm ν m (rayMat r)
              (scale • symAct n m (heckeUp P hP)⁻¹ (c.toFun (heckeUp P hP * rayMat r₁))))
            (doubledVertexNorm ν m (rayMat r)
              (∑ v : Fin P.natDegree → F,
                scale • symAct n m (heckeDown P hP (polyOfVec v))⁻¹
                  (c.toFun (heckeDown P hP (polyOfVec v) * rayMat r₁)))) :=
      doubledVertexNorm_add_le ν m (rayMat r) _ _
    refine le_trans (add_le_add hsplit_up_down le_rfl) ?_
    rw [max_add]
    refine max_le (up_term_bound ν hPirr c r₁ r hr) ?_
    -- Step 5: Partition Fin P.natDegree → F into cosets of Fin (s + 1) → F, where s = min r₁ (d - 1)
    set s : ℕ := min r₁ (P.natDegree - 1)
    have hs1_le : s + 1 ≤ P.natDegree := by omega
    have hs_le_r₁ : s ≤ r₁ := Nat.min_le_left _ _
    let combine : ((Fin (s + 1) → F) × (Fin (P.natDegree - (s + 1)) → F)) ≃ (Fin P.natDegree → F) :=
      { toFun := fun p j =>
          if hj : (j : ℕ) < s + 1 then p.1 ⟨j.1, hj⟩
          else p.2 ⟨j.1 - (s + 1), by omega⟩
        invFun := fun v =>
          (fun j => v ⟨j.1, by omega⟩, fun j => v ⟨s + 1 + j.1, by omega⟩)
        left_inv := fun p => by
          ext j
          · dsimp only; simp [j.2]
          · dsimp only
            split_ifs with hj
            · omega
            · exact congrArg p.2 (Fin.ext (by dsimp; omega))
        right_inv := fun v => by
          ext j
          dsimp only
          split_ifs with hj
          · rfl
          · exact congrArg v (Fin.ext (by dsimp; omega)) }
    have hpoly_combine : ∀ (lo : Fin (s + 1) → F) (hi : Fin (P.natDegree - (s + 1)) → F),
        polyOfVec (combine (lo, hi)) =
          Polynomial.X ^ (s + 1) * polyOfVec hi + polyOfVec lo := by
      intro lo hi
      ext k
      rw [polyOfVec_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', polyOfVec_coeff]
      by_cases hk1 : k < P.natDegree
      · by_cases hk2 : k < s + 1
        · have hns : ¬ s + 1 ≤ k := by omega
          simp only [hk1, hk2, hns, combine, Equiv.coe_fn_mk, polyOfVec_coeff, ↓reduceDIte,
            ↓reduceIte, zero_add]
        · have hsle : s + 1 ≤ k := by omega
          have hsub : k - (s + 1) < P.natDegree - (s + 1) := by omega
          simp only [hk1, hk2, hsle, combine, Equiv.coe_fn_mk, ↓reduceDIte, ↓reduceIte,
            polyOfVec_coeff, hsub, add_zero]
      · have hnk2 : ¬ k < s + 1 := by omega
        have hsle : s + 1 ≤ k := by omega
        have hnsub : ¬ k - (s + 1) < P.natDegree - (s + 1) := by omega
        simp only [hk1, hnk2, hsle, ↓reduceDIte, ↓reduceIte, polyOfVec_coeff, hnsub, add_zero]
    have hsum_part :
        (∑ v : Fin P.natDegree → F,
          scale • symAct n m (heckeDown P hP (polyOfVec v))⁻¹
            (c.toFun (heckeDown P hP (polyOfVec v) * rayMat r₁))) =
        ∑ hi : Fin (P.natDegree - (s + 1)) → F,
          ∑ lo : Fin (s + 1) → F,
            symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
              (scale • symAct n m (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi))⁻¹
                (c.toFun (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi) * rayMat r₁))) := by
      rw [← Fintype.sum_equiv combine _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun hi _ => Finset.sum_congr rfl fun lo _ => ?_
      set b := Polynomial.X ^ (s + 1) * polyOfVec hi
      rw [hpoly_combine lo hi, heckeDown_add_eq_mul_unip hP b (polyOfVec lo)]
      have hlo_deg : polyOfVec lo = 0 ∨ (polyOfVec lo).natDegree ≤ r₁ := by
        have hlt := polyOfVec_natDegree_lt (Nat.succ_pos s) lo
        exact Or.inr (by omega)
      have hstab := isIwahori_rayMat_conj_unip hlo_deg
      have hedge : heckeDown P hP b * gl2AToK (gl2AUnip (polyOfVec lo)) * rayMat r₁ =
          (heckeDown P hP b * rayMat r₁) *
            ((rayMat r₁)⁻¹ * gl2AToK (gl2AUnip (polyOfVec lo)) * rayMat r₁) := by group
      rw [hedge, c.right_iwahori _ _ (isZTimesIwahori_of_isIwahori hstab), mul_inv_rev,
        symAct_smul, ← symAct_mul]
      congr 2
      have hinv_u : (gl2AToK (gl2AUnip (polyOfVec lo)))⁻¹ = gl2AToK (gl2AUnip (-polyOfVec lo)) := by
        rw [← map_inv, gl2AUnip_inv]
      rw [hinv_u]
    rw [hsum_part]
    -- Ultrametric triangle inequality over cosets hi
    set Btot : WithBot ℝ :=
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        doubledW2Norm ν c
    set shiftR : WithBot ℝ := ((((Fintype.card F - 1 : ℕ) : ℝ) * (r : ℝ) : ℝ) : WithBot ℝ)
    -- Show each coset hi satisfies doubledVertexNorm + shiftR ≤ Btot
    have hcoset : ∀ hi : Fin (P.natDegree - (s + 1)) → F,
        doubledVertexNorm ν m (rayMat r)
          (∑ lo : Fin (s + 1) → F,
            symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
              (scale • symAct n m (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi))⁻¹
                (c.toFun (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi) * rayMat r₁)))) +
          shiftR ≤ Btot := by
      intro hi
      set b := Polynomial.X ^ (s + 1) * polyOfVec hi
      obtain ⟨γv, r', lamv, uv, huv, hgv⟩ := serre_vertex_reduction (heckeDown P hP b * rayMat r)
      by_cases hA4 : r = 0 ∧ r₁ = 0 ∧ r' = 0
      · rcases hA4 with ⟨rfl, rfl, rfl⟩
        have hs0 : s = 0 := by dsimp only [s]; simp
        have hshift0 : shiftR = (0 : ℝ) := by simp [shiftR]
        rw [hshift0, WithBot.coe_zero, add_zero]
        -- Cast the sum from Fin (s + 1) to Fin 1
        have hsum0 :
            (∑ lo : Fin (s + 1) → F,
              symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
                (scale • symAct n m (heckeDown P hP b)⁻¹ (c.toFun (heckeDown P hP b * rayMat 0)))) =
            ∑ lo : Fin 1 → F,
              symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
                (scale • symAct n m (heckeDown P hP b)⁻¹ (c.toFun (heckeDown P hP b * rayMat 0))) :=
          sum_fin_succ_eq_fin_one hs0 (fun d lo =>
            symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
              (scale • symAct n m (heckeDown P hP b)⁻¹ (c.toFun (heckeDown P hP b * rayMat 0))))
        rw [hsum0]
        exact coset_sum_bound_height_zero ν hPirr c b γv lamv huv hgv
      · exact coset_sum_bound_general ν hPirr c b r₁ r hr γv r' lamv huv hgv hA4
    -- Pull + shiftR out of Finset sum bound
    have hsum_le :
        doubledVertexNorm ν m (rayMat r)
          (∑ hi : Fin (P.natDegree - (s + 1)) → F,
            ∑ lo : Fin (s + 1) → F,
              symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
                (scale • symAct n m (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi))⁻¹
                  (c.toFun (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi) * rayMat r₁)))) ≤
        (Finset.univ : Finset (Fin (P.natDegree - (s + 1)) → F)).sup (fun hi =>
          doubledVertexNorm ν m (rayMat r)
            (∑ lo : Fin (s + 1) → F,
              symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
                (scale • symAct n m (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi))⁻¹
                  (c.toFun (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi) * rayMat r₁))))) := by
      refine doubledVertexNorm_sum_le ν m (rayMat r) Finset.univ _ _ fun hi _ => ?_
      exact Finset.le_sup (f := fun hi : Fin (P.natDegree - (s + 1)) → F =>
        doubledVertexNorm ν m (rayMat r)
          (∑ lo : Fin (s + 1) → F,
            symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
              (scale • symAct n m (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi))⁻¹
                (c.toFun (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi) * rayMat r₁)))))
        (Finset.mem_univ hi)
    refine le_trans (add_le_add hsum_le le_rfl) ?_
    have hne : (Finset.univ : Finset (Fin (P.natDegree - (s + 1)) → F)).Nonempty :=
      ⟨fun _ => 0, Finset.mem_univ _⟩
    obtain ⟨hi0, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun hi =>
      doubledVertexNorm ν m (rayMat r)
        (∑ lo : Fin (s + 1) → F,
          symAct n m (gl2AToK (gl2AUnip (-polyOfVec lo)))
            (scale • symAct n m (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi))⁻¹
              (c.toFun (heckeDown P hP (Polynomial.X ^ (s + 1) * polyOfVec hi) * rayMat r₁)))))
    rw [hmax]
    exact hcoset hi0
  exact max_le (hvertex r₁ (Or.inl rfl)) (hvertex (r₁ + 1) (Or.inr rfl))

/-- Global contraction corollary on `doubledW2Norm`:
$2 N_{W_2}(T_P^{\mathrm{BV}} c) \le (d(n+2) - (q - 1)) + 2 N_{W_2}(c)$. -/
lemma doubledW2Norm_heckeTP_le (ν : InftyDegree F L) {P : F[X]} (hPmon : P.Monic) (hPirr : Irreducible P)
    {n : ℕ} {m : ℤ} (c : GL2ACochain F n m L) :
    doubledW2Norm ν (heckeTP hPmon hPirr c) ≤
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        doubledW2Norm ν c :=
  doubledW2Norm_le ν (heckeTP hPmon hPirr c) _ fun r =>
    claimContraction F L ν P hPmon hPirr n m c r

/-- **Main Theorem 3 (`claimEigenvalueBound`):** Unconditional general-prime $\infty$-adic
eigenvalue bound in Bandini–Valentino normalization. -/
theorem claimEigenvalueBound : ClaimEigenvalueBound := by
  intro F _ _ L _ _ ν P hPmon hPirr n m c lam hc_ne heig
  have hcard_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnorm_ne_bot : doubledW2Norm ν c ≠ ⊥ := by
    intro hbot
    apply hc_ne
    exact cochain_eq_zero_of_rayMat c ((doubledW2Norm_eq_bot_iff_ray ν c).mp hbot)
  have hcontr := doubledW2Norm_heckeTP_le ν hPmon hPirr c
  have hhecke_smul : doubledW2Norm ν (heckeTP hPmon hPirr c) =
      (ν.deg lam + ν.deg lam) + doubledW2Norm ν c := by
    apply le_antisymm
    · refine doubledW2Norm_le ν (heckeTP hPmon hPirr c) _ fun r => ?_
      change doubledRayEdgeNorm ν m r (heckeTPFun m P hPirr.ne_zero c.toFun (rayMat r)) ≤ _
      rw [heig, doubledRayEdgeNorm_smul]
      exact add_le_add le_rfl (doubledRayEdgeNorm_le_doubledW2Norm ν c r)
    · -- Show (deg lam + deg lam) + doubledW2Norm c ≤ doubledW2Norm (heckeTP c)
      cases hlam : ν.deg lam with
      | bot => simp
      | coe rl =>
        have hne_range : (Finset.range (Classical.choose c.finite_support)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hnorm_ne_bot
          unfold doubledW2Norm
          rw [hempty]; simp
        obtain ⟨r0, hr0_mem, hr0_max⟩ := Finset.exists_mem_eq_sup
          (Finset.range (Classical.choose c.finite_support)) hne_range
          (fun r => doubledRayEdgeNorm ν m r (c.toFun (rayMat r)))
        change ((rl : WithBot ℝ) + (rl : WithBot ℝ)) +
            (Finset.range (Classical.choose c.finite_support)).sup
              (fun r => doubledRayEdgeNorm ν m r (c.toFun (rayMat r))) ≤ _
        rw [hr0_max, ← hlam, ← doubledRayEdgeNorm_smul]
        have hle := doubledRayEdgeNorm_le_doubledW2Norm ν (heckeTP hPmon hPirr c) r0
        change doubledRayEdgeNorm ν m r0 (heckeTPFun m P hPirr.ne_zero c.toFun (rayMat r0)) ≤ _ at hle
        rwa [heig] at hle
  rw [hhecke_smul] at hcontr
  cases hlam : ν.deg lam with
  | bot =>
    simp only [WithBot.bot_add]
    exact ⟨bot_le, WithBot.bot_lt_coe _⟩
  | coe rl =>
    rw [hlam] at hcontr
    cases hw : doubledW2Norm ν c with
    | bot => exact absurd hw hnorm_ne_bot
    | coe w =>
      rw [hw] at hcontr
      simp only [← WithBot.coe_add] at hcontr ⊢
      have hreal : rl + rl + w ≤ (((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) + w :=
        WithBot.coe_le_coe.mp hcontr
      have hle : rl + rl ≤ (((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) := by linarith
      refine ⟨WithBot.coe_le_coe.mpr hle, WithBot.coe_lt_coe.mpr ?_⟩
      have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard_ge2
      push_cast at hle ⊢
      linarith

/-- **Main Theorem 4 (`claimDeVriesEigenvalueBound`):** Unconditional general-prime $\infty$-adic
eigenvalue bound in de Vries normalization $T_P^{\mathrm{dV}} = P^{-1} T_P^{\mathrm{BV}}$. -/
theorem claimDeVriesEigenvalueBound : ClaimDeVriesEigenvalueBound := by
  intro F _ _ L _ _ ν P hPmon hPirr n m c lam hc_ne heig
  have ⟨hle, hlt⟩ := claimEigenvalueBound F L ν P hPmon hPirr n m c lam hc_ne heig
  set PKL : L := algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) P)
  have hPKL_ne : PKL ≠ 0 := by
    have hPK_ne : algebraMap F[X] (RatFunc F) P ≠ 0 :=
      (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).2 hPirr.ne_zero
    exact (map_ne_zero_iff (algebraMap (RatFunc F) L) (RingHom.injective _)).2 hPK_ne
  have hdegP : ν.deg PKL = ((P.natDegree : ℝ) : WithBot ℝ) :=
    ν.deg_algebraMap_poly P hPirr.ne_zero
  have hdegPinv : ν.deg PKL⁻¹ = ((-(P.natDegree : ℝ) : ℝ) : WithBot ℝ) := by
    have hinv := ν.deg_inv hPKL_ne
    rw [hdegP] at hinv
    cases hpi : ν.deg PKL⁻¹ with
    | bot => rw [hpi, WithBot.bot_add] at hinv; exact absurd hinv.symm WithBot.coe_ne_bot
    | coe x =>
      rw [hpi, ← WithBot.coe_add] at hinv
      have hx : x + (P.natDegree : ℝ) = 0 := WithBot.coe_injective hinv
      congr 1; linarith
  dsimp only
  change ν.deg (PKL⁻¹ * lam) + ν.deg (PKL⁻¹ * lam) ≤ _ ∧ ν.deg (PKL⁻¹ * lam) + ν.deg (PKL⁻¹ * lam) < _
  rw [ν.deg_mul, hdegPinv]
  cases hlam : ν.deg lam with
  | bot =>
    simp only [WithBot.add_bot]
    exact ⟨bot_le, WithBot.bot_lt_coe _⟩
  | coe rl =>
    rw [hlam] at hle hlt
    simp only [← WithBot.coe_add] at hle hlt ⊢
    have hleR := WithBot.coe_le_coe.mp hle
    have hltR := WithBot.coe_lt_coe.mp hlt
    refine ⟨WithBot.coe_le_coe.mpr ?_, WithBot.coe_lt_coe.mpr ?_⟩ <;>
      (push_cast at hleR hltR ⊢; linarith)

/-- **Main Theorem 5 (`claimNoExceptionalSquare`):** Unconditional injectivity of
$(T_P^{\mathrm{BV}})^2 - P^{n+2} I$ for every prime ideal $\mathfrak{p} = (P) \triangleleft \mathbb{F}_q[t]$
of arbitrary degree $d \ge 1$. -/
theorem claimNoExceptionalSquare : ClaimNoExceptionalSquare := by
  intro F _ _ L _ _ ν P hPmon hPirr n m c hsq
  by_contra hc_ne
  have hcard_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnorm_ne_bot : doubledW2Norm ν c ≠ ⊥ := by
    intro hbot
    apply hc_ne
    exact cochain_eq_zero_of_rayMat c ((doubledW2Norm_eq_bot_iff_ray ν c).mp hbot)
  let c1 : GL2ACochain F n m L := heckeTP hPmon hPirr c
  let c2 : GL2ACochain F n m L := heckeTP hPmon hPirr c1
  have hcontr1 : doubledW2Norm ν c1 ≤
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        doubledW2Norm ν c :=
    doubledW2Norm_heckeTP_le ν hPmon hPirr c
  have hcontr2 : doubledW2Norm ν c2 ≤
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        doubledW2Norm ν c1 :=
    doubledW2Norm_heckeTP_le ν hPmon hPirr c1
  set PkL : L := algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ (n + 2))
  have hdegPk : ν.deg PkL = (((P.natDegree * (n + 2) : ℤ) : ℝ) : WithBot ℝ) := by
    dsimp only [PkL]
    have hPK_ne : algebraMap F[X] (RatFunc F) P ≠ 0 :=
      (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).2 hPirr.ne_zero
    have hz : (algebraMap F[X] (RatFunc F) P) ^ (n + 2) =
        (algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℕ) : ℤ) := (zpow_natCast _ _).symm
    rw [hz, ν.deg_algebraMap_zpow hPK_ne, RatFunc.intDegree_polynomial]
    congr 1; push_cast; ring
  have hc2_ge : (ν.deg PkL + ν.deg PkL) + doubledW2Norm ν c ≤ doubledW2Norm ν c2 := by
    have hne_range : (Finset.range (Classical.choose c.finite_support)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnorm_ne_bot
      unfold doubledW2Norm; rw [hempty]; simp
    obtain ⟨r0, _, hr0_max⟩ := Finset.exists_mem_eq_sup
      (Finset.range (Classical.choose c.finite_support)) hne_range
      (fun r => doubledRayEdgeNorm ν m r (c.toFun (rayMat r)))
    change (ν.deg PkL + ν.deg PkL) +
        (Finset.range (Classical.choose c.finite_support)).sup
          (fun r => doubledRayEdgeNorm ν m r (c.toFun (rayMat r))) ≤ _
    rw [hr0_max, ← doubledRayEdgeNorm_smul]
    have hle := doubledRayEdgeNorm_le_doubledW2Norm ν c2 r0
    change doubledRayEdgeNorm ν m r0
        (heckeTPFun m P hPirr.ne_zero (heckeTPFun m P hPirr.ne_zero c.toFun) (rayMat r0)) ≤ _ at hle
    rwa [hsq] at hle
  have hcomb : (ν.deg PkL + ν.deg PkL) + doubledW2Norm ν c ≤
      ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
        (((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
          doubledW2Norm ν c) :=
    le_trans hc2_ge (le_trans hcontr2 (add_le_add le_rfl hcontr1))
  rw [hdegPk] at hcomb
  cases hw : doubledW2Norm ν c with
  | bot => exact absurd hw hnorm_ne_bot
  | coe w =>
    rw [hw] at hcomb
    simp only [← WithBot.coe_add] at hcomb
    have hR := WithBot.coe_le_coe.mp hcomb
    have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard_ge2
    push_cast at hR
    linarith

end MainTheorems

end BandiniValentinoGeneralPrime
