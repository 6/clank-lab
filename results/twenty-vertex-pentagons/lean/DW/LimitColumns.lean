import DW.LimitGraph

/-! # A convergent basis of `G T` -/

open PowerSeries Finset

namespace DW.Limit

section
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k⟦X⟧ K] [IsFractionRing k⟦X⟧ K]

theorem exists_scale (c : K) : ∃ e : ℕ, ∃ r : k⟦X⟧,
    algebraMap k⟦X⟧ K r = algebraMap k⟦X⟧ K (X ^ e) * c := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := k⟦X⟧) c
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hf : algebraMap k⟦X⟧ K y ≠ 0 := by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  obtain ⟨u, hu⟩ : ∃ u : k⟦X⟧, y * u = X ^ y.order.toNat := by
    have hc : constantCoeff (divXPowOrder y) ≠ 0 := by
      rw [constantCoeff_divXPowOrder]; exact coeff_order hy0
    refine ⟨(divXPowOrder y)⁻¹, ?_⟩
    nth_rw 1 [← X_pow_order_mul_divXPowOrder (f := y)]
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]
  refine ⟨y.order.toNat, x * u, ?_⟩
  rw [← hu, map_mul, map_mul]
  field_simp

/-- A polynomial over `K` becomes integral after multiplication by a power of `ε`. -/
theorem exists_scale_poly (Q : Polynomial K) : ∃ e : ℕ, ∃ q : Polynomial k⟦X⟧,
    q.map (algebraMap k⟦X⟧ K) = Polynomial.C (algebraMap k⟦X⟧ K (X ^ e)) * Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨e, p, hp⟩ := hP
    obtain ⟨e', q, hq⟩ := hQ
    refine ⟨e + e', Polynomial.C (X ^ e') * p + Polynomial.C (X ^ e) * q, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hp, hq, Polynomial.map_C,
      Polynomial.map_C, pow_add, map_mul, Polynomial.C_mul]
    ring
  | monomial n c =>
    obtain ⟨e, r, hr⟩ := exists_scale (k := k) c
    exact ⟨e, Polynomial.monomial n r, by
      rw [Polynomial.map_monomial, hr, Polynomial.C_mul_monomial]⟩

omit [Algebra k⟦X⟧ K] [IsFractionRing k⟦X⟧ K] in
theorem ptK_smul (a : ℕ → K) (T : Finset ℕ) (P Q : Polynomial K) (c : K) :
    ptK a T (Polynomial.C c * P) (Polynomial.C c * Q) = c • ptK a T P Q := by
  ext1 i
  by_cases hi : i ∈ T <;> simp [ptK, hi]

variable [CharZero k]

/-- If the first coefficient is integral, so is the second. -/
theorem integral {α : ℕ → k} (ha : Function.Injective (nd K α)) (h0 : ∀ i, nd K α i ≠ 0)
    {G : Finset ℕ → Submodule K (ℕ → K × K)} (hG : Spaces (nd K α) G) {m : ℕ} {T : Finset ℕ}
    (hT : T.card = m + 2) {p : Polynomial k⟦X⟧} (hp : p.natDegree ≤ m) {Q : Polynomial K}
    (hQ : Q.natDegree ≤ m) (h : ptK (nd K α) T (p.map (algebraMap _ K)) Q ∈ G T) :
    ∃ q : Polynomial k⟦X⟧, q.map (algebraMap _ K) = Q := by
  classical
  have hex := exists_scale_poly (k := k) Q
  obtain ⟨q, hq⟩ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with he | he
  · exact ⟨q, by rw [hq, he]; simp⟩
  exfalso
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin := Nat.find_min hex (m := e) (by omega)
  rw [he] at hq
  apply hmin
  have hqd : q.natDegree ≤ m := by
    rw [← natDegree_map' (K := K), hq]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hQ
  have hmem : ptK (nd K α) T ((Polynomial.C (X ^ (e + 1)) * p).map (algebraMap _ K))
      (q.map (algebraMap _ K)) ∈ G T := by
    rw [Polynomial.map_mul, Polynomial.map_C, hq, ptK_smul]
    exact Submodule.smul_mem _ _ h
  obtain ⟨g1, g2⟩ := graphS ha h0 hG m T hT _ q ((Polynomial.natDegree_C_mul_le _ _).trans hp) hqd hmem
  have hz : ∀ i, constantCoeff (q.coeff i) = 0 := by
    intro i
    rcases i with _ | i
    · exact g1
    by_cases hi : i < m
    · rw [g2 i hi]
      exact sum_eq_zero fun j _ => by rw [Polynomial.coeff_C_mul]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  obtain ⟨q', rfl⟩ : Polynomial.C (X : k⟦X⟧) ∣ q :=
    Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 fun i => X_dvd_iff.2 (hz i)
  refine ⟨q', ?_⟩
  have hX : algebraMap k⟦X⟧ K X ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero
  rw [Polynomial.map_mul, Polynomial.map_C, pow_succ', map_mul, Polynomial.C_mul, mul_assoc] at hq
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.2 hX) hq

/-- A member of `G T` is determined by its first coefficient. -/
theorem fst_inj {α : ℕ → k} (ha : Function.Injective (nd K α)) (h0 : ∀ i, nd K α i ≠ 0)
    {G : Finset ℕ → Submodule K (ℕ → K × K)} (hG : Spaces (nd K α) G) {m : ℕ} {T : Finset ℕ}
    (hT : T.card = m + 2) {g : ℕ → K × K} (hg : g ∈ G T) (h : ∀ i ∈ T, (g i).1 = 0) : g = 0 := by
  obtain ⟨_, Q, -, hQ, hv, -⟩ := hG.deg T (by omega) g hg
  rw [show T.card - 2 = m by omega] at hQ
  have e : g = ptK (nd K α) T 0 Q := by
    ext1 i
    by_cases hi : i ∈ T
    · refine Prod.ext ?_ ?_
      · simp [ptK, hi, h i hi]
      · simp [ptK, hi, hv i hi]
    · rw [hG.supp T g hg i hi]; simp [ptK, hi]
  have hQ0 : Q = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (Polynomial.ext (by simpa using hc))
    have hX : algebraMap k⟦X⟧ K X ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero
    obtain ⟨q, hq⟩ := integral ha h0 hG hT (p := 0) (by simp)
      (Q := Polynomial.C (algebraMap k⟦X⟧ K X * Q.coeff i)⁻¹ * Q)
      ((Polynomial.natDegree_C_mul_le _ _).trans hQ) (by
        have := Submodule.smul_mem _ (algebraMap k⟦X⟧ K X * Q.coeff i)⁻¹ (e ▸ hg)
        rw [← ptK_smul, mul_zero] at this
        rwa [Polynomial.map_zero])
    have h1 := congrArg (fun P => algebraMap k⟦X⟧ K X * Polynomial.coeff P i) hq
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h1
    rw [← map_mul, show algebraMap k⟦X⟧ K X * ((algebraMap k⟦X⟧ K X * Q.coeff i)⁻¹ * Q.coeff i) =
      algebraMap k⟦X⟧ K 1 by rw [map_one]; field_simp] at h1
    have := congrArg constantCoeff (fK_inj h1)
    simp at this
  rw [e, hQ0]
  ext1 i
  simp [ptK]

/-- For each monomial there is an integral member of `G T` with this first coefficient. -/
theorem exists_col {α : ℕ → k} (ha : Function.Injective (nd K α)) (h0 : ∀ i, nd K α i ≠ 0)
    {G : Finset ℕ → Submodule K (ℕ → K × K)} (hG : Spaces (nd K α) G) {m : ℕ} {T : Finset ℕ}
    (hT : T.card = m + 2) {j : ℕ} (hj : j ≤ m) :
    ∃ q : Polynomial k⟦X⟧, q.natDegree ≤ m ∧
      ptK (nd K α) T ((Polynomial.X ^ j : Polynomial k⟦X⟧).map (algebraMap _ K))
        (q.map (algebraMap _ K)) ∈ G T ∧
      constantCoeff (q.coeff 0) = 0 ∧ ∀ i, constantCoeff (q.coeff (i + 1)) = (Mat m i j : k) := by
  classical
  have hfr : Module.finrank K (G T) = m + 1 := by
    have := hG.dim T (card_pos.1 (by omega)); omega
  have : FiniteDimensional K (G T) := Module.finite_of_finrank_pos (by omega)
  let Φ : G T →ₗ[K] Polynomial.degreeLT K (m + 1) :=
    ((Lagrange.interpolate T (nd K α)).comp
      ((LinearMap.pi fun i => (LinearMap.fst K K K).comp (LinearMap.proj i)).comp (G T).subtype)).codRestrict _ (by
      intro g
      obtain ⟨P, Q, hP, -, hv, -⟩ := hG.deg T (by omega) g g.2
      rw [show T.card - 2 = m by omega] at hP
      have : Lagrange.interpolate T (nd K α) (fun i => ((g : ℕ → K × K) i).1) = P := by
        symm
        refine Lagrange.eq_interpolate_of_eval_eq _ ha.injOn ?_ fun i hi => by rw [hv i hi]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : P.natDegree < T.card))
      have h2 : P ∈ Polynomial.degreeLT K (m + 1) := by
        rw [Polynomial.mem_degreeLT]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : P.natDegree < m + 1))
      rw [← this] at h2
      exact h2)
  have hΦ : ∀ g : G T, ∀ i ∈ T, ((Φ g : Polynomial K)).eval (nd K α i) = ((g : ℕ → K × K) i).1 :=
    fun g i hi => Lagrange.eval_interpolate_at_node _ ha.injOn hi
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    refine Subtype.ext (fst_inj ha h0 hG hT g.2 fun i hi => ?_)
    rw [← hΦ g i hi, hg]; simp
  have hfd : Module.finrank K (Polynomial.degreeLT K (m + 1)) = m + 1 := by
    rw [(Polynomial.degreeLTEquiv K (m + 1)).finrank_eq]; simp
  have : FiniteDimensional K (Polynomial.degreeLT K (m + 1)) := Module.finite_of_finrank_pos (by omega)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfr.trans hfd.symm)).1 hinj
  obtain ⟨g, hg⟩ := hsurj ⟨Polynomial.X ^ j, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast (by omega : j < m + 1)⟩
  obtain ⟨_, Q, -, hQ, hv, -⟩ := hG.deg T (by omega) g g.2
  rw [show T.card - 2 = m by omega] at hQ
  have e : (g : ℕ → K × K) = ptK (nd K α) T ((Polynomial.X ^ j).map (algebraMap k⟦X⟧ K)) Q := by
    ext1 i
    by_cases hi : i ∈ T
    · have := hΦ g i hi
      rw [hg] at this
      refine Prod.ext ?_ ?_
      · simp [ptK, hi, ← this]
      · simp [ptK, hi, hv i hi]
    · rw [hG.supp T g g.2 i hi]; simp [ptK, hi]
  have hmem := g.2
  rw [e] at hmem
  have hX : (Polynomial.X ^ j : Polynomial k⟦X⟧).natDegree ≤ m := by
    rw [Polynomial.natDegree_X_pow]; exact hj
  obtain ⟨q, rfl⟩ := integral ha h0 hG hT hX hQ hmem
  rw [natDegree_map'] at hQ
  obtain ⟨g1, g2⟩ := graphS ha h0 hG m T hT _ q hX hQ hmem
  refine ⟨q, hQ, hmem, g1, fun i => ?_⟩
  by_cases hi : i < m
  · rw [g2 i hi]
    rcases (show j < m ∨ j = m by omega) with hj | rfl
    · rw [sum_eq_single j]
      · simp
      · intro l _ hl
        rw [Polynomial.coeff_X_pow, ite_eq_right hl]; simp
      · intro h; exact absurd (mem_range.2 hj) h
    · rw [Mat_zero (Or.inr le_rfl), sum_eq_zero]
      · simp
      · intro l hl
        rw [mem_range] at hl
        rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Mat_zero (Or.inl (by omega))]; simp

end

end DW.Limit
