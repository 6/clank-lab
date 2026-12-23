import DW.LimitMat
import DW.LimitGeneric

/-! # Integral members of `G T` reduce into the graph described by `Mat` -/

open PowerSeries Finset

namespace DW.Limit

section Poly
variable {R : Type} [CommRing R]

/-- Coefficient of the branch variable after a deletion. -/
noncomputable def pD (p q1 N : Polynomial R) (β δ : R) : Polynomial R :=
  Polynomial.C β * p - q1 - Polynomial.C δ * N

/-- The other coefficient after a deletion. -/
noncomputable def qD (p q1 N : Polynomial R) (β γ δ : R) : Polynomial R :=
  Polynomial.X * p + (Polynomial.X * (Polynomial.X * q1) + q1 - Polynomial.C 4 * (Polynomial.X * q1) +
    Polynomial.C β * (Polynomial.X * q1)) +
    Polynomial.C γ * (Polynomial.X - Polynomial.C 4 + Polynomial.C β) + Polynomial.C δ * N

theorem pD_coeff (p q1 N : Polynomial R) (β δ : R) (j : ℕ) :
    (pD p q1 N β δ).coeff j = β * p.coeff j - q1.coeff j - δ * N.coeff j := by
  simp only [pD, Polynomial.coeff_sub, Polynomial.coeff_C_mul]

theorem qD_coeff (p q1 N : Polynomial R) (β γ δ : R) (i : ℕ) :
    (qD p q1 N β γ δ).coeff (i + 1) = p.coeff i +
      ((if 0 < i then q1.coeff (i - 1) else 0) + q1.coeff (i + 1) - 4 * q1.coeff i + β * q1.coeff i) +
      γ * (if i = 0 then 1 else 0) + δ * N.coeff (i + 1) := by
  have h1 : (Polynomial.X * q1).coeff i = if 0 < i then q1.coeff (i - 1) else 0 := by
    rcases i with _ | i
    · simp
    · simp [Polynomial.coeff_X_mul]
  have h2 : (Polynomial.X : Polynomial R).coeff (i + 1) = if i = 0 then 1 else 0 := by
    rw [Polynomial.coeff_X]; simp
  simp only [qD, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_succ, h1, h2, sub_zero, add_zero]

theorem pD_eval (p q1 N : Polynomial R) (β δ x : R) :
    (pD p q1 N β δ).eval x = β * p.eval x - q1.eval x - δ * N.eval x := by
  simp only [pD, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]

theorem qD_eval (p q1 N : Polynomial R) (β γ δ x : R) :
    (qD p q1 N β γ δ).eval x = x * p.eval x + (x * (x * q1.eval x) + q1.eval x - 4 * (x * q1.eval x) +
      β * (x * q1.eval x)) + γ * (x - 4 + β) + δ * N.eval x := by
  simp only [qD, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

theorem pD_deg {p q1 N : Polynomial R} {m : ℕ} (hp : p.natDegree ≤ m + 1) (hq : q1.natDegree ≤ m)
    (hN : N.natDegree ≤ m + 1) (β δ : R) : (pD p q1 N β δ).natDegree ≤ m + 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [pD_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q1.natDegree < j),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : N.natDegree < j)]
  ring

theorem qD_deg {p q1 N : Polynomial R} {m : ℕ} (hp : p.natDegree ≤ m + 1) (hq : q1.natDegree ≤ m)
    (hN : N.natDegree ≤ m + 1) (β γ δ : R) : (qD p q1 N β γ δ).natDegree ≤ m + 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [qD_coeff, ite_eq_left (by omega : 0 < i), ite_eq_right (by omega : ¬ i = 0),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q1.natDegree < i - 1),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q1.natDegree < i + 1),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q1.natDegree < i),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : N.natDegree < i + 1)]
  ring

/-- Lowering the degree by a monic polynomial. -/
theorem red_deg {q P : Polynomial R} {m : ℕ} (hq : q.natDegree ≤ m + 1) (hP : P.Monic)
    (hPd : P.natDegree = m + 1) : (q - Polynomial.C (q.coeff (m + 1)) * P).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases (show m + 1 = j ∨ m + 1 < j by omega) with rfl | hj
  · have : P.coeff (m + 1) = 1 := by rw [← hPd]; exact hP
    rw [this]; ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j)]
    ring

theorem eval_divX (q : Polynomial R) (x : R) : q.eval x = x * q.divX.eval x + q.coeff 0 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.X_mul_divX_add q)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
  exact h.symm

end Poly

section
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k⟦X⟧ K]

/-- The node in `K`. -/
noncomputable def nd (K : Type) [Field K] [Algebra k⟦X⟧ K] (α : ℕ → k) (i : ℕ) : K :=
  algebraMap k⟦X⟧ K (nodeR α i)

/-- The member with polynomial coefficients `P`, `Q`. -/
noncomputable def ptK (a : ℕ → K) (T : Finset ℕ) (P Q : Polynomial K) : ℕ → K × K :=
  fun i => if i ∈ T then (P.eval (a i), Q.eval (a i)) else 0

theorem cc_nodeR (α : ℕ → k) (i : ℕ) : constantCoeff (nodeR α i) = 0 := by simp [nodeR]

variable [IsFractionRing k⟦X⟧ K]

theorem fK_inj : Function.Injective (algebraMap k⟦X⟧ K) := IsFractionRing.injective _ _

theorem map_inj' {p q : Polynomial k⟦X⟧} (h : p.map (algebraMap k⟦X⟧ K) = q.map (algebraMap k⟦X⟧ K)) :
    p = q := Polynomial.map_injective _ fK_inj h

theorem natDegree_map' (p : Polynomial k⟦X⟧) : (p.map (algebraMap k⟦X⟧ K)).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective fK_inj p

omit [Algebra k⟦X⟧ K] [IsFractionRing k⟦X⟧ K] in
theorem poly_unique {a : ℕ → K} (ha : Function.Injective a) {T : Finset ℕ} {P Q : Polynomial K} {m : ℕ}
    (hm : m < T.card) (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (h : ∀ i ∈ T, P.eval (a i) = Q.eval (a i)) : P = Q := by
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq T ha.injOn ?_ ?_ h
  · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt hP hm)
  · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt hQ hm)

omit [Algebra k⟦X⟧ K] [IsFractionRing k⟦X⟧ K] in
/-- The degree clause for given polynomial coefficients. -/
theorem deg_rel {a : ℕ → K} (ha : Function.Injective a) {G : Finset ℕ → Submodule K (ℕ → K × K)}
    (hG : Spaces a G) {T : Finset ℕ} {m : ℕ} (hT : T.card = m + 2) {P Q : Polynomial K}
    (hP : P.natDegree ≤ m + 1) (hQ : Q.natDegree ≤ m + 1) (h : ptK a T P Q ∈ G T) :
    P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧ Q.coeff 0 = (∏ i ∈ T, -a i) * P.coeff m := by
  obtain ⟨p, q, hp, hq, hv, h0⟩ := hG.deg T (by omega) _ h
  have e : T.card - 2 = m := by omega
  rw [e] at hp hq h0
  have h1 : P = p := poly_unique ha (T := T) (m := m + 1) (by omega) hP (by omega) fun i hi => by
    have := congrArg Prod.fst (hv i hi)
    simpa [ptK, hi] using this
  have h2 : Q = q := poly_unique ha (T := T) (m := m + 1) (by omega) hQ (by omega) fun i hi => by
    have := congrArg Prod.snd (hv i hi)
    simpa [ptK, hi] using this
  subst h1 h2
  exact ⟨hp, hq, h0⟩

omit [IsFractionRing k⟦X⟧ K] in
theorem prod_neg_nd (α : ℕ → k) (T : Finset ℕ) :
    ∏ i ∈ T, -nd K α i = algebraMap k⟦X⟧ K (∏ i ∈ T, -nodeR α i) := by
  simp [nd, map_prod]

omit [IsFractionRing k⟦X⟧ K] in
theorem eval_nd (α : ℕ → k) (i : ℕ) (p : Polynomial k⟦X⟧) :
    (p.map (algebraMap k⟦X⟧ K)).eval (nd K α i) = algebraMap k⟦X⟧ K (p.eval (nodeR α i)) := by
  rw [nd, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  simp

theorem const_zero {α : ℕ → k} (ha : Function.Injective (nd K α))
    {G : Finset ℕ → Submodule K (ℕ → K × K)} (hG : Spaces (nd K α) G) {T : Finset ℕ} {m : ℕ}
    (hT : T.card = m + 2) {p q : Polynomial k⟦X⟧} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m)
    (h : ptK (nd K α) T (p.map (algebraMap _ K)) (q.map (algebraMap _ K)) ∈ G T) :
    constantCoeff (q.coeff 0) = 0 := by
  have := (deg_rel ha hG hT (by rw [natDegree_map']; omega) (by rw [natDegree_map']; omega) h).2.2
  rw [prod_neg_nd, Polynomial.coeff_map, Polynomial.coeff_map, ← map_mul] at this
  obtain ⟨b, hb⟩ : T.Nonempty := card_pos.1 (by omega)
  rw [fK_inj this, map_mul, map_prod, prod_eq_zero hb (by simp [cc_nodeR]), zero_mul]

/-- One deletion step in integral form. -/
theorem step {α : ℕ → k} (ha : Function.Injective (nd K α)) (h0 : ∀ i, nd K α i ≠ 0)
    {G : Finset ℕ → Submodule K (ℕ → K × K)} (hG : Spaces (nd K α) G) {T : Finset ℕ} {m : ℕ}
    (hT : T.card = m + 3) {b : ℕ} (hb : b ∈ T) {p q : Polynomial k⟦X⟧} (hp : p.natDegree ≤ m + 1)
    (hq : q.natDegree ≤ m + 1)
    (h : ptK (nd K α) T (p.map (algebraMap _ K)) (q.map (algebraMap _ K)) ∈ G T) :
    ∃ p' q' : Polynomial k⟦X⟧, p'.natDegree ≤ m ∧ q'.natDegree ≤ m ∧
      ptK (nd K α) (T.erase b) (p'.map (algebraMap _ K)) (q'.map (algebraMap _ K)) ∈ G (T.erase b) ∧
      (∀ j, constantCoeff (p'.coeff j) = - constantCoeff (q.coeff (j + 1))) ∧
      ∀ i ≤ m, constantCoeff (q'.coeff (i + 1)) = constantCoeff (p.coeff i) +
        (constantCoeff (q.coeff (i + 2)) + (if 0 < i then constantCoeff (q.coeff i) else 0) -
          4 * constantCoeff (q.coeff (i + 1))) := by
  classical
  set f := algebraMap k⟦X⟧ K with hf
  set A := nodeR α with hA
  set T' := T.erase b with hT'
  have hc' : T'.card = m + 2 := by rw [hT', card_erase_of_mem hb]; omega
  have hq0 : q.coeff 0 = (∏ i ∈ T, -A i) * p.coeff (m + 1) := by
    have := (deg_rel ha hG (m := m + 1) hT (by rw [natDegree_map']; omega)
      (by rw [natDegree_map']; omega) h).2.2
    rw [prod_neg_nd, Polynomial.coeff_map, Polynomial.coeff_map, ← map_mul] at this
    exact fK_inj this
  set P : Polynomial k⟦X⟧ := ∏ i ∈ T', (Polynomial.X - Polynomial.C (A i)) with hP
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hPd : P.natDegree = m + 2 := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp [hc']
  have hP0 : P.coeff 0 = ∏ i ∈ T', -A i := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP, Polynomial.eval_prod]; simp
  have hPe : ∀ i ∈ T', P.eval (A i) = 0 := fun i hi => by
    rw [hP, Polynomial.eval_prod]; exact prod_eq_zero hi (by simp)
  have hPT : ∏ i ∈ T, -A i = -A b * P.coeff 0 := by
    rw [hP0, ← mul_prod_erase T _ hb]
  have hPmod : ∀ j < m + 2, constantCoeff (P.coeff j) = 0 := by
    intro j hj
    have e : P.map constantCoeff = Polynomial.X ^ (m + 2) := by
      rw [hP, Polynomial.map_prod, ← hc', ← prod_const]
      exact prod_congr rfl fun i _ => by simp [hA, cc_nodeR]
    rw [← Polynomial.coeff_map, e, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
  have hAb : constantCoeff (A b) = 0 := cc_nodeR α b
  set N := P.divX with hN
  have hNd : N.natDegree ≤ m + 1 := by rw [hN, Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
  have hNe : ∀ i ∈ T', A i * N.eval (A i) = -P.coeff 0 := fun i hi => by
    have := eval_divX P (A i)
    rw [hPe i hi] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  set q1 := q.divX with hq1
  have hq1d : q1.natDegree ≤ m := by rw [hq1, Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
  have hqe : ∀ x, q.eval x = x * q1.eval x + q.coeff 0 := eval_divX q
  set δ := A b * p.coeff (m + 1) with hδ
  set p' : Polynomial k⟦X⟧ := pD p q1 N (A b) δ with hp'
  set q0 : Polynomial k⟦X⟧ := qD p q1 N (A b) (q.coeff 0) δ with hq0'
  set q' : Polynomial k⟦X⟧ := q0 - Polynomial.C (q0.coeff (m + 2)) * P with hq'
  have hp'd : p'.natDegree ≤ m + 1 := pD_deg hp hq1d hNd _ _
  have hq0d : q0.natDegree ≤ m + 2 := qD_deg hp hq1d hNd _ _ _
  have hq'd : q'.natDegree ≤ m + 1 := red_deg hq0d hPm hPd
  -- the deletion has these coefficients
  have hdel : DW.del (nd K α) b (ptK (nd K α) T (p.map f) (q.map f)) =
      ptK (nd K α) T' (p'.map f) (q'.map f) := by
    ext1 i
    by_cases hib : i = b
    · subst hib; simp [DW.del, ptK, hT']
    by_cases hi : i ∈ T
    swap
    · simp [DW.del, ptK, hT', hi, hib, act]
    have hi' : i ∈ T' := mem_erase.2 ⟨hib, hi⟩
    have hev : ∀ x : Polynomial k⟦X⟧, (x.map f).eval (nd K α i) = f (x.eval (A i)) := eval_nd α i
    simp only [DW.del, ptK, hi, hi', hib, ite_true, ite_false, hev, act]
    have hx : f (A i) ≠ 0 := h0 i
    have hNe' : f (A i) * f (N.eval (A i)) = -f (P.coeff 0) := by
      rw [← map_mul, hNe i hi', map_neg]
    have hdiv : f (q.eval (A i)) / f (A i) =
        f (q1.eval (A i)) + f (A b) * f (p.coeff (m + 1)) * f (N.eval (A i)) := by
      rw [div_eq_iff hx, hqe, hq0, hPT]
      simp only [map_add, map_mul, map_neg]
      linear_combination (-f (A b) * f (p.coeff (m + 1))) * hNe'
    have hq2 : f (q.eval (A i)) = f (A i) * f (q1.eval (A i)) + f (q.coeff 0) := by
      rw [hqe]; simp
    refine Prod.ext ?_ ?_
    · show f (A b) * f (p.eval (A i)) - f (q.eval (A i)) / f (A i) = f (p'.eval (A i))
      rw [hdiv, hp', pD_eval, hδ]
      simp only [map_sub, map_mul]
      ring
    · show f (A i) * f (p.eval (A i)) + (f (A i) + 1 / f (A i) - 4 + f (A b)) * f (q.eval (A i)) =
        f (q'.eval (A i))
      rw [hq', Polynomial.eval_sub, Polynomial.eval_mul, hPe i hi', mul_zero, sub_zero, hq0', qD_eval, hδ]
      simp only [map_sub, map_mul, map_add, map_ofNat]
      have : (f (A i) + 1 / f (A i) - 4 + f (A b)) * f (q.eval (A i)) =
        (f (A i) - 4 + f (A b)) * f (q.eval (A i)) + f (q.eval (A i)) / f (A i) := by ring
      rw [this, hdiv, hq2]
      ring
  -- split off the constant
  have hmem : ptK (nd K α) T' (p'.map f) (q'.map f) ∈ G T' ⊔ Submodule.span K {oneOn T'} := by
    have : ptK (nd K α) T' (p'.map f) (q'.map f) ∈ (DW.del (nd K α) b) '' (G T) := ⟨_, h, hdel⟩
    rw [hG.del T b hb (by omega)] at this
    exact this
  obtain ⟨g, hg, w, hw, hgw⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hg' : g = ptK (nd K α) T' (p'.map f) (q'.map f - Polynomial.C c) := by
    rw [eq_sub_of_add_eq hgw]
    ext1 i
    by_cases hi : i ∈ T' <;> simp [ptK, oneOn, hi]
  rw [hg'] at hg
  obtain ⟨d1, d2, d3⟩ := deg_rel ha hG hc' (by rw [natDegree_map']; exact hp'd)
    ((Polynomial.natDegree_sub_C (p := q'.map f)).trans_le (by rw [natDegree_map']; exact hq'd)) hg
  rw [prod_neg_nd, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_map,
    Polynomial.coeff_map, ← map_mul] at d3
  set c0 := q'.coeff 0 - (∏ i ∈ T', -nodeR α i) * p'.coeff m with hc0
  have hcc : c = f c0 := by rw [hc0, map_sub, ← d3]; ring
  have hmap : q'.map f - Polynomial.C c = (q' - Polynomial.C c0).map f := by
    rw [Polynomial.map_sub (p := q') (q := Polynomial.C c0) f, Polynomial.map_C, hcc]
  rw [hmap] at hg d2
  rw [natDegree_map'] at d1 d2
  refine ⟨p', q' - Polynomial.C c0, d1, d2, hg, ?_, ?_⟩
  · intro j
    rw [hp', pD_coeff, hq1, Polynomial.coeff_divX, hδ]
    simp [hAb]
  · intro i hi
    have hz : constantCoeff (q.coeff 0) = 0 := by rw [hq0, hPT]; simp [hAb]
    have hd : constantCoeff δ = 0 := by rw [hδ]; simp [hAb]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero, hq', Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, map_sub, map_mul, hPmod _ (by omega), mul_zero, sub_zero, hq0', qD_coeff]
    simp only [map_add, map_sub, map_mul, hAb, hz, hd, zero_mul, add_zero, map_ofNat, hq1,
      Polynomial.coeff_divX]
    rcases i with _ | i
    · simp
    · simp; ring

/-- Integral members of `G T` satisfy the limiting graph equations. -/
theorem graphS [CharZero k] {α : ℕ → k} (ha : Function.Injective (nd K α)) (h0 : ∀ i, nd K α i ≠ 0)
    {G : Finset ℕ → Submodule K (ℕ → K × K)} (hG : Spaces (nd K α) G) :
    ∀ (m : ℕ) (T : Finset ℕ), T.card = m + 2 → ∀ p q : Polynomial k⟦X⟧, p.natDegree ≤ m →
      q.natDegree ≤ m → ptK (nd K α) T (p.map (algebraMap _ K)) (q.map (algebraMap _ K)) ∈ G T →
      constantCoeff (q.coeff 0) = 0 ∧ ∀ i < m, constantCoeff (q.coeff (i + 1)) =
        ∑ j ∈ range m, (Mat m i j : k) * constantCoeff (p.coeff j) := by
  intro m
  induction m with
  | zero =>
    intro T hT p q hp hq h
    exact ⟨const_zero ha hG hT hp hq h, fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro T hT p q hp hq h
    refine ⟨const_zero ha hG hT hp hq h, ?_⟩
    obtain ⟨b, hb⟩ : T.Nonempty := card_pos.1 (by omega)
    obtain ⟨p', q', hp', hq', hmem, e1, e2⟩ := step ha h0 hG hT hb hp hq h
    have hi := (ih (T.erase b) (by rw [card_erase_of_mem hb]; omega) p' q' hp' hq' hmem).2
    have hqz : ∀ j, m + 1 < j → constantCoeff (q.coeff j) = 0 := fun j hj => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    refine graph m (fun i => constantCoeff (q.coeff (i + 1))) (fun j => constantCoeff (p.coeff j)) ?_
    intro i him
    have e3 : constantCoeff (q'.coeff (i + 1)) =
        ∑ j ∈ range m, (Mat m i j : k) * constantCoeff (p'.coeff j) := by
      rcases (show i < m ∨ i = m by omega) with h | rfl
      · exact hi i h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
        exact (sum_eq_zero fun j _ => by rw [Mat_zero (Or.inl le_rfl)]; simp).symm
    rw [e2 i (by omega)] at e3
    simp only [e1, mul_neg, sum_neg_distrib] at e3
    have e4 : (if i + 1 < m + 1 then constantCoeff (q.coeff (i + 1 + 1)) else 0) =
        constantCoeff (q.coeff (i + 2)) := by
      split_ifs with c
      · rfl
      · exact (hqz _ (by omega)).symm
    have e5 : (if 0 < i then constantCoeff (q.coeff (i - 1 + 1)) else 0) =
        if 0 < i then constantCoeff (q.coeff i) else 0 := by
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rfl
    rw [e4, e5]
    linear_combination -e3

end

end DW.Limit
