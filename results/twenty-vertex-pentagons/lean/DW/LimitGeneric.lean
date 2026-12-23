import DW.Defs

/-! # Nodes `ε α_i` over the fraction field of `k₀⟦ε⟧` -/

open PowerSeries

namespace DW.Limit

/-- Rational functions in the variables `α_i`. -/
abbrev k0 : Type := FractionRing (MvPolynomial ℕ ℚ)

noncomputable def alpha (i : ℕ) : k0 := algebraMap (MvPolynomial ℕ ℚ) k0 (MvPolynomial.X i)

abbrev KK : Type := FractionRing k0⟦X⟧

/-- The node `ε α`. -/
noncomputable def nodeR {k : Type} [Field k] (α : ℕ → k) (i : ℕ) : k⟦X⟧ := C (α i) * X

noncomputable def node (i : ℕ) : KK := algebraMap k0⟦X⟧ KK (nodeR alpha i)

theorem alpha_inj : Function.Injective alpha := fun _ _ h =>
  MvPolynomial.X_injective (IsFractionRing.injective (MvPolynomial ℕ ℚ) k0 h)

theorem alpha_ne (i : ℕ) : alpha i ≠ 0 := by
  rw [alpha, Ne, IsFractionRing.to_map_eq_zero_iff]
  exact MvPolynomial.X_ne_zero i

theorem alpha_add_ne (i j : ℕ) : alpha i + alpha j ≠ 0 := by
  rw [alpha, alpha, ← map_add, Ne, IsFractionRing.to_map_eq_zero_iff]
  intro h
  have := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) h
  norm_num at this

instance : CharZero k0 := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial ℕ ℚ) k0)

instance : CharZero KK := by
  have : CharZero k0⟦X⟧ := charZero_of_injective_ringHom (f := (C : k0 →+* k0⟦X⟧)) C_injective
  exact charZero_of_injective_algebraMap (IsFractionRing.injective k0⟦X⟧ KK)

/-- Permuting the `α_i`. -/
noncomputable def permk (e : ℕ ≃ ℕ) : k0 ≃+* k0 :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℚ e).toRingEquiv

theorem permk_alpha (e : ℕ ≃ ℕ) (i : ℕ) : permk e (alpha i) = alpha (e i) := by
  simp [permk, alpha]

noncomputable def mapE {k : Type} [Field k] (e : k ≃+* k) : k⟦X⟧ ≃+* k⟦X⟧ :=
  RingEquiv.ofRingHom (PowerSeries.map (e : k →+* k)) (PowerSeries.map (e.symm : k →+* k))
    (by ext; simp) (by ext; simp)

noncomputable def permK (e : ℕ ≃ ℕ) : KK ≃+* KK :=
  IsFractionRing.ringEquivOfRingEquiv (mapE (permk e))

theorem permK_node (e : ℕ ≃ ℕ) (i : ℕ) : permK e (node i) = node (e i) := by
  have : mapE (permk e) (nodeR alpha i) = nodeR alpha (e i) := by
    simp [mapE, nodeR, permk_alpha]
  simp [permK, node, this]

theorem node_generic : Generic node where
  ne_zero i := by
    rw [node, Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    have := congrArg (coeff 1) h
    simp [nodeR] at this
    exact alpha_ne i this
  inj i j h := by
    have := congrArg (coeff 1) (IsFractionRing.injective k0⟦X⟧ KK h)
    simp [nodeR] at this
    exact alpha_inj this
  d_ne i j hij := by
    have e : node i + node j * (1 - 4 * node i + node i ^ 2) + node j ^ 2 * node i =
        algebraMap k0⟦X⟧ KK (C (alpha i + alpha j) * X + X ^ 2 *
          (C (alpha j) * (C (alpha i) ^ 2 * X - 4 * C (alpha i)) + C (alpha j) ^ 2 * C (alpha i) * X)) := by
      simp only [node, nodeR, map_add, map_mul, map_sub, map_pow, map_ofNat]
      ring
    rw [e, Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    have := congrArg (coeff 1) h
    rw [map_add, coeff_X_pow_mul'] at this
    simp at this
    exact alpha_add_ne i j this
  swap i j := ⟨permK (Equiv.swap i j), fun l => permK_node _ l⟩
  small := by
    let f := algebraMap k0⟦X⟧ KK
    have hf : Function.Injective f := IsFractionRing.injective k0⟦X⟧ KK
    let e : k0⟦X⟧ ≃+* f.range := 
      RingEquiv.ofBijective f.rangeRestrict
        ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
    refine ⟨f.range, k0, inferInstance, inferInstance,
      (constantCoeff (R := k0)).comp (e.symm : f.range →+* k0⟦X⟧), fun l => ⟨⟨nodeR alpha l, rfl⟩, ?_⟩⟩
    have : (⟨node l, ⟨nodeR alpha l, rfl⟩⟩ : f.range) = e (nodeR alpha l) := Subtype.ext rfl
    rw [this]
    simp [nodeR]

end DW.Limit
