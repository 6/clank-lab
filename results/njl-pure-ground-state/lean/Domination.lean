import Trial

/-! Finite-volume properties of the trial states. They are states, invariant
under the shifts, their scalar mean is bounded below by the order in the torus
ground state ρ, and on local positive observables they are at most 81 ρ up to
an error of the order of one over the volume. -/
namespace NJL.Model
open Filter Topology Choquet
open scoped ComplexOrder
noncomputable section

/-! ## States -/

section
variable {E : Type} [CStarAlgebra E] {φ : E →L[ℂ] ℂ}

theorem state_value (h : φ ∈ stateSet E) (A : E) :
    0 ≤ (φ (star A * A)).re ∧ φ (star A * A) = ((φ (star A * A)).re : ℂ) := by
  have := Complex.le_def.mp (h.2 A)
  exact ⟨this.1, Complex.ext rfl (by simpa using this.2.symm)⟩

theorem state_norm (h : φ ∈ stateSet E) (A : E) : |(φ A).re| ≤ 2 * ‖A‖ :=
  (Complex.abs_re_le_norm _).trans (state_bound h A)

section
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- φ(D* X* X D) ≤ K² φ(D* D) when ‖X‖ ≤ K. -/
theorem state_sandwich (h : φ ∈ stateSet E) {X : E} {K : ℝ} (hX : ‖X‖ ≤ K) (D : E) :
    (φ (star (X * D) * (X * D))).re ≤ K ^ 2 * (φ (star D * D)).re := by
  have sa : IsSelfAdjoint (star X * X) := IsSelfAdjoint.star_mul_self X
  have := sa.le_algebraMap_norm_self
  rw [← sub_nonneg] at this
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp this
  have p := (state_value h (b * D)).1
  have e : star (b * D) * (b * D) = ((‖X‖ * ‖X‖ : ℝ) : ℂ) • (star D * D) - star (X * D) * (X * D) := by
    calc _ = star D * (star b * b) * D := by rw [star_mul]; simp only [mul_assoc]
      _ = _ := by
        rw [← hb, CStarRing.norm_star_mul_self, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
          mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, star_mul]
        simp only [mul_assoc]
  rw [e, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at p
  refine p.trans (mul_le_mul_of_nonneg_right ?_ (state_value h D).1)
  rw [sq]
  exact mul_le_mul hX hX (norm_nonneg _) ((norm_nonneg _).trans hX)
end

/-- Replacing D X by X D costs the commutator. -/
theorem state_commute (h : φ ∈ stateSet E) {X D : E} {K ε : ℝ} (sX : star X = X) (hX : ‖X‖ ≤ K)
    (he : ‖D * X - X * D‖ ≤ ε) :
    (φ (X * (star D * D) * X)).re ≤ K ^ 2 * (φ (star D * D)).re + 4 * (K * ‖D‖) * ε := by
  have hK := (norm_nonneg _).trans hX
  have h1 := state_sandwich h hX D
  have e : X * (star D * D) * X = star (X * D) * (X * D) +
      (star (X * D) * (D * X - X * D) + star (D * X - X * D) * (D * X)) := by
    simp only [star_mul, star_sub, sX, mul_sub, sub_mul, mul_assoc]; abel
  have n1 : ‖star (X * D) * (D * X - X * D)‖ ≤ K * ‖D‖ * ε := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ he (norm_nonneg _) (by positivity))
    rw [norm_star]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  have n2 : ‖star (D * X - X * D) * (D * X)‖ ≤ K * ‖D‖ * ε := by
    rw [mul_comm (K * ‖D‖)]
    refine (norm_mul_le _ _).trans (mul_le_mul (by rwa [norm_star]) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans he))
    rw [mul_comm K]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  have b := (le_abs_self _).trans (state_norm h
    (star (X * D) * (D * X - X * D) + star (D * X - X * D) * (D * X)))
  have t := norm_add_le (star (X * D) * (D * X - X * D)) (star (D * X - X * D) * (D * X))
  rw [e, map_add, Complex.add_re]
  linarith
end

/-! ## The trial state -/

theorem weight_real (κ g : ℝ) (L : ℕ) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ 81 ∧ weightOf κ g L = (d : ℂ) := by
  have st := torusState_mem κ g L
  have sX := multiplier_star L
  have v := state_value st (multiplier L)
  rw [sX] at v
  refine ⟨_, ?_, ?_, v.2⟩
  · have sY : star (scalarMean L + pseudoMean L) = scalarMean L + pseudoMean L := by
      rw [star_add, scalarMean, pseudoMean, torusMean_star (S_star 1), torusMean_star (P_star 2)]
    have p := (state_value st (scalarMean L + pseudoMean L)).1
    rw [sY] at p
    have m := congrArg Complex.re (moments κ g L).1
    rw [Complex.add_re, Complex.one_re] at m
    change (torusState κ g L (multiplier L * multiplier L)).re = _ at m
    linarith
  · have h := state_sandwich st (multiplier_norm L) 1
    rw [mul_one, sX, star_one, mul_one, st.1, Complex.one_re] at h
    linarith

theorem trial_mem (κ g : ℝ) (L : ℕ) : trialState κ g L ∈ States := by
  obtain ⟨d, h1, _, e⟩ := weight_real κ g L
  have d0 : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine ⟨?_, fun A => ?_⟩
  · rw [trial_apply, mul_one]
    change weightOf κ g L / _ = 1
    rw [e, div_self d0]
  · rw [trial_apply, e, div_eq_mul_inv]
    refine mul_nonneg ?_ ?_
    · have := (torusState_mem κ g L).2 (A * multiplier L)
      rw [star_mul, multiplier_star] at this
      simpa only [mul_assoc] using this
    · rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)

/-- A symmetry that fixes X fixes the trial state. -/
theorem trial_invariant {κ g : ℝ} {L : ℕ} {σ : CAR ≃⋆ₐ[ℂ] CAR} (h : Symmetry κ g L σ)
    (hX : σ (multiplier L) = multiplier L) (A : CAR) :
    trialState κ g L (σ A) = trialState κ g L A := by
  rw [trial_apply, trial_apply, ← h.state (multiplier L * A * multiplier L), map_mul σ,
    map_mul σ, hX]

theorem shift_multiplier {L : ℕ} {r : Fin 3} {σ : CAR ≃⋆ₐ[ℂ] CAR} (h : IsShift L r σ) :
    σ (multiplier L) = multiplier L := by
  have f := (torus_shift_fixes h).2.2
  have h1 : σ (scalarMean L) = scalarMean L := f γ₀ (τ 1)
  have h2 : σ (pseudoMean L) = pseudoMean L := f (Complex.I • (γ₀ * γ₅)) (τ 2)
  rw [multiplier, map_add, map_add, map_one, h1, h2]

/-- A function on the torus that no step changes is constant. -/
theorem torus_constant {M : Type} {L : ℕ} {f : Site → M}
    (h : ∀ r, ∀ x ∈ torus L, f (wrap L r x) = f x) {x y : Site} (hx : x ∈ torus L)
    (hy : y ∈ torus L) : f x = f y := by
  have line (r : Fin 3) (z : Site) (hz : z ∈ torus L) :
      f z = f (Function.update z r (-(L:ℤ) + 1)) := by
    have z1 := mem_torus.mp hz
    have key (k : ℕ) : -(L:ℤ) + 1 + k ≤ L →
        f (Function.update z r (-(L:ℤ) + 1 + k)) = f (Function.update z r (-(L:ℤ) + 1)) := by
      induction k with
      | zero => intro _; rw [Nat.cast_zero, add_zero]
      | succ k ih =>
        intro hk
        push_cast at hk
        have m : Function.update z r (-(L:ℤ) + 1 + k) ∈ torus L := mem_torus.mpr fun i => by
          rcases eq_or_ne i r with rfl | ne
          · rw [Function.update_self]; omega
          · rw [Function.update_of_ne ne]; exact z1 i
        rw [← ih (by omega), ← h r _ m]
        congr 1
        have ne : -(L:ℤ) + 1 + k ≠ L := by omega
        simp only [wrap, Function.update_self, Function.update_idem, ite_eq_right ne]
        push_cast; ring_nf
    have e := key (z r - (-(L:ℤ) + 1)).toNat (by have := z1 r; omega)
    rw [← e]
    congr 1
    have : -(L:ℤ) + 1 + ((z r - (-(L:ℤ) + 1)).toNat : ℤ) = z r := by have := z1 r; omega
    rw [this, Function.update_eq_self]
  have corner (z : Site) (hz : z ∈ torus L) : f z = f fun _ => -(L:ℤ) + 1 := by
    have up {w : Site} (hw : w ∈ torus L) (r : Fin 3) :
        Function.update w r (-(L:ℤ) + 1) ∈ torus L := mem_torus.mpr fun i => by
      have := mem_torus.mp hw
      rcases eq_or_ne i r with rfl | ne
      · rw [Function.update_self]; have := this i; omega
      · rw [Function.update_of_ne ne]; exact this i
    rw [line 0 z hz, line 1 _ (up hz 0), line 2 _ (up (up hz 0) 1)]
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  rw [corner x hx, corner y hy]

/-- The scalar field has the same expectation at every site of the torus. -/
theorem trial_site (κ g : ℝ) {L : ℕ} {x : Site} (hx : x ∈ torus L) :
    trialState κ g L (S 1 x) = trialState κ g L (scalarMean L) := by
  have step (r : Fin 3) (y : Site) (hy : y ∈ torus L) :
      trialState κ g L (S 1 (wrap L r y)) = trialState κ g L (S 1 y) := by
    obtain ⟨σ, hσ, sym⟩ := shift_symmetry κ g L r
    rw [← trial_invariant sym (shift_multiplier hσ) (S 1 y)]
    exact congrArg _ ((torus_shift_fixes hσ).2.1 γ₀ (τ 1) y hy).symm
  have c : ((torus L).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hx)
  rw [scalarMean, torusMean, map_smul, map_sum,
    Finset.sum_congr rfl fun y hy => torus_constant (f := fun y => trialState κ g L (S 1 y)) step hy hx,
    Finset.sum_const, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ c]

/-- Order in ρ bounds the scalar mean of the trial state from below. -/
theorem trial_lower {κ g c w : ℝ} {L : ℕ} (hc : 0 < c) (hw : c < w)
    (order : torusState κ g L (scalarMean L * scalarMean L) = (w : ℂ)) {x : Site} (hx : x ∈ torus L) :
    2 * c / 81 ≤ (trialState κ g L (S 1 x)).re := by
  obtain ⟨d, h1, h2, e⟩ := weight_real κ g L
  rw [trial_site κ g hx, trial_apply, (moments κ g L).2, order, e]
  have : (2 * (w:ℂ) / d).re = 2 * w / d := by
    rw [show 2 * (w:ℂ) / d = ((2 * w / d : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [this]
  exact (div_le_div_of_nonneg_left (by positivity) (by linarith) h2).trans
    (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-! ## Domination -/

theorem average_commutator {A I : Type} [CStarAlgebra A] [DecidableEq I] {F : I → A} {D : A}
    {s : Finset I} (far : ∀ x ∉ s, F x * D = D * F x) (t : Finset I) (c : ℂ) :
    D * (c • ∑ x ∈ t, F x) - (c • ∑ x ∈ t, F x) * D = c • ∑ x ∈ t ∩ s, (D * F x - F x * D) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  congr 1
  refine (Finset.sum_subset Finset.inter_subset_left fun x hx hs => ?_).symm
  rw [far x fun h => hs (Finset.mem_inter.mpr ⟨hx, h⟩), sub_self]

theorem mean_commutator {F : Site → CAR} {M : ℝ} (hF : ∀ x, ‖F x‖ ≤ M) {D : CAR} {s : Finset Site}
    (far : ∀ x ∉ s, F x * D = D * F x) (L : ℕ) :
    ‖D * torusMean F L - torusMean F L * D‖ ≤ ((torus L).card : ℝ)⁻¹ * (s.card * (2 * M * ‖D‖)) := by
  classical
  have e : D * torusMean F L - torusMean F L * D =
      ((torus L).card : ℂ)⁻¹ • ∑ x ∈ torus L ∩ s, (D * F x - F x * D) := average_commutator far _ _
  have hM := (norm_nonneg _).trans (hF 0)
  rw [e, norm_smul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have t (x : Site) : ‖D * F x - F x * D‖ ≤ 2 * M * ‖D‖ := by
    have h1 := norm_sub_le (D * F x) (F x * D)
    have h2 := (norm_mul_le D (F x)).trans (mul_le_mul_of_nonneg_left (hF x) (norm_nonneg D))
    have h3 := (norm_mul_le (F x) D).trans (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg D))
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => t x).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

theorem torus_large : Tendsto (fun L : ℕ => ((torus L).card : ℝ)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun L => ?_) tendsto_id))
  rw [torus, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ioc]
  have : ((L:ℤ) - -(L:ℤ)).toNat = 2 * L := by omega
  rw [this]
  change L ≤ _
  nlinarith [Nat.zero_le L, Nat.zero_le (L^2), Nat.le_self_pow (n := 3) (by norm_num) (2*L)]

/-- X asymptotically commutes with every local observable. -/
theorem multiplier_central {D : CAR} {s : Finset Site} (hD : Supported s D) :
    Tendsto (fun L => ‖D * multiplier L - multiplier L * D‖) atTop (𝓝 0) := by
  have far (B : Dirac) (T : Flavour) (x : Site) (hx : x ∉ s) :
      bilinear B T x x * D = D * bilinear B T x x := by
    rw [bilinear_eq]; exact quad_commute_far _ hx hD
  have h1 := mean_commutator (fun x => (order_norm x).1) (far γ₀ (τ 1))
  have h2 := mean_commutator (fun x => (order_norm x).2.2.2) (far (Complex.I • (γ₀ * γ₅)) (τ 2))
  have lim := (torus_large.mul_const ((s.card : ℝ) * (2 * 4 * ‖D‖))).add
    (torus_large.mul_const ((s.card : ℝ) * (2 * 4 * ‖D‖)))
  rw [zero_mul, add_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) lim
  have e : D * multiplier L - multiplier L * D = (D * scalarMean L - scalarMean L * D) +
      (D * pseudoMean L - pseudoMean L * D) := by
    simp only [multiplier, mul_add, add_mul, mul_one, one_mul]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h1 L) (h2 L))

/-- On D* D the trial state is at most 81 ρ plus a commutator term. -/
theorem trial_dominated (κ g : ℝ) (L : ℕ) (D : CAR) :
    (trialState κ g L (star D * D)).re ≤ 81 * (torusState κ g L (star D * D)).re +
      36 * ‖D‖ * ‖D * multiplier L - multiplier L * D‖ := by
  obtain ⟨d, h1, _, e⟩ := weight_real κ g L
  have h := state_commute (torusState_mem κ g L) (multiplier_star L) (multiplier_norm L)
    (le_refl ‖D * multiplier L - multiplier L * D‖)
  have p := (state_value (torusState_mem κ g L) (D * multiplier L)).1
  rw [star_mul, multiplier_star, ← mul_assoc, mul_assoc (multiplier L)] at p
  rw [trial_apply, e, Complex.div_ofReal_re]
  refine (div_le_self p h1).trans (h.trans_eq (by ring))

#print axioms trial_mem
#print axioms trial_lower
#print axioms multiplier_central
#print axioms trial_dominated
end
end NJL.Model
