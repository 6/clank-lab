import Charge

/-! The axial and flavour rotations of Section 2 of the paper. They are
automorphisms of the quasi-local algebra that fix every bond, commute with
the dynamics and rotate the ordered fields in planes. -/
namespace NJL.Model
open Filter Topology Matrix NJL.Dynamics
open scoped Kronecker
noncomputable section

def axial : Internal := γ₅ ⊗ₖ (1 : Flavour)
/-- Half a Pauli matrix on flavour. Index 0 is half the number operator. -/
def spin (a : Fin 4) : Internal := (1 : Dirac) ⊗ₖ ((1/2 : ℂ) • τ a)

theorem axial_star : axialᴴ = axial := by
  have h : γ₅ᴴ = γ₅ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ₅]
  rw [axial, conjTranspose_kronecker, h, conjTranspose_one]

theorem spin_star (a : Fin 4) : (spin a)ᴴ = spin a := by
  rw [spin, conjTranspose_kronecker, conjTranspose_smul, τ_star, conjTranspose_one]
  simp

theorem kron (D : Dirac) (T : Flavour) (x y : Site) : bilinear D T x y = quad (D ⊗ₖ T) x y :=
  bilinear_eq D T x y

theorem bilinear_smul (c : ℂ) (D : Dirac) (T : Flavour) (x y : Site) :
    bilinear (c • D) T x y = c • bilinear D T x y := by
  rw [kron, kron, smul_kronecker, quad_smul]

theorem bilinear_smul_right (c : ℂ) (D : Dirac) (T : Flavour) (x y : Site) :
    bilinear D (c • T) x y = c • bilinear D T x y := by
  rw [kron, kron, kronecker_smul, quad_smul]

theorem charge_axial (D : Dirac) (T : Flavour) {n : ℕ} {x y : Site} (hx : x ∈ cube n)
    (hy : y ∈ cube n) :
    ad (charge axial n) (bilinear D T x y) = bilinear (γ₅ * D - D * γ₅) T x y := by
  rw [kron, charge_quad axial_star _ hx hy, kron, axial, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, mul_one]
  congr 1
  ext p q; simp [sub_mul]

theorem charge_spin (a : Fin 4) (D : Dirac) (T : Flavour) {n : ℕ} {x y : Site} (hx : x ∈ cube n)
    (hy : y ∈ cube n) : ad (charge (spin a) n) (bilinear D T x y) =
      bilinear D ((1/2 : ℂ) • (τ a * T - T * τ a)) x y := by
  rw [kron, charge_quad (spin_star a) _ hx hy, kron, spin, ← mul_kronecker_mul,
    ← mul_kronecker_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  congr 1
  ext p q; simp [mul_sub]

/-! ## Axial rotation: (S_j, P_j) turns by twice the angle -/

theorem axial_S (j : Fin 4) {n : ℕ} {x : Site} (hx : x ∈ cube n) :
    ad (charge axial n) (S j x) = (Complex.I * (2:ℝ)) • P j x := by
  rw [S, charge_axial _ _ hx hx, P, ← bilinear_smul]
  congr 1
  ext a b; fin_cases a <;> fin_cases b <;> simp [γ₀, γ₅] <;> ring_nf <;> simp

theorem axial_P (j : Fin 4) {n : ℕ} {x : Site} (hx : x ∈ cube n) :
    ad (charge axial n) (P j x) = (-(Complex.I * (2:ℝ))) • S j x := by
  rw [P, charge_axial _ _ hx hx, S, ← bilinear_smul]
  congr 1
  ext a b; fin_cases a <;> fin_cases b <;> simp [γ₀, γ₅] <;> ring_nf

/-- A common axial rotation of both flavours. -/
theorem axial_rotates (j : Fin 4) (x : Site) (t : ℝ) :
    rot axial axial_star t (S j x) =
        (Real.cos (2*t) : ℂ) • S j x - (Real.sin (2*t) : ℂ) • P j x ∧
    rot axial axial_star t (P j x) =
        (Real.cos (2*t) : ℂ) • P j x + (Real.sin (2*t) : ℂ) • S j x := by
  obtain ⟨m, hm⟩ := in_cube {x}
  have hx : ∀ n ≥ m, x ∈ cube n := fun n hn => cube_mono hn (hm (Finset.mem_singleton_self x))
  have h1 : ∀ᶠ n in atTop, ad (charge axial n) (S j x) = (Complex.I * (2:ℝ)) • P j x :=
    (eventually_ge_atTop m).mono fun n hn => axial_S j (hx n hn)
  have h2 : ∀ᶠ n in atTop, ad (charge axial n) (P j x) = (-(Complex.I * (2:ℝ))) • S j x :=
    (eventually_ge_atTop m).mono fun n hn => axial_P j (hx n hn)
  refine ⟨rot_plane axial_star h1 h2 t, ?_⟩
  have h := rot_plane axial_star (w := -2) (h2.mono fun n hn => hn.trans (by push_cast; ring_nf))
    (h1.mono fun n hn => hn.trans (by push_cast; ring_nf)) t
  rw [h, neg_mul, Real.cos_neg, Real.sin_neg]
  push_cast; module

/-! ## Flavour rotations -/

/-- Brackets of half Pauli matrices about axes 3 and 1. -/
theorem pauli :
    (1/2:ℂ) • (τ 3 * τ 1 - τ 1 * τ 3) = Complex.I • τ 2 ∧
    (1/2:ℂ) • (τ 3 * τ 2 - τ 2 * τ 3) = (-Complex.I) • τ 1 ∧
    (1/2:ℂ) • (τ 1 * τ 2 - τ 2 * τ 1) = Complex.I • τ 3 ∧
    (1/2:ℂ) • (τ 1 * τ 3 - τ 3 * τ 1) = (-Complex.I) • τ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [τ] <;> ring_nf

theorem spin_plane (a : Fin 4) {b c : Fin 4}
    (h1 : (1/2:ℂ) • (τ a * τ b - τ b * τ a) = Complex.I • τ c)
    (h2 : (1/2:ℂ) • (τ a * τ c - τ c * τ a) = (-Complex.I) • τ b) (D : Dirac) (x : Site) (t : ℝ) :
    rot (spin a) (spin_star a) t (bilinear D (τ b) x x) =
      (Real.cos t : ℂ) • bilinear D (τ b) x x - (Real.sin t : ℂ) • bilinear D (τ c) x x ∧
    rot (spin a) (spin_star a) t (bilinear D (τ c) x x) =
      (Real.cos t : ℂ) • bilinear D (τ c) x x + (Real.sin t : ℂ) • bilinear D (τ b) x x := by
  obtain ⟨m, hm⟩ := in_cube {x}
  have hx : ∀ n ≥ m, x ∈ cube n := fun n hn => cube_mono hn (hm (Finset.mem_singleton_self x))
  have e1 : ∀ᶠ n in atTop, ad (charge (spin a) n) (bilinear D (τ b) x x) =
      Complex.I • bilinear D (τ c) x x := (eventually_ge_atTop m).mono fun n hn => by
    rw [charge_spin a _ _ (hx n hn) (hx n hn), h1, bilinear_smul_right]
  have e2 : ∀ᶠ n in atTop, ad (charge (spin a) n) (bilinear D (τ c) x x) =
      (-Complex.I) • bilinear D (τ b) x x := (eventually_ge_atTop m).mono fun n hn => by
    rw [charge_spin a _ _ (hx n hn) (hx n hn), h2, bilinear_smul_right]
  constructor
  · have h := rot_plane (spin_star a) (w := 1) (e1.mono fun n hn => hn.trans (by simp))
      (e2.mono fun n hn => hn.trans (by simp)) t
    rwa [one_mul] at h
  · have h := rot_plane (spin_star a) (w := -1) (e2.mono fun n hn => hn.trans (by simp))
      (e1.mono fun n hn => hn.trans (by simp)) t
    rw [h, neg_one_mul, Real.cos_neg, Real.sin_neg]
    push_cast; module

theorem spin_fixes (a : Fin 4) {T : Flavour} (h : τ a * T = T * τ a) (D : Dirac) (x : Site)
    (t : ℝ) : rot (spin a) (spin_star a) t (bilinear D T x x) = bilinear D T x x := by
  obtain ⟨m, hm⟩ := in_cube {x}
  have hx : ∀ n ≥ m, x ∈ cube n := fun n hn => cube_mono hn (hm (Finset.mem_singleton_self x))
  refine rot_fixed _ ((eventually_ge_atTop m).mono fun n hn => ?_) t
  rw [charge_spin a _ _ (hx n hn) (hx n hn), h, sub_self, smul_zero]
  simp [bilinear]

/-! ## The Hamiltonian is fixed -/

theorem bilinear_zero (D : Dirac) (x y : Site) : bilinear D 0 x y = 0 := by
  have h := bilinear_smul_right 0 D 0 x y
  rwa [zero_smul, zero_smul] at h

theorem bilinear_zero_left (T : Flavour) (x y : Site) : bilinear 0 T x y = 0 := by
  have h := bilinear_smul 0 0 T x y
  rwa [zero_smul, zero_smul] at h

section general
variable {A : Type} [CStarAlgebra A]

/-- A pair rotating in a plane at two commuting places conserves the
sum of products. The order of the factors is kept. -/
theorem pair_invariant {Q a b a' b' : A} {c : ℂ} (h1 : ad Q a = c • b) (h2 : ad Q b = (-c) • a)
    (h3 : ad Q a' = c • b') (h4 : ad Q b' = (-c) • a') : ad Q (a * a' + b * b') = 0 := by
  rw [map_add, ad_mul, ad_mul, h1, h2, h3, h4]
  rw [neg_smul, neg_smul, neg_mul, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm]
  abel

theorem ad_sum_add {I : Type} {s : Finset I} {Q : A} {f g : I → A}
    (h1 : ad Q (∑ i ∈ s, f i) = 0) (h2 : ad Q (∑ i ∈ s, g i) = 0) :
    ad Q (∑ i ∈ s, (f i + g i)) = 0 := by
  rw [Finset.sum_add_distrib, map_add, h1, h2, add_zero]

theorem ad_fixes {T : A ≃⋆ₐ[ℂ] A} {H : A} (h : T H = H) (X : A) : T (ad H X) = ad H (T X) := by
  rw [ad_apply, ad_apply, map_sub, map_mul, map_mul, h]

/-- An automorphism that fixes the Hamiltonian commutes with its evolution. -/
theorem evolve_symmetry {T : A ≃⋆ₐ[ℂ] A} {H : selfAdjoint A} (h : T (H : A) = H) (t : ℝ) (X : A) :
    T (evolve H t X) = evolve H t (T X) := by
  have pow : ∀ k, T ((ad (H : A) ^ k) X) = (ad (H : A) ^ k) (T X) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change T (ad (H : A) ((ad (H : A) ^ k) X)) = ad (H : A) ((ad (H : A) ^ k) (T X))
      rw [ad_fixes h, ih]
  have cont : Continuous T := (Isometry.of_dist_eq (Limit.dist_map T)).continuous
  have m := (series H t X).map (T : A →+ A) cont
  refine m.unique ((series H t (T X)).congr_fun fun k => ?_)
  change T _ = _
  rw [map_smul, pow]

end general

theorem hop_axial (r : Fin 3) {n : ℕ} {x y : Site} (hx : x ∈ cube n) (hy : y ∈ cube n) :
    ad (charge axial n) (bilinear (α r) 1 x y) = 0 := by
  rw [charge_axial _ _ hx hy, (gamma_α r).2, sub_self, bilinear_zero_left]

theorem hop_spin (a : Fin 4) (r : Fin 3) {n : ℕ} {x y : Site} (hx : x ∈ cube n)
    (hy : y ∈ cube n) : ad (charge (spin a) n) (bilinear (α r) 1 x y) = 0 := by
  rw [charge_spin a _ _ hx hy, mul_one, one_mul, sub_self, smul_zero, bilinear_zero]

theorem ad_bond {Q : CAR} {κ g s : ℝ} {r : Fin 3} {x y : Site}
    (h1 : ad Q (bilinear (α r) 1 x y) = 0) (h2 : ad Q (bilinear (α r) 1 y x) = 0)
    (h3 : ad Q (∑ j, (S j x * S j y + P j x * P j y)) = 0) : ad Q (bond κ g s r x y) = 0 := by
  rw [bond, map_sub, map_smul, map_smul, map_sub, h1, h2, h3]
  simp

theorem bond_axial (κ g s : ℝ) (r : Fin 3) {n : ℕ} {x y : Site} (hx : x ∈ cube n)
    (hy : y ∈ cube n) : ad (charge axial n) (bond κ g s r x y) = 0 := by
  refine ad_bond (hop_axial r hx hy) (hop_axial r hy hx) ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => pair_invariant (axial_S j hx) (axial_P j hx)
    (axial_S j hy) (axial_P j hy)

/-- Σⱼ (Ψ† D τⱼ Ψ)(x) (Ψ† D τⱼ Ψ)(y) is conserved. Two flavour components
rotate and the other two are fixed. -/
theorem products_spin (a : Fin 4) {b c d e : Fin 4}
    (all : ∀ f : Fin 4 → CAR, ∑ j, f j = f d + f e + (f b + f c))
    (hd : τ a * τ d = τ d * τ a) (he : τ a * τ e = τ e * τ a)
    (h1 : (1/2:ℂ) • (τ a * τ b - τ b * τ a) = Complex.I • τ c)
    (h2 : (1/2:ℂ) • (τ a * τ c - τ c * τ a) = (-Complex.I) • τ b)
    (D : Dirac) {F : Fin 4 → Site → CAR} (hF : ∀ j z, F j z = bilinear D (τ j) z z)
    {n : ℕ} {x y : Site} (hx : x ∈ cube n) (hy : y ∈ cube n) :
    ad (charge (spin a) n) (∑ j, F j x * F j y) = 0 := by
  have fix {z : Site} (hz : z ∈ cube n) {f : Fin 4} (hf : τ a * τ f = τ f * τ a) :
      ad (charge (spin a) n) (bilinear D (τ f) z z) = 0 := by
    rw [charge_spin a _ _ hz hz, hf, sub_self, smul_zero, bilinear_zero]
  have one {z : Site} (hz : z ∈ cube n) :
      ad (charge (spin a) n) (bilinear D (τ b) z z) = Complex.I • bilinear D (τ c) z z := by
    rw [charge_spin a _ _ hz hz, h1, bilinear_smul_right]
  have two {z : Site} (hz : z ∈ cube n) :
      ad (charge (spin a) n) (bilinear D (τ c) z z) = (-Complex.I) • bilinear D (τ b) z z := by
    rw [charge_spin a _ _ hz hz, h2, bilinear_smul_right]
  have const {f : Fin 4} (hf : τ a * τ f = τ f * τ a) :
      ad (charge (spin a) n) (bilinear D (τ f) x x * bilinear D (τ f) y y) = 0 := by
    rw [ad_mul, fix hx hf, fix hy hf, zero_mul, mul_zero, add_zero]
  rw [all]
  simp only [hF]
  rw [map_add, map_add, const hd, const he, pair_invariant (one hx) (two hx) (one hy) (two hy),
    add_zero, add_zero]

theorem bond_spin (a : Fin 4) (κ g s : ℝ) (r : Fin 3) {n : ℕ} {x y : Site}
    (tS : ad (charge (spin a) n) (∑ j, S j x * S j y) = 0)
    (tP : ad (charge (spin a) n) (∑ j, P j x * P j y) = 0)
    (hx : x ∈ cube n) (hy : y ∈ cube n) :
    ad (charge (spin a) n) (bond κ g s r x y) = 0 :=
  ad_bond (hop_spin a r hx hy) (hop_spin a r hy hx) (ad_sum_add tS tP)

theorem commuting (a j : Fin 4) (h : j = 0 ∨ j = a) : τ a * τ j = τ j * τ a := by
  rcases h with rfl | rfl
  · change τ a * 1 = 1 * τ a
    rw [mul_one, one_mul]
  · rfl

theorem bond_spin_three (κ g s : ℝ) (r : Fin 3) {n : ℕ} {x y : Site} (hx : x ∈ cube n)
    (hy : y ∈ cube n) : ad (charge (spin 3) n) (bond κ g s r x y) = 0 := by
  have all (f : Fin 4 → CAR) : ∑ j, f j = f 0 + f 3 + (f 1 + f 2) := by
    rw [Fin.sum_univ_four]; abel
  have total (D : Dirac) {F : Fin 4 → Site → CAR} (hF : ∀ j z, F j z = bilinear D (τ j) z z) :=
    products_spin 3 all (commuting 3 0 (Or.inl rfl)) (commuting 3 3 (Or.inr rfl))
      pauli.1 pauli.2.1 D hF hx hy
  exact bond_spin 3 κ g s r (total γ₀ fun _ _ => rfl)
    (total (Complex.I • (γ₀ * γ₅)) fun _ _ => rfl) hx hy

theorem bond_spin_one (κ g s : ℝ) (r : Fin 3) {n : ℕ} {x y : Site} (hx : x ∈ cube n)
    (hy : y ∈ cube n) : ad (charge (spin 1) n) (bond κ g s r x y) = 0 := by
  have all (f : Fin 4 → CAR) : ∑ j, f j = f 0 + f 1 + (f 2 + f 3) := by
    rw [Fin.sum_univ_four]; abel
  have total (D : Dirac) {F : Fin 4 → Site → CAR} (hF : ∀ j z, F j z = bilinear D (τ j) z z) :=
    products_spin 1 all (commuting 1 0 (Or.inl rfl)) (commuting 1 1 (Or.inr rfl))
      pauli.2.2.1 pauli.2.2.2 D hF hx hy
  exact bond_spin 1 κ g s r (total γ₀ fun _ _ => rfl)
    (total (Complex.I • (γ₀ * γ₅)) fun _ _ => rfl) hx hy

/-- The charge generates a symmetry of every bond. -/
def Conserved (G : Internal) (κ g : ℝ) : Prop :=
  ∀ s r n x y, x ∈ cube n → y ∈ cube n → ad (charge G n) (bond κ g s r x y) = 0

theorem conserved (κ g : ℝ) :
    Conserved axial κ g ∧ Conserved (spin 3) κ g ∧ Conserved (spin 1) κ g :=
  ⟨fun s r _ _ _ hx hy => bond_axial κ g s r hx hy,
    fun s r _ _ _ hx hy => bond_spin_three κ g s r hx hy,
    fun s r _ _ _ hx hy => bond_spin_one κ g s r hx hy⟩

/-- A conserved rotation fixes each torus Hamiltonian and commutes with
the infinite-volume time evolution. -/
theorem rot_symmetry {G : Internal} (hG : Gᴴ = G) {κ g : ℝ} (h : Conserved G κ g) (u : ℝ) :
    (∀ L, rot G hG u (torusEnergy κ g L) = torusEnergy κ g L) ∧
    ∀ β : ℝ → CAR ≃⋆ₐ[ℂ] CAR,
      (∀ t X, Tendsto (fun L => evolve ((system κ g).H L) t X) atTop (𝓝 (β t X))) →
      ∀ t X, rot G hG u (β t X) = β t (rot G hG u X) := by
  have fix : ∀ L, rot G hG u (torusEnergy κ g L) = torusEnergy κ g L := by
    intro L
    rw [torusEnergy, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => rot_fixed hG ?_ u
    obtain ⟨m, hm⟩ := in_cube {x, wrap L r x}
    exact (eventually_ge_atTop m).mono fun n hn => h _ _ _ _ _
      (cube_mono hn (hm (by simp))) (cube_mono hn (hm (by simp)))
  refine ⟨fix, fun β hβ t X => ?_⟩
  have cont : Continuous (rot G hG u) :=
    (Isometry.of_dist_eq (Limit.dist_map (rot G hG u))).continuous
  refine tendsto_nhds_unique ((cont.tendsto _).comp (hβ t X)) ((hβ t (rot G hG u X)).congr ?_)
  exact fun L => (evolve_symmetry (H := (system κ g).H L) (fix L) t X).symm

#print axioms conserved
#print axioms rot_symmetry
#print axioms axial_rotates
#print axioms spin_plane
#print axioms spin_fixes
end
end NJL.Model
