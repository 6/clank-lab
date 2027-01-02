import Evolution

/-! Commutators of bilinears with one-site charges, and the resulting
rotations of the infinite system. -/
namespace NJL.Model
open Filter Topology Matrix NJL.Dynamics
noncomputable section

section general
variable {A : Type} [CStarAlgebra A]

theorem ad_mul (H X Y : A) : ad H (X * Y) = ad H X * Y + X * ad H Y := by
  simp only [ad_apply]; noncomm_ring

theorem ad_star {H : A} (h : star H = H) (X : A) : ad H (star X) = -star (ad H X) := by
  simp only [ad_apply, star_sub, star_mul, h]; abel

theorem ad_sum_left {ι : Type} (s : Finset ι) (f : ι → A) (X : A) :
    ad (∑ i ∈ s, f i) X = ∑ i ∈ s, ad (f i) X := by
  simp only [ad_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem ad_smul_left (c : ℂ) (H X : A) : ad (c • H) X = c • ad H X := by
  simp only [ad_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- A derivation acting linearly on creators u and annihilators v acts on
their bilinears by the matrix commutator. -/
theorem ad_pair {I : Type} [Fintype I] {H : A} {G : Matrix I I ℂ} {u v : I → A}
    (hu : ∀ p, ad H (u p) = ∑ q, G q p • u q) (hv : ∀ p, ad H (v p) = -∑ q, G p q • v q)
    (M : Matrix I I ℂ) : ad H (∑ p, ∑ q, M p q • (u p * v q)) =
      ∑ p, ∑ q, (G * M - M * G) p q • (u p * v q) := by
  have left : ∑ p, ∑ q, M p q • (ad H (u p) * v q) = ∑ p, ∑ q, (G * M) p q • (u p * v q) := by
    simp only [hu, Finset.sum_mul, Finset.smul_sum, mul_apply, Finset.sum_smul, smul_mul_assoc,
      smul_smul]
    calc ∑ p, ∑ q, ∑ r, (M p q * G r p) • (u r * v q)
        = ∑ p, ∑ r, ∑ q, (M p q * G r p) • (u r * v q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ r, ∑ p, ∑ q, (M p q * G r p) • (u r * v q) := Finset.sum_comm
      _ = ∑ r, ∑ q, ∑ p, (M p q * G r p) • (u r * v q) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := by simp only [mul_comm]
  have right : ∑ p, ∑ q, M p q • (u p * ad H (v q)) =
      -∑ p, ∑ q, (M * G) p q • (u p * v q) := by
    simp only [hv, mul_neg, smul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.smul_sum,
      mul_apply, Finset.sum_smul, mul_smul_comm, smul_smul, neg_inj]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have e : ad H (∑ p, ∑ q, M p q • (u p * v q)) =
      ∑ p, ∑ q, M p q • (ad H (u p) * v q) + ∑ p, ∑ q, M p q • (u p * ad H (v q)) := by
    simp only [map_sum, map_smul, ad_mul, smul_add, Finset.sum_add_distrib]
  rw [e, left, right, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [Matrix.sub_apply, sub_smul]

/-- Eigenvectors of the commutator evolve by a phase. -/
theorem evolve_eigen {H : selfAdjoint A} {X : A} {w : ℂ} (h : ad (H : A) X = w • X) (t : ℝ) :
    evolve H t X = Complex.exp (Complex.I * t * w) • X := by
  have pow : ∀ k, (ad (H : A) ^ k) X = w ^ k • X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ad (H : A) ((ad (H : A) ^ k) X) = _
      rw [ih, map_smul, h, smul_smul, pow_succ]
  refine (series H t X).unique ?_
  have e := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.I * t * w)).smul_const X
  rw [← Complex.exp_eq_exp_ℂ] at e
  refine e.congr_fun fun k => ?_
  rw [pow, smul_smul, mul_pow _ w, smul_eq_mul, mul_assoc]

/-- Two observables exchanged by the commutator rotate in their plane. -/
theorem evolve_plane {H : selfAdjoint A} {X Y : A} {w : ℝ}
    (hx : ad (H : A) X = (Complex.I * w) • Y) (hy : ad (H : A) Y = (-(Complex.I * w)) • X)
    (t : ℝ) : evolve H t X = (Real.cos (w * t) : ℂ) • X - (Real.sin (w * t) : ℂ) • Y := by
  have I2 := Complex.I_mul_I
  have p : ad (H : A) (X + Complex.I • Y) = (w : ℂ) • (X + Complex.I • Y) := by
    rw [map_add, map_smul, hx, hy, smul_smul, smul_add, smul_smul]
    rw [show Complex.I * -(Complex.I * w) = (w : ℂ) by linear_combination -(w:ℂ) * I2, mul_comm]
    abel
  have m : ad (H : A) (X - Complex.I • Y) = (-(w : ℂ)) • (X - Complex.I • Y) := by
    rw [map_sub, map_smul, hx, hy, smul_smul, smul_sub, smul_smul]
    rw [show Complex.I * -(Complex.I * w) = (w : ℂ) by linear_combination -(w:ℂ) * I2,
      show -(w:ℂ) * Complex.I = -(Complex.I * w) by ring]
    module
  have ep := evolve_eigen p t
  have em := evolve_eigen m t
  have half : X = (1/2 : ℂ) • (X + Complex.I • Y) + (1/2 : ℂ) • (X - Complex.I • Y) := by module
  have e1 : Complex.exp (Complex.I * t * w) = Real.cos (w*t) + Real.sin (w*t) * Complex.I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]; push_cast; ring_nf
  have e2 : Complex.exp (Complex.I * t * -w) = Real.cos (w*t) - Real.sin (w*t) * Complex.I := by
    rw [show Complex.I * t * -w = (-(w * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  conv_lhs => rw [half]
  rw [map_add, map_smul, map_smul, ep, em, e1, e2]
  have k : (Real.sin (w*t) : ℂ) * (Complex.I * Complex.I) = -(Real.sin (w*t) : ℂ) := by
    rw [I2]; ring
  generalize ((Real.cos (w*t) : ℝ) : ℂ) = c at *
  generalize ((Real.sin (w*t) : ℝ) : ℂ) = s at *
  match_scalars
  · ring
  · linear_combination k

end general

abbrev Internal := Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ

/-- Ψ†(x) M Ψ(y) for a matrix on the eight internal indices. -/
def quad (M : Internal) (x y : Site) : CAR :=
  ∑ p, ∑ q, M p q • (star (field ⟨x, p.1, p.2⟩) * field ⟨y, q.1, q.2⟩)

theorem bilinear_eq (D : Dirac) (T : Flavour) (x y : Site) :
    bilinear D T x y = quad (kroneckerMap (· * ·) D T) x y := by
  simp only [bilinear, quad, Fintype.sum_prod_type, kroneckerMap_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

theorem quad_add (M N : Internal) (x y : Site) : quad (M + N) x y = quad M x y + quad N x y := by
  simp only [quad, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem quad_smul (c : ℂ) (M : Internal) (x y : Site) : quad (c • M) x y = c • quad M x y := by
  simp only [quad, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

/-- The elementary commutator from the anticommutation relations. -/
theorem quad_field (i j k : Mode) :
    ad (star (field i) * field j) (field k) = -((if k = i then (1:ℂ) else 0) • field j) := by
  have h1 := anti j k
  have h2 := cross k i
  have e : star (field i) * field j * field k = -(star (field i) * field k * field j) := by
    rw [mul_assoc, h1, mul_neg, mul_assoc]
  have f : field k * (star (field i) * field j) =
      (if k = i then (1:CAR) else 0) * field j - star (field i) * field k * field j := by
    rw [← h2, ← mul_assoc]; noncomm_ring
  rw [ad_apply, e, f]
  split_ifs
  · simp only [one_mul, one_smul]; abel
  · simp

/-- A one-site charge acts on the field at its site by the matrix, with a minus sign. -/
theorem site_field (G : Internal) (z x : Site) (p : Fin 4 × Fin 2) :
    ad (quad G z z) (field ⟨x, p.1, p.2⟩) =
      if z = x then -∑ q, G p q • field ⟨x, q.1, q.2⟩ else 0 := by
  simp only [quad, ad_sum_left, ad_smul_left, quad_field]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single p]
    · simp only [ite_true, one_smul, smul_neg]
      exact Finset.sum_neg_distrib _
    · intro r _ hr
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [ite_eq_right (fun e => hr (by injection e with _ h1 h2; exact Prod.ext h1.symm h2.symm))]
      simp
    · simp
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right (fun e => h (by injection e with h1; exact h1.symm))]
    simp

theorem quad_star (M : Internal) (x y : Site) : star (quad M x y) = quad Mᴴ y x := by
  simp only [quad, star_sum, star_smul, star_mul, star_star, conjTranspose_apply]
  rw [Finset.sum_comm]

/-- The total charge on the cube of radius n. -/
def charge (G : Internal) (n : ℕ) : CAR := ∑ z ∈ cube n, quad G z z

theorem charge_star {G : Internal} (hG : Gᴴ = G) (n : ℕ) : star (charge G n) = charge G n := by
  simp only [charge, star_sum, quad_star, hG]

theorem charge_field (G : Internal) {n : ℕ} {x : Site} (hx : x ∈ cube n) (p : Fin 4 × Fin 2) :
    ad (charge G n) (field ⟨x, p.1, p.2⟩) = -∑ q, G p q • field ⟨x, q.1, q.2⟩ := by
  simp only [charge, ad_sum_left, site_field]
  rw [Finset.sum_ite_eq' (cube n) x]
  exact ite_eq_left hx

theorem charge_field_star {G : Internal} (hG : Gᴴ = G) {n : ℕ} {x : Site} (hx : x ∈ cube n)
    (p : Fin 4 × Fin 2) :
    ad (charge G n) (star (field ⟨x, p.1, p.2⟩)) = ∑ q, G q p • star (field ⟨x, q.1, q.2⟩) := by
  rw [ad_star (charge_star hG n), charge_field G hx, star_neg, neg_neg, star_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_smul, ← conjTranspose_apply, hG]

/-- On bilinears the charge acts by the matrix commutator. -/
theorem charge_quad {G : Internal} (hG : Gᴴ = G) (M : Internal) {n : ℕ} {x y : Site}
    (hx : x ∈ cube n) (hy : y ∈ cube n) :
    ad (charge G n) (quad M x y) = quad (G * M - M * G) x y := by
  exact ad_pair (u := fun p : Fin 4 × Fin 2 => star (field ⟨x, p.1, p.2⟩))
    (v := fun p : Fin 4 × Fin 2 => field ⟨y, p.1, p.2⟩)
    (charge_field_star hG hx) (charge_field G hy) M

/-! ## Rotations of the infinite system -/

theorem supported_quad (M : Internal) {s : Finset Site} {x y : Site} (hx : x ∈ s) (hy : y ∈ s) :
    Supported s (quad M x y) := by
  refine sum_mem fun p _ => sum_mem fun q _ => SMulMemClass.smul_mem _ ?_
  exact mul_mem (star_mem (StarAlgebra.subset_adjoin ℂ _ ⟨⟨x, p.1, p.2⟩, hx, rfl⟩))
    (StarAlgebra.subset_adjoin ℂ _ ⟨⟨y, q.1, q.2⟩, hy, rfl⟩)

theorem quad_norm (M : Internal) (x y : Site) : ‖quad M x y‖ ≤ ∑ p, ∑ q, ‖M p q‖ := by
  refine norm_sum_le_of_le _ fun p _ => norm_sum_le_of_le _ fun q _ => ?_
  rw [norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le _ _).trans ?_)
  rw [norm_star]
  exact (mul_le_mul (field_norm _) (field_norm _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem quad_commute_far (M : Internal) {x : Site} {s : Finset Site} (h : x ∉ s) {X : CAR}
    (hX : Supported s X) : Commute (quad M x x) X := by
  have one : ∀ m ∈ {m : Mode | m.x ∈ s}, ∀ p q : Fin 4 × Fin 2,
      Commute (star (field ⟨x, p.1, p.2⟩) * field ⟨x, q.1, q.2⟩) (field m) := by
    intro m hm p q
    refine quad_commute ?_
    rintro rfl
    exact h hm
  have pair : ∀ p q : Fin 4 × Fin 2, ∀ X ∈ algebraOn s,
      Commute (star (field ⟨x, p.1, p.2⟩) * field ⟨x, q.1, q.2⟩) X := by
    intro p q X hX
    unfold algebraOn at hX
    induction hX using StarAlgebra.adjoin_induction generalizing p q with
    | mem A hA => obtain ⟨m, hm, rfl⟩ := hA; exact one m hm p q
    | algebraMap c => exact Algebra.commute_algebraMap_right c _
    | add A B _ _ ha hb => exact (ha p q).add_right (hb p q)
    | mul A B _ _ ha hb => exact (ha p q).mul_right (hb p q)
    | star A _ ha =>
      have h := (ha q p).star_star
      rwa [star_mul, star_star] at h
  exact Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun q _ =>
    (pair p q X hX).smul_left _

/-- One-site charges as a finite-range system of degree one. -/
def charges (G : Internal) (hG : Gᴴ = G) : Growth.Bonds CAR Site Site where
  Loc := Supported
  H n := ⟨charge G n, charge_star hG n⟩
  bonds := cube
  h _ x := quad G x x
  ends _ x := (x, x)
  J := ∑ p, ∑ q, ‖G p q‖
  deg := 1
  sum _ := rfl
  bound _ _ _ := quad_norm _ _ _
  degree n x := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, or_self] at ha hb
    exact ha.2.trans hb.2.symm
  far _ x s X hX h _ := quad_commute_far G h hX
  grow _ x s X hX := Supported.comm
    (supported_quad G (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _))
    (hX.mono ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  stable s X hX := by
    obtain ⟨m, hm⟩ := in_cube s
    refine ⟨cube m, ad (charge G m) X, Supported.comm
      (sum_mem fun x hx => supported_quad G hx hx) (hX.mono hm),
      (eventually_ge_atTop m).mono fun n hn => ?_⟩
    have far : Commute (∑ x ∈ cube n \ cube m, quad G x x) X :=
      Commute.sum_left _ _ _ fun x hx =>
        quad_commute_far G (Finset.mem_sdiff.mp hx).2 (hX.mono hm)
    have split : charge G n = (∑ x ∈ cube n \ cube m, quad G x x) + charge G m :=
      (Finset.sum_sdiff (cube_mono hn)).symm
    change ad (charge G n) X = _
    rw [ad_apply, ad_apply, split, add_mul, mul_add, far.eq]
    abel

/-- The rotation X ↦ e^{itQ} X e^{-itQ} generated by the total charge. -/
theorem exists_rotation (G : Internal) (hG : Gᴴ = G) : ∃ Φ : ℝ → CAR ≃⋆ₐ[ℂ] CAR,
    ∀ t X, Tendsto (fun n => evolve ((charges G hG).H n) t X) atTop (𝓝 (Φ t X)) := by
  have hJ : (0:ℝ) ≤ ∑ p, ∑ q, ‖G p q‖ := by positivity
  obtain ⟨Φ, h, _⟩ := exists_dynamics (H := (charges G hG).H)
    (R := 4 * (charges G hG).J * (charges G hG).deg)
    (mul_nonneg (mul_nonneg (by norm_num) hJ) (Nat.cast_nonneg _)) local_dense
    fun _ ⟨_, hX⟩ => (charges G hG).controlled hJ hX
  exact ⟨Φ, h⟩

def rot (G : Internal) (hG : Gᴴ = G) : ℝ → CAR ≃⋆ₐ[ℂ] CAR := Classical.choose (exists_rotation G hG)

theorem rot_limit (G : Internal) (hG : Gᴴ = G) (t : ℝ) (X : CAR) :
    Tendsto (fun n => evolve ((charges G hG).H n) t X) atTop (𝓝 (rot G hG t X)) :=
  Classical.choose_spec (exists_rotation G hG) t X

/-- The rotation of two observables that every large charge exchanges. -/
theorem rot_plane {G : Internal} (hG : Gᴴ = G) {X Y : CAR} {w : ℝ}
    (hx : ∀ᶠ n in atTop, ad (charge G n) X = (Complex.I * w) • Y)
    (hy : ∀ᶠ n in atTop, ad (charge G n) Y = (-(Complex.I * w)) • X) (t : ℝ) :
    rot G hG t X = (Real.cos (w * t) : ℂ) • X - (Real.sin (w * t) : ℂ) • Y :=
  tendsto_nhds_unique (rot_limit G hG t X) (tendsto_const_nhds.congr' ((hx.and hy).mono
    fun n hn => (evolve_plane (H := (charges G hG).H n) hn.1 hn.2 t).symm))

theorem rot_fixed {G : Internal} (hG : Gᴴ = G) {X : CAR}
    (h : ∀ᶠ n in atTop, ad (charge G n) X = 0) (t : ℝ) : rot G hG t X = X := by
  refine tendsto_nhds_unique (rot_limit G hG t X)
    (tendsto_const_nhds.congr' (h.mono fun n hn => ?_))
  have := evolve_eigen (H := (charges G hG).H n) (w := 0) (hn.trans (zero_smul ℂ X).symm) t
  simpa using this.symm

#print axioms charge_quad
#print axioms rot_plane
#print axioms rot_fixed
end
end NJL.Model
