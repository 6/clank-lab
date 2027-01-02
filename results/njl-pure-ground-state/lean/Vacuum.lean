import Zero
import Evolution
import Frequency

/-! The ground state of the torus as a state of the whole CAR algebra. It is
the limit of the Gibbs states, and it satisfies the condition `Bottom` of
Ground.lean for the evolution of the torus. -/
namespace NJL.Model
open Filter Topology Matrix Dynamics
open scoped ComplexOrder
noncomputable section

theorem restrict_hermitian (κ g : ℝ) (L : ℕ) : (restrict L (torusEnergy κ g L)).IsHermitian := by
  rw [IsHermitian, ← restrict_star, torusEnergy_star]

instance (L : ℕ) : Nonempty (Occupation L) := ⟨⟨∅, by simp⟩⟩

/-- The normalized trace on the bottom eigenspace of the torus. -/
def vacuum (κ g : ℝ) (L : ℕ) (A : CAR) : ℂ := Zero.ground (restrict_hermitian κ g L) (restrict L A)

theorem gibbs_vacuum (κ g : ℝ) (L : ℕ) (A : CAR) :
    Tendsto (fun β => gibbs κ g L β A) atTop (𝓝 (vacuum κ g L A)) :=
  Zero.gibbs_limit _ _

/-! ## A state on all of the algebra -/

/-- A vector of the finite Fock space as a vector of the full one. -/
def embed {L : ℕ} (u : Occupation L → ℂ) : Fock.Space Mode := ∑ T, u T • lp.single 2 T.1 (1:ℂ)

theorem quadratic {L : ℕ} (u : Occupation L → ℂ) (B : CAR) :
    star u ⬝ᵥ (restrict L B *ᵥ u) = inner ℂ (embed u) (incl B (embed u)) := by
  simp only [embed, dotProduct, mulVec, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, lp.inner_single_left, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
  simp only [restrict_apply, RCLike.inner_apply, map_one, mul_one]
  ring

theorem diagonal_entry {n : Type} [Fintype n] (U A : Matrix n n ℂ) (j : n) :
    (star U * A * U) j j = star (U.col j) ⬝ᵥ (A *ᵥ U.col j) := by
  rw [mul_assoc, mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

theorem vacuum_nonneg (κ g : ℝ) (L : ℕ) (A : CAR) : 0 ≤ vacuum κ g L (star A * A) := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  rw [Zero.turn, diagonal_entry, quadratic, map_mul, map_star]
  change 0 ≤ inner ℂ _ (star (incl A) (incl A _))
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Matrix elements are continuous. -/
def entry (L : ℕ) (T U : Occupation L) : CAR →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => restrict L A T U
      map_add' := fun A B => by rw [restrict_add]; rfl
      map_smul' := fun c A => by rw [restrict_smul]; rfl } 1 fun A => by
    rw [one_mul]
    change ‖restrict L A T U‖ ≤ ‖A‖
    rw [restrict_apply]
    change ‖incl A (lp.single 2 U.1 1) T.1‖ ≤ ‖A‖
    refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [lp.norm_single (by norm_num), norm_one, mul_one]
    exact NonUnitalStarAlgHom.norm_apply_le incl A

/-- An entry in the eigenbasis, as a continuous functional. -/
def turned (κ g : ℝ) (L : ℕ) (i j : Occupation L) : CAR →L[ℂ] ℂ :=
  let U : Matrix (Occupation L) (Occupation L) ℂ := (restrict_hermitian κ g L).eigenvectorUnitary
  ∑ S, ∑ T, (star U i T * U S j) • entry L T S

theorem turned_apply (κ g : ℝ) (L : ℕ) (i j : Occupation L) (A : CAR) :
    turned κ g L i j A = Zero.turn (restrict_hermitian κ g L) (restrict L A) i j := by
  simp only [turned, Zero.turn, mul_apply, Finset.sum_mul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  change _ * restrict L A T S = _
  ring

/-- The torus ground state. -/
def torusState (κ g : ℝ) (L : ℕ) : CAR →L[ℂ] ℂ :=
  ((Zero.bottom (restrict_hermitian κ g L)).card : ℂ)⁻¹ •
    ∑ j ∈ Zero.bottom (restrict_hermitian κ g L), turned κ g L j j

theorem torusState_apply (κ g : ℝ) (L : ℕ) (A : CAR) : torusState κ g L A = vacuum κ g L A := by
  simp only [torusState, _root_.smul_apply, _root_.sum_apply, turned_apply, smul_eq_mul]
  rfl

theorem torusState_mem (κ g : ℝ) (L : ℕ) : torusState κ g L ∈ States := by
  refine ⟨?_, fun A => ?_⟩
  · rw [torusState_apply, vacuum, restrict_one, Zero.ground_one]
  · rw [torusState_apply]; exact vacuum_nonneg κ g L A

/-! ## Spectral condition -/

/-- Elements that keep the finite Fock space. -/
def keeps (L : ℕ) : Submodule ℂ CAR where
  carrier := {X | ∀ f, Inside L f → Inside L (incl X f)}
  zero_mem' := fun f _ T _ => by rw [map_zero]; rfl
  add_mem' := fun {X Y} hX hY f hf T hT => by
    rw [map_add]
    change incl X f T + incl Y f T = 0
    rw [hX f hf T hT, hY f hf T hT, add_zero]
  smul_mem' := fun c X hX f hf T hT => by
    rw [map_smul]
    change c * incl X f T = 0
    rw [hX f hf T hT, mul_zero]

theorem coordinate (f : Fock.Space Mode) (T : Finset Mode) :
    Continuous fun X : CAR => incl X f T := by
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun X : CAR => incl X f T) fun X Y => by rw [map_add]; rfl) ‖f‖ fun X => ?_
  change ‖incl X f T‖ ≤ _
  refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le incl X) (norm_nonneg _)

theorem keeps_closed (L : ℕ) : IsClosed (keeps L : Set CAR) := by
  have e : (keeps L : Set CAR) = ⋂ f : {f // Inside L f},
      ⋂ T : {T : Finset Mode // ¬ ∀ m ∈ T, m.x ∈ torus L}, {X | incl X f.1 T.1 = 0} := by
    ext X
    constructor
    · intro h
      exact Set.mem_iInter.mpr fun f => Set.mem_iInter.mpr fun T => h f.1 f.2 T.1 T.2
    · intro h f hf T hT
      exact Set.mem_iInter.mp (Set.mem_iInter.mp h ⟨f, hf⟩) ⟨T, hT⟩
  rw [e]
  exact isClosed_iInter fun f => isClosed_iInter fun T =>
    isClosed_eq (coordinate _ _) continuous_const

theorem keeps_torus {L : ℕ} {X : CAR} (h : X ∈ torusAlgebra L) : X ∈ keeps L :=
  fun f hf => (inside_torus h f hf).1

theorem restrict_keeps {L : ℕ} (A : CAR) {B : CAR} (hB : B ∈ keeps L) :
    restrict L (A * B) = restrict L A * restrict L B := by
  ext T U
  have hU : Inside L (lp.single 2 U.1 (1 : ℂ)) := by
    intro V hV
    rw [lp.single_apply, Pi.single_eq_of_ne (fun e => hV (by rw [e]; exact U.2))]
  rw [mul_apply, restrict_apply, map_mul]
  change incl A (incl B (lp.single 2 U.1 1)) T.1 = _
  conv_lhs => rw [inside_expand (hB _ hU)]
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    restrict_apply, restrict_apply]

/-- The commutator with the Hamiltonian, in the eigenbasis. No condition on X. -/
theorem turned_commutator (κ g : ℝ) (L : ℕ) (i j : Occupation L) (X : CAR) :
    turned κ g L i j (ad (torusEnergy κ g L) X) =
      (((restrict_hermitian κ g L).eigenvalues i - (restrict_hermitian κ g L).eigenvalues j : ℝ) : ℂ) *
        turned κ g L i j X := by
  have h1 : restrict L (torusEnergy κ g L * X) = restrict L (torusEnergy κ g L) * restrict L X := by
    have := restrict_mul (star X) (torusEnergy_mem κ g L)
    have := congrArg conjTranspose this
    rwa [← restrict_star, star_mul, star_star, torusEnergy_star, conjTranspose_mul, restrict_star,
      conjTranspose_conjTranspose, (restrict_hermitian κ g L).eq] at this
  rw [turned_apply, turned_apply, ← Zero.turn_commutator, ad_apply]
  congr 1
  rw [← h1, ← restrict_mul X (torusEnergy_mem κ g L)]
  exact restrict_sub L _ _

/-- Matrix elements evolve by a phase. -/
theorem turned_evolve (κ g : ℝ) (L : ℕ) (i j : Occupation L) (t : ℝ) (X : CAR) :
    turned κ g L i j (evolve ((system κ g).H L) t X) =
      Complex.exp (↑(t * ((restrict_hermitian κ g L).eigenvalues i -
        (restrict_hermitian κ g L).eigenvalues j)) * Complex.I) * turned κ g L i j X := by
  set w := (restrict_hermitian κ g L).eigenvalues i - (restrict_hermitian κ g L).eigenvalues j
  have p (k : ℕ) : turned κ g L i j ((ad (torusEnergy κ g L) ^ k) X) = (w:ℂ) ^ k * turned κ g L i j X := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, turned_commutator, ih, pow_succ']
      ring
  have h := (series ((system κ g).H L) t X).mapL (turned κ g L i j)
  have e := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((t * w : ℝ) * Complex.I)).mul_right
    (turned κ g L i j X)
  rw [← Complex.exp_eq_exp_ℂ] at e
  refine h.unique (e.congr_fun fun k => ?_)
  rw [map_smul]
  change _ * turned κ g L i j ((ad (torusEnergy κ g L) ^ k) X) = _
  rw [p]
  push_cast
  rw [div_eq_inv_mul, mul_pow, mul_pow, mul_pow]
  ring

theorem keeps_evolve (κ g : ℝ) (L : ℕ) (t : ℝ) {X : CAR} (hX : X ∈ torusAlgebra L) :
    evolve ((system κ g).H L) t X ∈ keeps L := by
  have p (k : ℕ) : (ad (torusEnergy κ g L) ^ k) X ∈ torusAlgebra L := by
    induction k with
    | zero => exact hX
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ad_apply]
      exact (torusAlgebra L).toSubalgebra.sub_mem (mul_mem (torusEnergy_mem κ g L) ih)
        (mul_mem ih (torusEnergy_mem κ g L))
  exact (keeps_closed L).mem_of_tendsto (series ((system κ g).H L) t X)
    (Eventually.of_forall fun s => sum_mem fun k _ => (keeps L).smul_mem _ (keeps_torus (p k)))

/-- The torus ground state satisfies the spectral condition for the torus evolution. -/
theorem vacuum_bottom (κ g : ℝ) (L : ℕ) {b : Ground.Motion CAR}
    (hb : ∀ t X, b.act t X = evolve ((system κ g).H L) t X) {A : CAR} (hA : A ∈ torusAlgebra L) :
    Ground.Bottom b (Frequency.real (torusState κ g L)) A := by
  classical
  let B := Zero.bottom (restrict_hermitian κ g L)
  let lam := (restrict_hermitian κ g L).eigenvalues
  let e := (Fintype.equivFin ({j // j ∈ B} × Occupation L)).symm
  let V : Submodule ℝ CAR := (keeps L).restrictScalars ℝ
  let r : ℝ := √((B.card : ℝ)⁻¹)
  let T : Fin (Fintype.card ({j // j ∈ B} × Occupation L)) → V →L[ℝ] ℂ := fun m =>
    r • ((turned κ g L (e m).2 (e m).1.1).restrictScalars ℝ).comp V.subtypeL
  have Tval (m) (X : V) : T m X = (r:ℂ) * turned κ g L (e m).2 (e m).1.1 (X : CAR) := by
    change r • turned κ g L (e m).2 (e m).1.1 (X : CAR) = _
    rw [Complex.real_smul]
  have complete : CompleteSpace V := (keeps_closed L).completeSpace_coe
  have inside (t : ℝ) (c : ℂ) : c • b.act t A ∈ V := by
    rw [hb]
    exact (keeps L).smul_mem c (keeps_evolve κ g L t hA)
  refine ⟨V, complete, inside, _, T, fun m => lam (e m).2 - lam (e m).1.1,
    fun m => (r:ℂ) * turned κ g L (e m).2 (e m).1.1 A, fun X => ?_, fun m => ?_, fun m t c => ?_⟩
  · have h : restrict L (star (X : CAR) * X) = (restrict L (X : CAR))ᴴ * restrict L (X : CAR) := by
      rw [restrict_keeps _ X.2, restrict_star]
    change (torusState κ g L (star (X : CAR) * X)).re = _
    rw [torusState_apply, vacuum, h, Zero.ground_square, Complex.ofReal_re]
    have sq (m) : ‖T m X‖ ^ 2 = (B.card : ℝ)⁻¹ * ‖turned κ g L (e m).2 (e m).1.1 (X : CAR)‖ ^ 2 := by
      rw [Tval, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    simp only [sq]
    rw [← Finset.mul_sum, e.sum_comp fun p : {j // j ∈ B} × Occupation L =>
      ‖turned κ g L p.2 p.1.1 (X : CAR)‖ ^ 2, Fintype.sum_prod_type]
    congr 1
    rw [← Finset.sum_coe_sort B]
    simp only [turned_apply]
  · have h := (e m).1.2
    have : ∀ i, lam (e m).1.1 ≤ lam i := by simpa [B, Zero.bottom, lam] using h
    exact sub_nonneg.mpr (this _)
  · rw [Tval]
    change (r:ℂ) * turned κ g L _ _ (c • b.act t A) = _
    rw [map_smul, hb, turned_evolve, smul_eq_mul]
    ring

/-- On local observables the condition holds for all large tori. -/
theorem vacuum_bottom_local (κ g : ℝ) {bn : ℕ → Ground.Motion CAR}
    (hb : ∀ L t X, (bn L).act t X = evolve ((system κ g).H L) t X) {A : CAR}
    (hA : A ∈ StarAlgebra.adjoin ℂ (Set.range field)) :
    ∀ᶠ L in atTop, Ground.Bottom (bn L) (Frequency.real (torusState κ g L)) A := by
  obtain ⟨s, hs⟩ := supported_of_polynomial hA
  obtain ⟨n, hn⟩ := in_cube s
  filter_upwards [eventually_ge_atTop (n+1)] with L hL
  refine vacuum_bottom κ g L (hb L) (StarAlgebra.adjoin_mono (Set.image_mono fun m hm => ?_) hs)
  have := mem_cube.mp (hn hm)
  exact mem_torus.mpr fun i => ⟨by have := this i; omega, by have := this i; omega⟩

#print axioms gibbs_vacuum
#print axioms torusState_mem
#print axioms vacuum_bottom
#print axioms vacuum_bottom_local
end
end NJL.Model
