import Mathlib.Analysis.CStarAlgebra.Hom
import Model
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Checks on the definitions in Model.lean. The observables and energies
are self-adjoint, distant bilinears commute with local operators, the
commutator with the energy stabilizes, and the torus algebra acts on its
finite Fock space by matrix multiplication. -/
namespace NJL.Model
open Matrix
open scoped ComplexOrder
noncomputable section

theorem incl_norm (X : CAR) : ‖incl X‖ = ‖X‖ := NonUnitalStarAlgHom.norm_map incl incl_injective X

theorem anti (i j : Mode) : field i * field j = -(field j * field i) :=
  eq_neg_of_add_eq_zero_left (incl_injective (by
    simpa only [map_add, map_mul, map_zero, incl_field] using Fock.anti i j))

theorem cross (i j : Mode) :
    field i * star (field j) + star (field j) * field i = if i = j then 1 else 0 := by
  apply incl_injective
  rw [map_add, map_mul, map_mul, map_star, incl_field, incl_field, Fock.cross]
  split_ifs <;> simp

theorem cross_ne {i j : Mode} (h : i ≠ j) :
    field i * star (field j) = -(star (field j) * field i) :=
  eq_neg_of_add_eq_zero_left ((cross i j).trans (ite_eq_right h))

theorem quad_commute {i j k : Mode} (hi : k ≠ i) :
    Commute (star (field i) * field j) (field k) := by
  change _ * _ * _ = _ * (_ * _)
  rw [mul_assoc, anti j k, mul_neg, ← mul_assoc, ← mul_assoc, cross_ne hi, neg_mul]

theorem star_bilinear (D : Dirac) (T : Flavour) (x y : Site) :
    star (bilinear D T x y) = bilinear Dᴴ Tᴴ y x := by
  simp only [bilinear, star_sum, star_smul, star_mul, star_star, conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun h _ => ?_
  rw [mul_comm]

theorem γ₀_star : γ₀ᴴ = γ₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ₀]

theorem γ₀₅_star : (Complex.I • (γ₀ * γ₅))ᴴ = Complex.I • (γ₀ * γ₅) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ₀, γ₅]

theorem α_star (r : Fin 3) : (α r)ᴴ = α r := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [α]

theorem τ_star (j : Fin 4) : (τ j)ᴴ = τ j := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [τ]

theorem S_star (j : Fin 4) (x : Site) : star (S j x) = S j x := by
  rw [S, star_bilinear, γ₀_star, τ_star]

theorem P_star (j : Fin 4) (x : Site) : star (P j x) = P j x := by
  rw [P, star_bilinear, γ₀₅_star, τ_star]

/-- A bilinear commutes with every polynomial in fields at other sites. -/
theorem bilinear_commute {D : Dirac} {T : Flavour} {x y : Site} {V : Set Mode}
    (hx : ∀ m ∈ V, m.x ≠ x) (hy : ∀ m ∈ V, m.x ≠ y) {A : CAR}
    (h : A ∈ StarAlgebra.adjoin ℂ (field '' V)) : Commute (bilinear D T x y) A := by
  have one : ∀ (D : Dirac) (T : Flavour) (x y : Site), (∀ m ∈ V, m.x ≠ x) →
      (∀ m ∈ V, m.x ≠ y) → ∀ m ∈ V, Commute (bilinear D T x y) (field m) := by
    intro D T x y hx hy m hm
    refine Commute.sum_left _ _ _ fun d _ => Commute.sum_left _ _ _ fun e _ =>
      Commute.sum_left _ _ _ fun f _ => Commute.sum_left _ _ _ fun h _ => ?_
    refine (quad_commute ?_).smul_left _
    rintro rfl
    exact hx _ hm rfl
  induction h using StarAlgebra.adjoin_induction generalizing D T x y with
  | mem A hA =>
    obtain ⟨m, hm, rfl⟩ := hA
    exact one D T x y hx hy m hm
  | algebraMap c => exact Algebra.commute_algebraMap_right c _
  | add A B _ _ ha hb => exact (ha hx hy).add_right (hb hx hy)
  | mul A B _ _ ha hb => exact (ha hx hy).mul_right (hb hx hy)
  | star A _ ha =>
    have h := (ha (D := Dᴴ) (T := Tᴴ) hy hx).star_star
    rwa [star_bilinear, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h

theorem bilinear_mem (D : Dirac) (T : Flavour) {V : Set Site} {x y : Site}
    (hx : x ∈ V) (hy : y ∈ V) :
    bilinear D T x y ∈ StarAlgebra.adjoin ℂ (field '' {m : Mode | m.x ∈ V}) := by
  unfold bilinear
  refine sum_mem fun d _ => sum_mem fun e _ => sum_mem fun f _ => sum_mem fun l _ => ?_
  exact SMulMemClass.smul_mem _
    (mul_mem (star_mem (StarAlgebra.subset_adjoin ℂ _ ⟨⟨x, d, f⟩, hx, rfl⟩))
      (StarAlgebra.subset_adjoin ℂ _ ⟨⟨y, e, l⟩, hy, rfl⟩))

theorem S_commute {x y : Site} (h : x ≠ y) (j k : Fin 4) : Commute (S j x) (S k y) := by
  have hm : ∀ m ∈ {m : Mode | m.x ∈ ({y} : Set Site)}, m.x ≠ x := fun m hm e => h (e.symm.trans hm)
  exact bilinear_commute hm hm (bilinear_mem _ _ rfl rfl)

theorem bond_commute {κ g s : ℝ} {r : Fin 3} {x y : Site} {V : Set Mode}
    (hx : ∀ m ∈ V, m.x ≠ x) (hy : ∀ m ∈ V, m.x ≠ y) {A : CAR}
    (h : A ∈ StarAlgebra.adjoin ℂ (field '' V)) : Commute (bond κ g s r x y) A := by
  refine Commute.sub_left (((bilinear_commute hx hy h).sub_left
    (bilinear_commute hy hx h)).smul_left _) (Commute.smul_left ?_ _)
  exact Commute.sum_left _ _ _ fun j _ =>
    ((bilinear_commute hx hx h).mul_left (bilinear_commute hy hy h)).add_left
      ((bilinear_commute hx hx h).mul_left (bilinear_commute hy hy h))

theorem bond_star (κ g s : ℝ) (r : Fin 3) {x y : Site} (h : x ≠ y) :
    star (bond κ g s r x y) = bond κ g s r x y := by
  have hm : ∀ m ∈ {m : Mode | m.x ∈ ({y} : Set Site)}, m.x ≠ x := fun m hm e => h (e.symm.trans hm)
  have hP (j : Fin 4) : Commute (P j x) (P j y) := by
    exact bilinear_commute hm hm (bilinear_mem _ _ rfl rfl)
  simp only [bond, star_sub, star_smul, star_sum, star_add, star_mul, star_bilinear, α_star,
    conjTranspose_one, S_star, P_star, (S_commute h _ _).eq, (hP _).eq]
  congr 1
  · rw [show star Complex.I * star (((s * κ : ℝ)) : ℂ) = -(((s * κ : ℝ) : ℂ) * Complex.I) by
        simp [mul_comm], neg_smul, ← smul_neg, neg_sub]
  · simp

theorem next_ne (r : Fin 3) (x : Site) : x ≠ next r x := by
  intro h
  have := congrFun h r
  simp [next] at this

theorem energy_star (κ g : ℝ) (n : ℕ) : star (energy κ g n) = energy κ g n := by
  simp only [energy, star_sum, bond_star _ _ _ _ (next_ne _ _)]

theorem cube_mono {n m : ℕ} (h : n ≤ m) : cube n ⊆ cube m := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  omega

/-- A larger energy gives the same commutator, so `IsGround` uses the
full infinite-volume derivation. -/
theorem commutator_stable (κ g : ℝ) {n m : ℕ} (h : n ≤ m) {A : CAR} (hA : A ∈ localAlgebra n) :
    energy κ g m * A - A * energy κ g m = energy κ g n * A - A * energy κ g n := by
  have hs : cube (n+1) ⊆ cube (m+1) := cube_mono (by omega)
  have far : Commute (∑ x ∈ cube (m+1) \ cube (n+1), ∑ r, bond κ g 1 r x (next r x)) A := by
    refine Commute.sum_left _ _ _ fun x hx => Commute.sum_left _ _ _ fun r _ => ?_
    have hx' := (Finset.mem_sdiff.mp hx).2
    refine bond_commute (V := {m | m.x ∈ cube n}) ?_ ?_ hA
    · rintro k hk rfl
      exact hx' (cube_mono (by omega) hk)
    · rintro k hk e
      apply hx'
      have hk' : next r x ∈ cube n := e ▸ hk
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hk' ⊢
      intro i
      have := hk' i
      simp only [next, Function.update_apply] at this
      split_ifs at this with hi
      · subst hi
        push_cast
        omega
      · push_cast
        omega
  have split : energy κ g m = (∑ x ∈ cube (m+1) \ cube (n+1),
      ∑ r, bond κ g 1 r x (next r x)) + energy κ g n := (Finset.sum_sdiff hs).symm
  rw [split, add_mul, mul_add, far.eq]
  abel

/-! ## Restriction to the finite Fock space -/

def torusAlgebra (L : ℕ) : StarSubalgebra ℂ CAR :=
  StarAlgebra.adjoin ℂ (field '' {m | m.x ∈ torus L})

/-- Vectors with all their particles on the torus. -/
def Inside (L : ℕ) (f : Fock.Space Mode) : Prop :=
  ∀ T : Finset Mode, (¬ ∀ m ∈ T, m.x ∈ torus L) → f T = 0

theorem Inside.field {L : ℕ} {f : Fock.Space Mode} (hf : Inside L f) {m : Mode}
    (hm : m.x ∈ torus L) :
    Inside L (incl (Model.field m) f) ∧ Inside L (incl (star (Model.field m)) f) := by
  have key : ∀ T : Finset Mode, (¬ ∀ k ∈ T, k.x ∈ torus L) → f (Fock.flip m T) = 0 := by
    intro T hT
    refine hf _ fun h => hT fun k hk => ?_
    rcases eq_or_ne k m with rfl | e
    · exact hm
    · exact h k ((Fock.mem_flip e T).mpr hk)
  constructor
  · intro T hT
    rw [incl_field, Fock.a_apply, key T hT, mul_zero]
  · intro T hT
    rw [map_star, incl_field, Fock.star_apply, key T hT, mul_zero]

theorem inside_torus {L : ℕ} {A : CAR} (hA : A ∈ torusAlgebra L) :
    ∀ f, Inside L f → Inside L (incl A f) ∧ Inside L (incl (star A) f) := by
  induction hA using StarAlgebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨m, hm, rfl⟩ := hA
    exact fun f hf => hf.field hm
  | algebraMap c =>
    intro f hf
    constructor
    · intro T hT
      rw [AlgHomClass.commutes]
      change c * f T = 0
      rw [hf T hT, mul_zero]
    · intro T hT
      have : star (algebraMap ℂ CAR c) = algebraMap ℂ CAR (star c) := (algebraMap_star_comm c).symm
      rw [this, AlgHomClass.commutes]
      change star c * f T = 0
      rw [hf T hT, mul_zero]
  | add A B _ _ ha hb =>
    intro f hf
    constructor
    · intro T hT
      rw [map_add]
      change incl A f T + incl B f T = 0
      rw [(ha f hf).1 T hT, (hb f hf).1 T hT, add_zero]
    · intro T hT
      rw [star_add, map_add]
      change incl (star A) f T + incl (star B) f T = 0
      rw [(ha f hf).2 T hT, (hb f hf).2 T hT, add_zero]
  | mul A B _ _ ha hb =>
    intro f hf
    rw [star_mul, map_mul, map_mul]
    refine ⟨(ha _ (hb f hf).1).1, ?_⟩
    exact (hb _ (ha f hf).2).2
  | star A _ ha =>
    intro f hf
    rw [star_star]
    exact (ha f hf).symm

theorem inside_expand {L : ℕ} {f : Fock.Space Mode} (hf : Inside L f) :
    f = ∑ V : Occupation L, f V.1 • lp.single 2 V.1 (1 : ℂ) := by
  ext T
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hT : ∀ m ∈ T, m.x ∈ torus L
  · rw [Finset.sum_eq_single (⟨T, hT⟩ : Occupation L)]
    · simp
    · intro V _ hV
      rw [Pi.single_eq_of_ne (fun e => hV (Subtype.ext e.symm)), mul_zero]
    · simp
  · rw [hf T hT, Finset.sum_eq_zero]
    intro V _
    rw [Pi.single_eq_of_ne (fun e => hT (by rw [e]; exact V.2)), mul_zero]

/-- The matrices multiply as the operators do. -/
theorem restrict_mul {L : ℕ} (A : CAR) {B : CAR} (hB : B ∈ torusAlgebra L) :
    restrict L (A * B) = restrict L A * restrict L B := by
  ext T U
  have hU : Inside L (lp.single 2 U.1 (1 : ℂ)) := by
    intro V hV
    rw [lp.single_apply, Pi.single_eq_of_ne (fun e => hV (by rw [e]; exact U.2))]
  rw [mul_apply, restrict_apply, map_mul]
  change incl A (incl B (lp.single 2 U.1 1)) T.1 = _
  conv_lhs => rw [inside_expand (inside_torus hB _ hU).1]
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    restrict_apply, restrict_apply]

theorem restrict_one (L : ℕ) : restrict L 1 = 1 := by
  ext T U
  rw [restrict_apply, map_one]
  change (lp.single 2 U.1 (1 : ℂ) : Fock.Space Mode) T.1 = _
  rw [lp.single_apply, one_apply, Pi.single_apply]
  simp [Subtype.ext_iff]

theorem restrict_star (L : ℕ) (A : CAR) : restrict L (star A) = (restrict L A)ᴴ := by
  ext T U
  rw [conjTranspose_apply]
  have h := ContinuousLinearMap.adjoint_inner_right (incl A)
    (lp.single 2 T.1 (1 : ℂ)) (lp.single 2 U.1 (1 : ℂ))
  rw [lp.inner_single_left, lp.inner_single_right] at h
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star] at h
  simpa [restrict_apply] using h

theorem restrict_add (L : ℕ) (A B : CAR) : restrict L (A + B) = restrict L A + restrict L B := by
  ext T U
  rw [Matrix.add_apply, restrict_apply, restrict_apply, restrict_apply, map_add]
  rfl

theorem restrict_smul (L : ℕ) (c : ℂ) (A : CAR) : restrict L (c • A) = c • restrict L A := by
  ext T U
  rw [Matrix.smul_apply, restrict_apply, restrict_apply, map_smul]
  rfl

theorem restrict_sub (L : ℕ) (A B : CAR) : restrict L (A - B) = restrict L A - restrict L B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, restrict_add, restrict_smul, neg_one_smul, sub_eq_add_neg]

/-- Matrices of the torus algebra, as a unital *-homomorphism. -/
def matrices (L : ℕ) : torusAlgebra L →⋆ₐ[ℂ] Matrix (Occupation L) (Occupation L) ℂ where
  toFun A := restrict L A
  map_one' := restrict_one L
  map_mul' A B := restrict_mul A.1 B.2
  map_zero' := by
    change restrict L 0 = 0
    rw [← zero_smul ℂ (1 : CAR), restrict_smul, zero_smul]
  map_add' A B := restrict_add L A B
  commutes' c := by
    change restrict L (algebraMap ℂ CAR c) = _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, restrict_smul, restrict_one]
  map_star' A := restrict_star L A

theorem wrap_mem {L : ℕ} (r : Fin 3) {x : Site} (hx : x ∈ torus L) : wrap L r x ∈ torus L := by
  simp only [torus, Fintype.mem_piFinset, Finset.mem_Ioc, wrap, Function.update_apply] at hx ⊢
  intro i
  have := hx i
  have := hx r
  split_ifs <;> omega

theorem wrap_ne {L : ℕ} (r : Fin 3) {x : Site} (hx : x ∈ torus L) : x ≠ wrap L r x := by
  intro h
  have h := congrFun h r
  simp only [torus, Fintype.mem_piFinset, Finset.mem_Ioc] at hx
  have := hx r
  simp only [wrap, Function.update_self] at h
  split_ifs at h <;> omega

theorem torusEnergy_star (κ g : ℝ) (L : ℕ) : star (torusEnergy κ g L) = torusEnergy κ g L := by
  simp only [torusEnergy, star_sum]
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun r _ =>
    bond_star _ _ _ _ (wrap_ne r hx)

theorem torusEnergy_mem (κ g : ℝ) (L : ℕ) : torusEnergy κ g L ∈ torusAlgebra L := by
  have b (D : Dirac) (T : Flavour) {x y : Site} (hx : x ∈ torus L) (hy : y ∈ torus L) :
      bilinear D T x y ∈ torusAlgebra L :=
    bilinear_mem (V := (torus L : Set Site)) D T hx hy
  refine sum_mem fun x hx => sum_mem fun r _ => ?_
  have hy := wrap_mem r hx
  have sub {A B : CAR} (ha : A ∈ torusAlgebra L) (hb : B ∈ torusAlgebra L) :
      A - B ∈ torusAlgebra L := (torusAlgebra L).toSubalgebra.sub_mem ha hb
  exact sub (SMulMemClass.smul_mem _ (sub (b _ _ hx hy) (b _ _ hy hx)))
    (SMulMemClass.smul_mem _ (sum_mem fun j _ =>
      add_mem (mul_mem (b _ _ hx hx) (b _ _ hy hy)) (mul_mem (b _ _ hx hx) (b _ _ hy hy))))

/-- The Boltzmann weight is Rᴴ R with R invertible. -/
theorem boltzmann (κ g : ℝ) (L : ℕ) (β : ℝ) :
    ∃ R : Matrix (Occupation L) (Occupation L) ℂ, IsUnit R ∧
      NormedSpace.exp (-(β : ℂ) • restrict L (torusEnergy κ g L)) = Rᴴ * R := by
  let X := (-((β / 2 : ℝ) : ℂ)) • restrict L (torusEnergy κ g L)
  have hX : X.IsHermitian := by
    change Xᴴ = X
    rw [conjTranspose_smul, ← restrict_star, torusEnergy_star, star_neg, RCLike.star_def,
      Complex.conj_ofReal]
  have e : -(β : ℂ) • restrict L (torusEnergy κ g L) = X + X := by
    rw [← add_smul]
    congr 1
    push_cast; ring
  refine ⟨NormedSpace.exp X, isUnit_exp X, ?_⟩
  rw [hX.exp.eq, e, exp_add_of_commute X X (Commute.refl X)]

/-- The normalization in `gibbs` is a positive number. -/
theorem partition_pos (κ g : ℝ) (L : ℕ) (β : ℝ) :
    0 < (NormedSpace.exp (-(β : ℂ) • restrict L (torusEnergy κ g L))).trace := by
  have : Nonempty (Occupation L) := ⟨⟨∅, by simp⟩⟩
  obtain ⟨R, hR, e⟩ := boltzmann κ g L β
  rw [e]
  exact (PosDef.conjTranspose_mul_self R (mulVec_injective_of_isUnit hR)).trace_pos

/-- `gibbs` is normalized, and positive on the torus algebra. -/
theorem gibbs_state (κ g : ℝ) (L : ℕ) (β : ℝ) :
    gibbs κ g L β 1 = 1 ∧ ∀ A ∈ torusAlgebra L, 0 ≤ gibbs κ g L β (star A * A) := by
  have p := partition_pos κ g L β
  constructor
  · change (restrict L 1 * _).trace / _ = 1
    rw [restrict_one, one_mul, div_self p.ne']
  · intro A hA
    obtain ⟨R, _, e⟩ := boltzmann κ g L β
    have q : 0 ≤ ((restrict L A * Rᴴ)ᴴ * (restrict L A * Rᴴ)).trace :=
      (posSemidef_conjTranspose_mul_self _).trace_nonneg
    change 0 ≤ (restrict L (star A * A) * _).trace / _
    have c : (restrict L (star A * A) * (Rᴴ * R)).trace =
        ((restrict L A * Rᴴ)ᴴ * (restrict L A * Rᴴ)).trace := by
      rw [restrict_mul _ hA, restrict_star, conjTranspose_mul, conjTranspose_conjTranspose,
        ← mul_assoc, trace_mul_comm]
      simp only [mul_assoc]
    rw [e] at p ⊢
    rw [c, div_eq_mul_inv]
    exact mul_nonneg q (RCLike.inv_pos_of_pos p).le

/-- The relations between the matrices used for the symmetries. -/
theorem gamma : γ₀ * γ₀ = 1 ∧ γ₅ * γ₅ = 1 ∧ γ₀ * γ₅ = -(γ₅ * γ₀) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [γ₀, γ₅]

theorem gamma_α (r : Fin 3) : γ₀ * α r = -(α r * γ₀) ∧ γ₅ * α r = α r * γ₅ := by
  constructor <;>
  · ext i j
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [γ₀, γ₅, α]

theorem α_anti (r s : Fin 3) :
    α r * α s + α s * α r = (if r = s then (2 : ℂ) else 0) • (1 : Dirac) := by
  ext i j
  rw [Matrix.add_apply, mul_apply, mul_apply, Fin.sum_univ_four, Fin.sum_univ_four,
    Matrix.smul_apply]
  fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [α] <;> norm_num

#print axioms commutator_stable
#print axioms torusEnergy_star
#print axioms torusEnergy_mem
#print axioms gamma
#print axioms gamma_α
#print axioms α_anti
#print axioms energy_star
#print axioms restrict_mul
#print axioms matrices
#print axioms partition_pos
#print axioms gibbs_state
#print axioms restrict_star
end
end NJL.Model
