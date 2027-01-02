import Vacuum
import Shifts
import Rotations

/-! The torus ground state is invariant under each symmetry of the torus
Hamiltonian that is conjugation by a unitary keeping the finite Fock space.
The shifts and the rotations by conserved charges are of this kind. -/
namespace NJL.Model
open Filter Topology Matrix Dynamics
noncomputable section

/-- Conjugation by a unitary that keeps the finite Fock space and fixes the Hamiltonian. -/
def Symmetry (κ g : ℝ) (L : ℕ) (σ : CAR ≃⋆ₐ[ℂ] CAR) : Prop :=
  (∃ u ∈ keeps L, star u ∈ keeps L ∧ star u * u = 1 ∧ u * star u = 1 ∧
    ∀ X, σ X = u * X * star u) ∧ σ (torusEnergy κ g L) = torusEnergy κ g L

theorem keeps_mul {L : ℕ} {X Y : CAR} (hX : X ∈ keeps L) (hY : Y ∈ keeps L) : X * Y ∈ keeps L :=
  fun f hf => by
    rw [map_mul]
    exact hX _ (hY f hf)

theorem restrict_conj {L : ℕ} {u : CAR} (hu : star u ∈ keeps L) (X : CAR) :
    restrict L (u * X * star u) = restrict L u * restrict L X * restrict L (star u) := by
  have h : restrict L (u * X) = restrict L u * restrict L X := by
    have := congrArg conjTranspose (restrict_keeps (star X) hu)
    rwa [← star_mul, ← restrict_star, star_star, conjTranspose_mul, ← restrict_star, star_star,
      ← restrict_star, star_star] at this
  rw [restrict_keeps _ hu, h]

theorem Symmetry.gibbs {κ g : ℝ} {L : ℕ} {σ : CAR ≃⋆ₐ[ℂ] CAR} (h : Symmetry κ g L σ) (β : ℝ)
    (X : CAR) : gibbs κ g L β (σ X) = gibbs κ g L β X := by
  obtain ⟨⟨u, h1, h2, h3, h4, h5⟩, fix⟩ := h
  have a : restrict L u * restrict L (star u) = 1 := by
    rw [← restrict_keeps _ h2, h4, restrict_one]
  have b : restrict L (star u) * restrict L u = 1 := by
    rw [← restrict_keeps _ h1, h3, restrict_one]
  let U : (Matrix (Occupation L) (Occupation L) ℂ)ˣ := ⟨restrict L u, restrict L (star u), a, b⟩
  have c : (U : Matrix (Occupation L) (Occupation L) ℂ) * (-(β:ℂ) • restrict L (torusEnergy κ g L)) *
      (U⁻¹ : (Matrix (Occupation L) (Occupation L) ℂ)ˣ) = -(β:ℂ) • restrict L (torusEnergy κ g L) := by
    change restrict L u * _ * restrict L (star u) = _
    rw [mul_smul_comm, smul_mul_assoc, ← restrict_conj h2, ← h5, fix]
  have w := Matrix.exp_units_conj U (-(β:ℂ) • restrict L (torusEnergy κ g L))
  rw [c] at w
  simp only [Model.gibbs]
  congr 1
  rw [h5, restrict_conj h2]
  nth_rewrite 1 [w]
  change (restrict L u * restrict L X * restrict L (star u) *
    (restrict L u * _ * restrict L (star u))).trace = _
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (restrict L (star u)) (restrict L u), b, mul_one,
    trace_mul_comm, ← mul_assoc, ← mul_assoc, b, one_mul]

/-- Invariance on the whole algebra. -/
theorem Symmetry.state {κ g : ℝ} {L : ℕ} {σ : CAR ≃⋆ₐ[ℂ] CAR} (h : Symmetry κ g L σ) (X : CAR) :
    torusState κ g L (σ X) = torusState κ g L X := by
  rw [torusState_apply, torusState_apply]
  exact tendsto_nhds_unique (gibbs_vacuum κ g L (σ X)) ((gibbs_vacuum κ g L X).congr
    fun β => (h.gibbs β X).symm)

theorem Symmetry.refl (κ g : ℝ) (L : ℕ) : Symmetry κ g L (StarAlgEquiv.refl ℂ CAR) := by
  have o : (1:CAR) ∈ keeps L := keeps_torus (one_mem _)
  exact ⟨⟨1, o, by rwa [star_one], by simp, by simp, fun X => by simp⟩, rfl⟩

theorem Symmetry.trans {κ g : ℝ} {L : ℕ} {σ τ : CAR ≃⋆ₐ[ℂ] CAR} (h : Symmetry κ g L σ)
    (k : Symmetry κ g L τ) : Symmetry κ g L (σ.trans τ) := by
  obtain ⟨⟨u, h1, h2, h3, h4, h5⟩, fix⟩ := h
  obtain ⟨⟨v, k1, k2, k3, k4, k5⟩, fix'⟩ := k
  refine ⟨⟨v * u, keeps_mul k1 h1, by rw [star_mul]; exact keeps_mul h2 k2, ?_, ?_, fun X => ?_⟩, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star v), k3, one_mul, h3]
  · rw [star_mul, mul_assoc, ← mul_assoc u, h4, one_mul, k4]
  · change τ (σ X) = _
    rw [h5, k5, star_mul]
    simp only [mul_assoc]
  · change τ (σ _) = _
    rw [fix, fix']

/-- The signed shifts. -/
theorem shift_symmetry (κ g : ℝ) (L : ℕ) (r : Fin 3) :
    ∃ σ : CAR ≃⋆ₐ[ℂ] CAR, IsShift L r σ ∧ Symmetry κ g L σ := by
  obtain ⟨σ, hσ, u, hu, h1, h2, h3⟩ := torus_shift L r
  exact ⟨σ, hσ, ⟨u, keeps_torus hu, keeps_torus (star_mem hu), h1, h2, h3⟩,
    (torus_shift_fixes hσ).1 κ g⟩

/-! ## Rotations -/

theorem evolve_conj {A : Type} [CStarAlgebra A] (H : selfAdjoint A) (t : ℝ) :
    ∃ u : A, u = NormedSpace.exp ((Complex.I * t) • (H : A)) ∧
      star u = NormedSpace.exp ((-(Complex.I * t)) • (H : A)) ∧ star u * u = 1 ∧ u * star u = 1 ∧
      ∀ X, evolve H t X = u * X * star u := by
  have e : (selfAdjoint.expUnitary (t • H) : A) = NormedSpace.exp ((Complex.I * t) • (H : A)) := by
    rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, ← Complex.coe_smul, smul_smul]
  refine ⟨_, e, ?_, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, fun X => rfl⟩
  rw [e, NormedSpace.star_exp, star_smul, H.2.star_eq]
  congr 2
  simp

/-- An annihilation operator kills a vector with no particle in its mode. -/
theorem annihilates {I : Type} [LinearOrder I] {i : I} {f : Fock.Space I}
    (h : ∀ T : Finset I, i ∈ T → f T = 0) : Fock.a i f = 0 := by
  ext T
  rw [Fock.a_apply]
  by_cases hT : i ∈ T
  · rw [ite_eq_left hT, zero_mul]; rfl
  · have m : i ∈ Fock.flip i T := by
      change i ∈ (if i ∈ T then T.erase i else insert i T)
      rw [ite_eq_right hT]
      exact Finset.mem_insert_self i T
    rw [h _ m, mul_zero]; rfl

/-- A charge keeps the finite Fock space even when its sites leave the torus. -/
theorem charge_keeps (G : Internal) (n L : ℕ) : charge G n ∈ keeps L := by
  refine sum_mem fun z _ => ?_
  simp only [quad]
  refine sum_mem fun p _ => sum_mem fun q _ => (keeps L).smul_mem _ ?_
  by_cases hz : z ∈ torus L
  · exact keeps_torus (mul_mem (star_mem (StarAlgebra.subset_adjoin ℂ _ ⟨_, hz, rfl⟩))
      (StarAlgebra.subset_adjoin ℂ _ ⟨_, hz, rfl⟩))
  · intro f hf
    have h0 : incl (field ⟨z, q.1, q.2⟩) f = 0 := by
      rw [incl_field]
      exact annihilates fun T hT => hf T fun h => hz (h _ hT)
    have e : incl (star (field ⟨z, p.1, p.2⟩) * field ⟨z, q.1, q.2⟩) f = 0 := by
      rw [map_mul]
      exact (congrArg (incl (star (field ⟨z, p.1, p.2⟩))) h0).trans (map_zero _)
    rw [e]
    intro T _
    rfl

theorem exp_keeps {L : ℕ} {X : CAR} (hX : X ∈ keeps L) : NormedSpace.exp X ∈ keeps L := by
  have p (k : ℕ) : X ^ k ∈ keeps L := by
    induction k with
    | zero => rw [pow_zero]; exact keeps_torus (one_mem _)
    | succ k ih => rw [pow_succ]; exact keeps_mul ih hX
  exact (keeps_closed L).mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X)
    (Eventually.of_forall fun s => sum_mem fun k _ => (keeps L).smul_mem _ (p k))

theorem torus_cube (L : ℕ) : torus L ⊆ cube L := fun x hx => mem_cube.mpr fun i => by
  have := mem_torus.mp hx i
  omega

/-- The rotation by the charge of a cube that contains the torus. -/
theorem rotation_symmetry {G : Internal} (hG : Gᴴ = G) {κ g : ℝ} (h : Conserved G κ g) (L : ℕ)
    (t : ℝ) : Symmetry κ g L (evolve ((charges G hG).H L) t) := by
  let Q := (charges G hG).H L
  have k (c : ℂ) : NormedSpace.exp (c • (Q : CAR)) ∈ keeps L :=
    exp_keeps ((keeps L).smul_mem _ (charge_keeps G L L))
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := evolve_conj Q t
  refine ⟨⟨u, by rw [h1]; exact k _, by rw [h2]; exact k _, h3, h4, h5⟩, ?_⟩
  have z : ad (charge G L) (torusEnergy κ g L) = 0 := by
    rw [torusEnergy, map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun r _ => h _ _ _ _ _ (torus_cube L hx) (torus_cube L (wrap_mem r hx))
  have := evolve_eigen (H := Q) (w := 0) (z.trans (zero_smul ℂ _).symm) t
  simpa using this

#print axioms Symmetry.state
#print axioms shift_symmetry
#print axioms rotation_symmetry
end
end NJL.Model
