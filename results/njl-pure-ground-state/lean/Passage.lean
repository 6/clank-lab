import Frequency
import Evolution

/-! The time evolution of the model is differentiable on local observables,
with derivative i[H,A]. So a state that passes the frequency tests for this
evolution is a ground state in the sense of Model.lean. -/
namespace NJL.Dynamics
open Filter Topology
variable {A : Type} [CStarAlgebra A]

/-- The error of the first-order expansion, uniformly in the volume. -/
theorem second {H : selfAdjoint A} {C R t : ℝ} {X : A} (ht : |t| * R ≤ 1/2)
    (hR : 0 ≤ R) (h : ∀ k, ‖(ad (H : A) ^ k) X‖ ≤ C * k.factorial * R ^ k) :
    ‖evolve H t X - X - (Complex.I * t) • ad (H : A) X‖ ≤ 2 * C * (|t| * R) ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg X).trans (by simpa using h 0)
  have hx : 0 ≤ |t| * R := by positivity
  have tail := (hasSum_nat_add_iff' 2).mpr (series H t X)
  have geo : HasSum (fun k : ℕ => C * (|t| * R) ^ (k + 2)) (C * (|t| * R) ^ 2 * (1 - |t| * R)⁻¹) := by
    refine ((hasSum_geometric_of_lt_one hx (by linarith)).mul_left (C * (|t| * R) ^ 2)).congr_fun
      fun k => ?_
    ring
  have b := tail.norm_le_of_bounded geo fun k => term_bound (h (k + 2))
  have inv : (1 - |t| * R)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, one_smul, one_apply_eq_self, pow_one,
    ← sub_sub] at b
  refine b.trans ?_
  have : 0 ≤ C * (|t| * R) ^ 2 := by positivity
  nlinarith

/-- The derivative at time zero of the limiting evolution. -/
theorem derivative {H : ℕ → selfAdjoint A} {R : ℝ} (hR : 0 ≤ R) {X d : A} (h : Controlled H R X)
    (hd : ∀ᶠ n in atTop, ad (H n : A) X = d) {β : ℝ → A} (β0 : β 0 = X)
    (lim : ∀ t, Tendsto (fun n => evolve (H n) t X) atTop (𝓝 (β t))) :
    HasDerivAt β (Complex.I • d) 0 := by
  obtain ⟨C, hC⟩ := h
  have small : ∀ t : ℝ, |t| * R ≤ 1/2 →
      ‖β t - X - (Complex.I * t) • d‖ ≤ 2 * C * (|t| * R) ^ 2 := by
    intro t ht
    refine le_of_tendsto (((lim t).sub_const X).sub_const _).norm ?_
    filter_upwards [hd] with n hn
    rw [← hn]
    exact second ht hR fun k => (hC k).1 n
  rw [hasDerivAt_iff_isLittleO]
  have big : (fun t : ℝ => β t - β 0 - (t - 0) • (Complex.I • d)) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 * C * R ^ 2) ?_
    have near : ∀ᶠ t : ℝ in 𝓝 0, |t| * R < 1/2 := by
      have c : Continuous fun t : ℝ => |t| * R := by fun_prop
      exact c.tendsto' 0 0 (by simp) |>.eventually_lt_const (by norm_num)
    filter_upwards [near] with t ht
    have e : β t - β 0 - (t - 0) • (Complex.I • d) = β t - X - (Complex.I * t) • d := by
      rw [β0, sub_zero, ← Complex.coe_smul, smul_smul, mul_comm]
    rw [e, Real.norm_of_nonneg (sq_nonneg t)]
    refine (small t ht.le).trans_eq ?_
    rw [mul_pow, sq_abs]; ring
  refine big.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
end NJL.Dynamics

namespace NJL.Model
open Filter Topology Dynamics
open scoped ComplexOrder

/-- The generator in `passage` is the torus Hamiltonian of Model.lean. -/
theorem system_torus (κ g : ℝ) (L : ℕ) : ((system κ g).H L : CAR) = torusEnergy κ g L := rfl

/-- The evolution of the model, and the passage from its frequency tests
to the local ground-state inequality. -/
theorem passage (κ g : ℝ) : ∃ (b : Ground.Motion CAR) (bn : ℕ → Ground.Motion CAR),
    (∀ L t X, (bn L).act t X = evolve ((system κ g).H L) t X) ∧
    (∀ X t, Tendsto (fun L => (bn L).act t X) atTop (𝓝 (b.act t X))) ∧
    ∀ φ ∈ States, Ground.Passes b (Frequency.real φ) → IsGround κ g φ := by
  obtain ⟨β, lim, group, cont⟩ := dynamics κ g
  have iso (T : CAR ≃⋆ₐ[ℂ] CAR) : Isometry T := Isometry.of_dist_eq (Limit.dist_map T)
  let b : Ground.Motion CAR :=
    ⟨fun t => β t, fun t => iso _, fun t X => StarAlgEquiv.norm_map _ X, cont⟩
  have fin (L : ℕ) (X : CAR) : Continuous fun t => evolve ((system κ g).H L) t X := by
    have u : Continuous fun t : ℝ => (selfAdjoint.expUnitary (t • (system κ g).H L) : CAR) :=
      continuous_subtype_val.comp (selfAdjoint.continuous_expUnitary.comp
        (continuous_id.smul continuous_const))
    exact (u.mul continuous_const).mul u.star
  refine ⟨b, fun L => ⟨fun t => evolve ((system κ g).H L) t, fun t => iso _,
    fun t X => StarAlgEquiv.norm_map _ X, fin L⟩, fun _ _ _ => rfl, fun X t => lim t X, ?_⟩
  refine fun φ hφ hp => ⟨hφ, fun n A hA => ?_⟩
  have d : HasDerivAt (fun t => β t A) (Complex.I • ad (energy κ g n) A) 0 :=
    derivative (H := (system κ g).H) (R := 4 * bondBound κ g * (6 : ℕ))
      (by have := bondBound_nonneg κ g; positivity)
      ((system κ g).controlled (bondBound_nonneg κ g) (s := cube n) hA)
      ((eventually_ge_atTop (n+2)).mono fun L hL => torus_commutator κ g hL hA)
      (Frequency.at_zero group A) fun t => lim t A
  exact Frequency.ground (b := b) (β := β) (fun _ _ => rfl) group hφ
    (Frequency.tested_of_passes hφ hp) d

#print axioms system_torus
#print axioms passage
end NJL.Model
