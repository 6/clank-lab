import Rotations
import Selection

/-! Rotations act on states. They preserve purity, the ground-state
condition and the form of the four spatial means. -/
namespace NJL.Model
open Filter Topology NJL.Dynamics
open scoped ComplexOrder
noncomputable section

section general
variable {A : Type} [CStarAlgebra A]

theorem evolve_mem {W : Submodule ℂ A} (closed : IsClosed (W : Set A)) {H : selfAdjoint A}
    (h : ∀ X ∈ W, ad (H : A) X ∈ W) (t : ℝ) {X : A} (hX : X ∈ W) : evolve H t X ∈ W := by
  have pow : ∀ k, (ad (H : A) ^ k) X ∈ W := by
    intro k
    induction k with
    | zero => simpa using hX
    | succ k ih =>
      rw [pow_succ']
      exact h _ ih
  exact closed.mem_of_tendsto (series H t X)
    (Eventually.of_forall fun s => W.sum_mem fun k _ => W.smul_mem _ (pow k))

theorem span_closed {I : Type} [Finite I] (v : I → A) :
    IsClosed (Submodule.span ℂ (Set.range v) : Set A) := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  exact Submodule.closed_of_finiteDimensional _

end general

/-- The annihilation operators at one site. -/
def fieldsAt (x : Site) : Submodule ℂ CAR :=
  Submodule.span ℂ (Set.range fun p : Fin 4 × Fin 2 => field ⟨x, p.1, p.2⟩)

theorem rot_fieldsAt {G : Internal} (hG : G.conjTranspose = G) (t : ℝ) {x : Site} {X : CAR}
    (hX : X ∈ fieldsAt x) : rot G hG t X ∈ fieldsAt x := by
  have closed : IsClosed (fieldsAt x : Set CAR) := span_closed _
  obtain ⟨m, hm⟩ := in_cube {x}
  refine closed.mem_of_tendsto (rot_limit G hG t X) ((eventually_ge_atTop m).mono fun n hn => ?_)
  refine evolve_mem closed (fun Y hY => ?_) t hX
  have hx : x ∈ cube n := cube_mono hn (hm (Finset.mem_singleton_self x))
  change ad (charge G n) Y ∈ fieldsAt x
  unfold fieldsAt at hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨p, rfl⟩ := hY
    rw [charge_field G hx]
    exact (fieldsAt x).neg_mem ((fieldsAt x).sum_mem fun q _ => (fieldsAt x).smul_mem _
      (Submodule.subset_span ⟨q, rfl⟩))
  | zero => rw [map_zero]; exact (fieldsAt x).zero_mem
  | add Y Z _ _ hy hz => rw [map_add]; exact (fieldsAt x).add_mem hy hz
  | smul c Y _ hy => rw [map_smul]; exact (fieldsAt x).smul_mem _ hy

/-- A rotation preserves the polynomials in the fields on a cube. -/
theorem rot_local {G : Internal} (hG : G.conjTranspose = G) (t : ℝ) {n : ℕ} {X : CAR}
    (hX : X ∈ localAlgebra n) : rot G hG t X ∈ localAlgebra n := by
  unfold localAlgebra at hX
  induction hX using StarAlgebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨m, hm, rfl⟩ := hX
    have h := rot_fieldsAt hG t (X := field m) (x := m.x)
      (Submodule.subset_span ⟨(m.d, m.f), rfl⟩)
    have sub : fieldsAt m.x ≤ (localAlgebra n).toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      exact StarAlgebra.subset_adjoin ℂ _ ⟨⟨m.x, p.1, p.2⟩, hm, rfl⟩
    exact sub h
  | algebraMap c =>
    have e : rot G hG t (algebraMap ℂ CAR c) = algebraMap ℂ CAR c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rw [e]
    exact algebraMap_mem (localAlgebra n) c
  | add X Y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul X Y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | star X _ hx => rw [map_star]; exact star_mem hx

/-! ## Precomposition -/

def act (T : CAR ≃⋆ₐ[ℂ] CAR) : CAR →L[ℂ] CAR :=
  ⟨(T : CAR →ₗ[ℂ] CAR), (Isometry.of_dist_eq (Limit.dist_map T)).continuous⟩

/-- The state X ↦ φ(T X). -/
def pull (T : CAR ≃⋆ₐ[ℂ] CAR) (φ : CAR →L[ℂ] ℂ) : CAR →L[ℂ] ℂ := φ.comp (act T)

theorem pull_apply (T : CAR ≃⋆ₐ[ℂ] CAR) (φ : CAR →L[ℂ] ℂ) (X : CAR) : pull T φ X = φ (T X) := rfl

theorem pull_state (T : CAR ≃⋆ₐ[ℂ] CAR) {φ : CAR →L[ℂ] ℂ} (h : φ ∈ States) : pull T φ ∈ States := by
  refine ⟨?_, fun X => ?_⟩
  · rw [pull_apply, map_one]; exact h.1
  · rw [pull_apply, map_mul, map_star]; exact h.2 _

theorem pull_pull (T : CAR ≃⋆ₐ[ℂ] CAR) (φ : CAR →L[ℂ] ℂ) : pull T (pull T.symm φ) = φ := by
  ext X
  rw [pull_apply, pull_apply, StarAlgEquiv.symm_apply_apply]

theorem pull_pure (T : CAR ≃⋆ₐ[ℂ] CAR) {φ : CAR →L[ℂ] ℂ} (h : IsPure φ) : IsPure (pull T φ) := by
  refine mem_extremePoints.mpr ⟨pull_state T h.1, fun a ha b hb hab => ?_⟩
  obtain ⟨u, v, hu, hv, huv, e⟩ := hab
  have back : pull T.symm (pull T φ) = φ := by
    ext X
    rw [pull_apply, pull_apply, StarAlgEquiv.apply_symm_apply]
  have m : φ ∈ openSegment ℝ (pull T.symm a) (pull T.symm b) := by
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [← back, ← e]
    ext X
    rfl
  obtain ⟨h1, h2⟩ := (mem_extremePoints.mp h).2 _ (pull_state _ ha) _ (pull_state _ hb) m
  exact ⟨by rw [← pull_pull T a, h1], by rw [← pull_pull T b, h2]⟩

theorem rot_energy {G : Internal} (hG : G.conjTranspose = G) {κ g : ℝ} (h : Conserved G κ g)
    (t : ℝ) (n : ℕ) : rot G hG t (energy κ g n) = energy κ g n := by
  rw [energy, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => rot_fixed hG ?_ t
  obtain ⟨m, hm⟩ := in_cube {x, next r x}
  exact (eventually_ge_atTop m).mono fun n hn => h _ _ _ _ _
    (cube_mono hn (hm (by simp))) (cube_mono hn (hm (by simp)))

theorem pull_ground {G : Internal} (hG : G.conjTranspose = G) {κ g : ℝ} (h : Conserved G κ g)
    (t : ℝ) {φ : CAR →L[ℂ] ℂ} (hφ : IsGround κ g φ) : IsGround κ g (pull (rot G hG t) φ) := by
  refine ⟨pull_state _ hφ.1, fun n X hX => ?_⟩
  have := hφ.2 n _ (rot_local hG t hX)
  have e : rot G hG t (star X * (energy κ g n * X - X * energy κ g n)) =
      star (rot G hG t X) * (energy κ g n * rot G hG t X - rot G hG t X * energy κ g n) := by
    rw [map_mul, map_star, map_sub, map_mul, map_mul, rot_energy hG h]
  rwa [pull_apply, e]

/-! ## The four means -/

/-- φ is a pure ground state whose cube means of S₁, S₂, P₁, P₂ converge
to the entries of v. -/
def Realized (κ g : ℝ) (v : Means ℝ) : Prop :=
  ∃ φ, IsGround κ g φ ∧ IsPure φ ∧
    Tendsto (fun n => φ (mean (S 1) n)) atTop (𝓝 (v.a : ℂ)) ∧
    Tendsto (fun n => φ (mean (S 2) n)) atTop (𝓝 (v.b : ℂ)) ∧
    Tendsto (fun n => φ (mean (P 1) n)) atTop (𝓝 (v.c : ℂ)) ∧
    Tendsto (fun n => φ (mean (P 2) n)) atTop (𝓝 (v.d : ℂ))

theorem mean_comb {T : CAR ≃⋆ₐ[ℂ] CAR} {F E D : Site → CAR} {p q : ℂ}
    (h : ∀ x, T (F x) = p • E x + q • D x) (n : ℕ) :
    T (mean F n) = p • mean E n + q • mean D n := by
  rw [mean, map_smul, map_sum, Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, smul_add, smul_comm _ p, smul_comm _ q]
  rfl

/-- The limit of a rotated mean. -/
theorem lim_comb {T : CAR ≃⋆ₐ[ℂ] CAR} {F E D : Site → CAR} {p q u v w : ℝ} {φ : CAR →L[ℂ] ℂ}
    (h : ∀ x, T (F x) = (p : ℂ) • E x + (q : ℂ) • D x)
    (hu : Tendsto (fun n => φ (mean E n)) atTop (𝓝 (u : ℂ)))
    (hv : Tendsto (fun n => φ (mean D n)) atTop (𝓝 (v : ℂ))) (hw : w = p * u + q * v) :
    Tendsto (fun n => pull T φ (mean F n)) atTop (𝓝 (w : ℂ)) := by
  have e : (fun n => pull T φ (mean F n)) =
      fun n => (p : ℂ) * φ (mean E n) + (q : ℂ) * φ (mean D n) := by
    funext n
    rw [pull_apply, mean_comb h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e, hw]
  push_cast
  exact (hu.const_mul _).add (hv.const_mul _)

theorem three_S (x : Site) (t : ℝ) (D : Dirac) :
    rot (spin 3) (spin_star 3) t (bilinear D (τ 1) x x) =
      (Real.cos t : ℂ) • bilinear D (τ 1) x x + ((-Real.sin t : ℝ) : ℂ) • bilinear D (τ 2) x x ∧
    rot (spin 3) (spin_star 3) t (bilinear D (τ 2) x x) =
      (Real.cos t : ℂ) • bilinear D (τ 2) x x + (Real.sin t : ℂ) • bilinear D (τ 1) x x := by
  have h := spin_plane 3 pauli.1 pauli.2.1 D x t
  refine ⟨h.1.trans ?_, h.2⟩
  rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]

/-- The flavour turn by π about axis 1. -/
theorem half_turn (x : Site) (D : Dirac) :
    rot (spin 1) (spin_star 1) Real.pi (bilinear D (τ 1) x x) =
      ((1:ℝ):ℂ) • bilinear D (τ 1) x x + ((0:ℝ):ℂ) • bilinear D (τ 1) x x ∧
    rot (spin 1) (spin_star 1) Real.pi (bilinear D (τ 2) x x) =
      ((-1:ℝ):ℂ) • bilinear D (τ 2) x x + ((0:ℝ):ℂ) • bilinear D (τ 2) x x := by
  constructor
  · rw [spin_fixes 1 rfl]; simp
  · rw [(spin_plane 1 pauli.2.2.1 pauli.2.2.2 D x Real.pi).1, Real.cos_pi, Real.sin_pi]
    simp

theorem symmetries (κ g : ℝ) : Symmetries (Realized κ g) (√2 / 2) := by
  have ax := conserved κ g
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨φ, hg, hp, ha, hb, hc, hd⟩
    have e : 2 * -(Real.pi / 8) = -(Real.pi / 4) := by ring
    have hS (j : Fin 4) (x : Site) : rot axial axial_star (-(Real.pi/8)) (S j x) =
        ((√2/2 : ℝ) : ℂ) • S j x + ((√2/2 : ℝ) : ℂ) • P j x := by
      rw [(axial_rotates j x _).1, e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
    have hP (j : Fin 4) (x : Site) : rot axial axial_star (-(Real.pi/8)) (P j x) =
        ((√2/2 : ℝ) : ℂ) • P j x + ((-(√2/2) : ℝ) : ℂ) • S j x := by
      rw [(axial_rotates j x _).2, e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
    exact ⟨_, pull_ground axial_star ax.1 _ hg, pull_pure _ hp,
      lim_comb (hS 1) ha hc (by simp only [NJL.axial]; ring),
      lim_comb (hS 2) hb hd (by simp only [NJL.axial]; ring),
      lim_comb (hP 1) hc ha (by simp only [NJL.axial]; ring),
      lim_comb (hP 2) hd hb (by simp only [NJL.axial]; ring)⟩
  · rintro v ⟨φ, hg, hp, ha, hb, hc, hd⟩
    have h (D : Dirac) (x : Site) := three_S x (-(Real.pi/4)) D
    simp only [Real.cos_neg, Real.sin_neg, neg_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h
    exact ⟨_, pull_ground (spin_star 3) ax.2.1 _ hg, pull_pure _ hp,
      lim_comb (fun x => (h γ₀ x).1) ha hb (by simp only [NJL.plus]; ring),
      lim_comb (fun x => (h γ₀ x).2) hb ha (by simp only [NJL.plus]; ring),
      lim_comb (fun x => (h _ x).1) hc hd (by simp only [NJL.plus]; ring),
      lim_comb (fun x => (h _ x).2) hd hc (by simp only [NJL.plus]; ring)⟩
  · rintro v ⟨φ, hg, hp, ha, hb, hc, hd⟩
    have h (D : Dirac) (x : Site) := three_S x (Real.pi/4) D
    simp only [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
    exact ⟨_, pull_ground (spin_star 3) ax.2.1 _ hg, pull_pure _ hp,
      lim_comb (fun x => (h γ₀ x).1) ha hb (by simp only [NJL.minus]; ring),
      lim_comb (fun x => (h γ₀ x).2) hb ha (by simp only [NJL.minus]; ring),
      lim_comb (fun x => (h _ x).1) hc hd (by simp only [NJL.minus]; ring),
      lim_comb (fun x => (h _ x).2) hd hc (by simp only [NJL.minus]; ring)⟩
  · rintro v ⟨φ, hg, hp, ha, hb, hc, hd⟩
    exact ⟨_, pull_ground (spin_star 1) ax.2.2 _ hg, pull_pure _ hp,
      lim_comb (fun x => (half_turn x γ₀).1) ha ha (by simp only [NJL.turn]; ring),
      lim_comb (fun x => (half_turn x γ₀).2) hb hb (by simp only [NJL.turn]; ring),
      lim_comb (fun x => (half_turn x _).1) hc hc (by simp only [NJL.turn]; ring),
      lim_comb (fun x => (half_turn x _).2) hd hd (by simp only [NJL.turn]; ring)⟩

/-- One pure ground state with four convergent means and a positive first
mean gives one with both required means positive. -/
theorem from_one_mean {κ g : ℝ} {v : Means ℝ} (hv : Realized κ g v) (ha : 0 < v.a) :
    ∃ ψ, IsGround κ g ψ ∧ IsPure ψ ∧ ∃ s p : ℝ, 0 < s ∧ 0 < p ∧
      Tendsto (fun n => ψ (mean (S 1) n)) atTop (𝓝 (s : ℂ)) ∧
      Tendsto (fun n => ψ (mean (P 2) n)) atTop (𝓝 (p : ℂ)) := by
  obtain ⟨w, ⟨ψ, hg, hp, h1, _, _, h4⟩, hs, hd⟩ := orbit (symmetries κ g) v hv ha
  exact ⟨ψ, hg, hp, w.a, w.d, hs, hd, h1, h4⟩

/-- What is left of the target after the rotation step. -/
theorem coexistence_of_one_mean {κ g : ℝ} (h : ∃ v, Realized κ g v ∧ 0 < v.a) :
    Coexistence κ g := by
  obtain ⟨v, hv, ha⟩ := h
  exact from_one_mean hv ha

#print axioms coexistence_of_one_mean
#print axioms symmetries
#print axioms pull_pure
#print axioms pull_ground
end
end NJL.Model
