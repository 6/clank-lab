import Reflections
import Evolution

/-! The shifts of the torus, with the sign of the antiperiodic condition at
the seam, are conjugations by unitaries of the torus algebra and fix the
torus Hamiltonian. In the limit
they give an action of ℤ³ by shifts of the CAR algebra. -/
namespace NJL.Model
open Filter Topology
noncomputable section

/-! ## Action on bilinears -/

theorem map_bilinear (σ : CAR ≃⋆ₐ[ℂ] CAR) {a b : ℝ} {x y x' y' : Site}
    (hx : ∀ d f, σ (field ⟨x, d, f⟩) = (a:ℂ) • field ⟨x', d, f⟩)
    (hy : ∀ d f, σ (field ⟨y, d, f⟩) = (b:ℂ) • field ⟨y', d, f⟩) (D : Dirac) (T : Flavour) :
    σ (bilinear D T x y) = ((a * b : ℝ) : ℂ) • bilinear D T x' y' := by
  simp only [bilinear, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, map_mul, map_star, hx, hy, star_smul, smul_mul_smul_comm, smul_smul, smul_smul,
    RCLike.star_def, Complex.conj_ofReal]
  congr 1
  push_cast; ring

theorem map_bond (σ : CAR ≃⋆ₐ[ℂ] CAR) {a b : ℝ} (ha : a * a = 1) (hb : b * b = 1) {x y x' y' : Site}
    (hx : ∀ d f, σ (field ⟨x, d, f⟩) = (a:ℂ) • field ⟨x', d, f⟩)
    (hy : ∀ d f, σ (field ⟨y, d, f⟩) = (b:ℂ) • field ⟨y', d, f⟩) (κ g s : ℝ) (r : Fin 3) :
    σ (bond κ g s r x y) = bond κ g (a * b * s) r x' y' := by
  have hS (j) : σ (S j x) = S j x' := by
    rw [S, map_bilinear σ hx hx, ha, Complex.ofReal_one, one_smul]; rfl
  have hS' (j) : σ (S j y) = S j y' := by
    rw [S, map_bilinear σ hy hy, hb, Complex.ofReal_one, one_smul]; rfl
  have hP (j) : σ (P j x) = P j x' := by
    rw [P, map_bilinear σ hx hx, ha, Complex.ofReal_one, one_smul]; rfl
  have hP' (j) : σ (P j y) = P j y' := by
    rw [P, map_bilinear σ hy hy, hb, Complex.ofReal_one, one_smul]; rfl
  simp only [bond, map_sub, map_smul, map_sum, map_add, map_mul, hS, hS', hP, hP',
    map_bilinear σ hx hy, map_bilinear σ hy hx]
  congr 1
  rw [mul_comm b a, ← smul_sub, smul_smul]
  congr 1
  push_cast; ring

/-! ## The torus -/

theorem seam_sq (L : ℕ) (r : Fin 3) (x : Site) : seam L r x * seam L r x = 1 := by
  unfold seam; split_ifs <;> norm_num

theorem wrap_injOn (L : ℕ) (r : Fin 3) : Set.InjOn (wrap L r) (torus L) := fun x hx y hy h => by
  rw [← unwrap_wrap r hx, h, unwrap_wrap r hy]

theorem wrap_comm (L : ℕ) (r s : Fin 3) (x : Site) :
    wrap L r (wrap L s x) = wrap L s (wrap L r x) := by
  rcases eq_or_ne r s with rfl | h
  · rfl
  · simp only [wrap, Function.update_of_ne h, Function.update_of_ne h.symm]
    exact Function.update_comm h.symm _ _ _

theorem seam_wrap {L : ℕ} {r s : Fin 3} (h : r ≠ s) (x : Site) : seam L r (wrap L s x) = seam L r x := by
  simp [seam, wrap, Function.update_of_ne h]

theorem seam_shift (L : ℕ) (r s : Fin 3) (x : Site) :
    seam L r x * seam L r (wrap L s x) * seam L s x = seam L s (wrap L r x) := by
  rcases eq_or_ne r s with rfl | h
  · rw [mul_right_comm, seam_sq, one_mul]
  · rw [seam_wrap h, seam_wrap h.symm, seam_sq, one_mul]

theorem sum_wrap {M : Type} [AddCommMonoid M] (L : ℕ) (r : Fin 3) (F : Site → M) :
    ∑ x ∈ torus L, F (wrap L r x) = ∑ x ∈ torus L, F x := by
  classical
  have e : (torus L).image (wrap L r) = torus L :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact wrap_mem r hx) (Finset.card_image_of_injOn (wrap_injOn L r)).ge
  conv_rhs => rw [← e]
  rw [Finset.sum_image (wrap_injOn L r)]

/-- σ moves the fields on the torus one step, with a sign at the seam. -/
def IsShift (L : ℕ) (r : Fin 3) (σ : CAR ≃⋆ₐ[ℂ] CAR) : Prop :=
  ∀ x ∈ torus L, ∀ d f, σ (field ⟨x, d, f⟩) = (seam L r x : ℂ) • field ⟨wrap L r x, d, f⟩

/-- The signed shift of the torus by one step. -/
theorem torus_shift (L : ℕ) (r : Fin 3) : ∃ σ : CAR ≃⋆ₐ[ℂ] CAR,
    IsShift L r σ ∧ Reflections.Inner (torusAlgebra L) σ := by
  classical
  have fin : {m : Mode | m.x ∈ torus L}.Finite :=
    Set.Finite.of_injOn (f := Mode.equiv) (t := (torus L : Set Site) ×ˢ Set.univ)
      (fun m hm => ⟨hm, trivial⟩) (Mode.equiv.injective.injOn)
      ((torus L).finite_toSet.prod Set.finite_univ)
  have : Finite {m : Mode // m.x ∈ torus L} := fin
  let w : {m : Mode // m.x ∈ torus L} → {m : Mode // m.x ∈ torus L} :=
    fun m => ⟨⟨wrap L r m.1.x, m.1.d, m.1.f⟩, wrap_mem r m.2⟩
  have inj : Function.Injective w := by
    rintro ⟨⟨x, d, f⟩, hm⟩ ⟨⟨y, e, h⟩, hn⟩ h1
    have h2 := congrArg (fun m : {m : Mode // m.x ∈ torus L} => m.1) h1
    simp only [w, Mode.mk.injEq] at h2
    obtain ⟨h3, rfl, rfl⟩ := h2
    obtain rfl := wrap_injOn L r hm hn h3
    rfl
  obtain ⟨σ, hσ, iσ⟩ := Reflections.permute (Equiv.ofBijective w (Finite.injective_iff_bijective.mp inj))
  obtain ⟨ρ, hρ, iρ⟩ := Reflections.signs (fin.toFinset.filter fun m => m.x r = L)
  have mem (m : Mode) (hm : m.x ∈ torus L) : field m ∈ torusAlgebra L :=
    StarAlgebra.subset_adjoin ℂ _ ⟨m, hm, rfl⟩
  refine ⟨ρ.trans σ, fun x hx d f => ?_, (iρ _ fun m hm => mem m (by simpa using
    (Finset.mem_filter.mp hm).1)).trans (iσ _ mem)⟩
  change σ (ρ (field ⟨x, d, f⟩)) = _
  rw [hρ, map_smul, hσ,
    Equiv.Perm.ofSubtype_apply_of_mem (p := fun m : Mode => m.x ∈ torus L) _ (a := ⟨x, d, f⟩) hx]
  congr 1
  by_cases h : x r = L <;> simp [seam, h, hx]

/-- Consequences of the action on the fields. -/
theorem torus_shift_fixes {L : ℕ} {r : Fin 3} {σ : CAR ≃⋆ₐ[ℂ] CAR} (h : IsShift L r σ) :
    (∀ κ g, σ (torusEnergy κ g L) = torusEnergy κ g L) ∧
    (∀ D T, ∀ x ∈ torus L, σ (bilinear D T x x) = bilinear D T (wrap L r x) (wrap L r x)) ∧
    ∀ D T, σ (torusMean (fun x => bilinear D T x x) L) = torusMean (fun x => bilinear D T x x) L := by
  have b : ∀ D T, ∀ x ∈ torus L, σ (bilinear D T x x) = bilinear D T (wrap L r x) (wrap L r x) := by
    intro D T x hx
    rw [map_bilinear σ (h x hx) (h x hx), seam_sq,
      Complex.ofReal_one, one_smul]
  refine ⟨fun κ g => ?_, b, fun D T => ?_⟩
  · simp only [torusEnergy, map_sum]
    rw [← sum_wrap L r fun x => ∑ s, bond κ g (seam L s x) s x (wrap L s x)]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun s _ => ?_
    rw [map_bond σ (seam_sq L r x) (seam_sq L r (wrap L s x)) (h x hx)
      (h _ (wrap_mem s hx)), seam_shift, wrap_comm]
  · simp only [torusMean, map_smul, map_sum]
    rw [← sum_wrap L r fun x => bilinear D T x x]
    congr 1
    exact Finset.sum_congr rfl fun x hx => b D T x hx

/-! ## Infinite volume -/

theorem fields_dense : Dense (StarAlgebra.adjoin ℂ (Set.range field) : Set CAR) :=
  local_dense.mono (by
    rintro X ⟨s, hX⟩
    exact StarAlgebra.adjoin_mono (Set.image_subset_range _ _) hX)

/-- Convergence on the fields gives convergence on polynomials. -/
theorem converges_fields {T : ℕ → CAR ≃⋆ₐ[ℂ] CAR}
    (h : ∀ m, ∃ Y, Tendsto (fun n => T n (field m)) atTop (𝓝 Y)) {X : CAR}
    (hX : X ∈ StarAlgebra.adjoin ℂ (Set.range field)) :
    ∃ Y, Tendsto (fun n => T n X) atTop (𝓝 Y) := by
  induction hX using StarAlgebra.adjoin_induction with
  | mem X hX => obtain ⟨m, rfl⟩ := hX; exact h m
  | algebraMap c =>
    exact ⟨algebraMap ℂ CAR c, tendsto_const_nhds.congr fun n => (AlgHomClass.commutes (T n) c).symm⟩
  | add X Y _ _ hx hy =>
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    exact ⟨x + y, (hx.add hy).congr fun n => (map_add (T n) X Y).symm⟩
  | mul X Y _ _ hx hy =>
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    exact ⟨x * y, (hx.mul hy).congr fun n => (map_mul (T n) X Y).symm⟩
  | star X _ hx =>
    obtain ⟨x, hx⟩ := hx
    exact ⟨star x, hx.star.congr fun n => (map_star (T n) X).symm⟩

/-- An automorphism is determined by its values on the fields. -/
theorem auto_ext {σ τ : CAR ≃⋆ₐ[ℂ] CAR} (h : ∀ m, σ (field m) = τ (field m)) (X : CAR) : σ X = τ X := by
  have iso (T : CAR ≃⋆ₐ[ℂ] CAR) : Continuous T := (Isometry.of_dist_eq (Limit.dist_map T)).continuous
  refine congrFun ((iso σ).ext_on fields_dense (iso τ) fun X hX => ?_) X
  induction hX using StarAlgebra.adjoin_induction with
  | mem X hX => obtain ⟨m, rfl⟩ := hX; exact h m
  | algebraMap c => rw [AlgHomClass.commutes, AlgHomClass.commutes]
  | add X Y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul X Y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | star X _ hx => rw [map_star, map_star, hx]

theorem eventually_inside (x : Site) (r : Fin 3) :
    ∀ᶠ L : ℕ in atTop, x ∈ torus L ∧ seam L r x = 1 ∧ wrap L r x = next r x := by
  obtain ⟨n, hn⟩ := in_cube {x}
  have hx := mem_cube.mp (hn (Finset.mem_singleton_self x))
  filter_upwards [eventually_ge_atTop (n+1)] with L hL
  have ne : x r ≠ L := by have := hx r; omega
  refine ⟨mem_torus.mpr fun i => ?_, by simp [seam, ne], by simp [wrap, next, ne]⟩
  have := hx i
  omega

/-- One step in direction r, as the limit of the torus shifts. -/
theorem step_shift (r : Fin 3) (σ : ℕ → CAR ≃⋆ₐ[ℂ] CAR) (hσ : ∀ L, IsShift L r (σ L)) :
    ∃ T : CAR ≃⋆ₐ[ℂ] CAR, (∀ x d f, T (field ⟨x, d, f⟩) = field ⟨next r x, d, f⟩) ∧
      ∀ X, Tendsto (fun L => σ L X) atTop (𝓝 (T X)) := by
  have ev (x : Site) (d f) : ∀ᶠ L in atTop, σ L (field ⟨x, d, f⟩) = field ⟨next r x, d, f⟩ := by
    filter_upwards [eventually_inside x r] with L ⟨h1, h2, h3⟩
    rw [hσ L _ h1, h2, h3, Complex.ofReal_one, one_smul]
  have back (x : Site) (d f) :
      ∀ᶠ L in atTop, (σ L).symm (field ⟨x, d, f⟩) = field ⟨Function.update x r (x r - 1), d, f⟩ := by
    filter_upwards [ev (Function.update x r (x r - 1)) d f] with L h
    have e : next r (Function.update x r (x r - 1)) = x := by simp [next]
    rw [e] at h
    rw [← h, StarAlgEquiv.symm_apply_apply]
  obtain ⟨T, hT, _⟩ := Limit.automorphism σ fields_dense
    (fun X hX => converges_fields (fun m => ⟨_, tendsto_const_nhds.congr'
      ((ev m.x m.d m.f).mono fun _ h => h.symm)⟩) hX)
    (fun X hX => converges_fields (T := fun n => (σ n).symm) (fun m => ⟨_, tendsto_const_nhds.congr'
      ((back m.x m.d m.f).mono fun _ h => h.symm)⟩) hX)
  exact ⟨T, fun x d f => tendsto_nhds_unique (hT _)
    (tendsto_const_nhds.congr' ((ev x d f).mono fun _ h => h.symm)), hT⟩

/-- The shifts of ℤ³. -/
theorem shifts : ∃ T : Site → CAR ≃⋆ₐ[ℂ] CAR,
    (∀ k x d f, T k (field ⟨x, d, f⟩) = field ⟨k + x, d, f⟩) ∧
    (∀ X, T 0 X = X) ∧ ∀ k l X, T (k + l) X = T k (T l X) := by
  let Good : Site → Prop := fun k =>
    ∃ T : CAR ≃⋆ₐ[ℂ] CAR, ∀ x d f, T (field ⟨x, d, f⟩) = field ⟨k + x, d, f⟩
  have zero : Good 0 := ⟨StarAlgEquiv.refl ℂ CAR, fun x d f => by simp⟩
  have add {k l : Site} (hk : Good k) (hl : Good l) : Good (k + l) := by
    obtain ⟨T, hT⟩ := hk
    obtain ⟨U, hU⟩ := hl
    refine ⟨U.trans T, fun x d f => ?_⟩
    change T (U _) = _
    rw [hU, hT, add_assoc]
  have neg {k : Site} (hk : Good k) : Good (-k) := by
    obtain ⟨T, hT⟩ := hk
    refine ⟨T.symm, fun x d f => ?_⟩
    have := hT (-k + x) d f
    rw [add_neg_cancel_left] at this
    rw [← this, StarAlgEquiv.symm_apply_apply]
  have unit (r : Fin 3) : Good (Pi.single r 1) := by
    choose σ hσ _ using fun L => torus_shift L r
    obtain ⟨T, hT, _⟩ := step_shift r σ hσ
    refine ⟨T, fun x d f => ?_⟩
    rw [hT]
    congr 2
    funext i
    rcases eq_or_ne i r with rfl | h
    · simp [next, add_comm]
    · simp [next, h]
  let G : AddSubgroup Site := ⟨⟨⟨{k | Good k}, add⟩, zero⟩, neg⟩
  have all (k : Site) : Good k := by
    have e : k = ∑ r, k r • Pi.single r (1:ℤ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact G.sum_mem fun r _ => G.zsmul_mem (unit r) _
  choose T hT using all
  refine ⟨T, hT, fun X => ?_, fun k l X => ?_⟩
  · exact auto_ext (σ := T 0) (τ := StarAlgEquiv.refl ℂ CAR) (fun m => by
      change _ = field m
      rw [hT 0 m.x m.d m.f, zero_add]) X
  · exact auto_ext (σ := T (k + l)) (τ := (T l).trans (T k)) (fun m => by
      change _ = T k (T l (field m))
      rw [hT _ m.x m.d m.f, hT _ m.x m.d m.f, hT, add_assoc]) X

/-- Any family as in `shifts` contains the limits of `step_shift`. -/
theorem shift_limit {T : Site → CAR ≃⋆ₐ[ℂ] CAR}
    (hT : ∀ k x d f, T k (field ⟨x, d, f⟩) = field ⟨k + x, d, f⟩) (r : Fin 3)
    (σ : ℕ → CAR ≃⋆ₐ[ℂ] CAR) (hσ : ∀ L, IsShift L r (σ L)) (X : CAR) :
    Tendsto (fun L => σ L X) atTop (𝓝 (T (Pi.single r 1) X)) := by
  obtain ⟨S, hS, lim⟩ := step_shift r σ hσ
  have e : S X = T (Pi.single r 1) X := auto_ext (fun m => by
    rw [hS m.x m.d m.f, hT _ m.x m.d m.f]
    congr 2
    funext i
    rcases eq_or_ne i r with rfl | h
    · simp [next, add_comm]
    · simp [next, h]) X
  exact e ▸ lim X

#print axioms torus_shift
#print axioms torus_shift_fixes
#print axioms step_shift
#print axioms shifts
#print axioms shift_limit
end
end NJL.Model
