import CdTwo.Mod

/-!
Presentations with at most as many relators as generators, and what they say about the ranks in a
finite free resolution of length two. This replaces the Euler characteristic of a free product of
surface groups and free groups.
-/

open Module

namespace CdTwo

/-! ### Ranks -/

section rank

variable {K : Type} [Group K]

/-- The group ring satisfies the rank condition, by augmentation to the integers. -/
lemma rank_le {ι κ : Type} [Fintype ι] [Fintype κ] (f : (ι → ZG K) →ₗ[ZG K] (κ → ZG K))
    (hf : Function.Surjective f) : Fintype.card κ ≤ Fintype.card ι := by
  classical
  let A : (ι → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    ∑ i, (LinearMap.toSpanSingleton ℤ (κ → ℤ) fun k => aug K (f (Pi.single i 1) k)).comp
      (LinearMap.proj i)
  have hA : ∀ x : ι → ZG K, A (fun i => aug K (x i)) = fun k => aug K (f x k) := by
    intro x
    have hx : x = ∑ i, x i • (Pi.single i (1 : ZG K) : ι → ZG K) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    funext k
    simp [A, map_sum, Finset.sum_apply]
  refine card_le_of_surjective ℤ A fun y => ?_
  obtain ⟨x, hx⟩ := hf fun k => MonoidAlgebra.single 1 (y k)
  refine ⟨fun i => aug K (x i), ?_⟩
  rw [hA, hx]; funext k; simp

end rank

/-! ### Schanuel's lemma -/

section schanuel

variable {R : Type} [Ring R]

/-- Schanuel's lemma. -/
lemma schanuel {P Q T : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup T] [Module R T] [Projective R P] [Projective R Q] (p : P →ₗ[R] T) (q : Q →ₗ[R] T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Nonempty ((LinearMap.ker p × Q) ≃ₗ[R] (LinearMap.ker q × P)) := by
  obtain ⟨u, hu⟩ := Module.projective_lifting_property q p hq
  obtain ⟨v, hv⟩ := Module.projective_lifting_property p q hp
  have hu : ∀ x, q (u x) = p x := fun x => LinearMap.congr_fun hu x
  have hv : ∀ x, p (v x) = q x := fun x => LinearMap.congr_fun hv x
  refine ⟨{
    toFun := fun z => (⟨z.2 - u (z.1 + v z.2), by
      rw [LinearMap.mem_ker, map_sub, hu, map_add, hv, LinearMap.mem_ker.mp z.1.2]; simp⟩,
      z.1 + v z.2)
    invFun := fun z => (⟨z.2 - v (z.1 + u z.2), by
      rw [LinearMap.mem_ker, map_sub, hv, map_add, hu, LinearMap.mem_ker.mp z.1.2]; simp⟩,
      z.1 + u z.2)
    map_add' := fun z w => by
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
    map_smul' := fun r z => by
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp [smul_sub, smul_add]
      · simp [smul_add]
    left_inv := fun z => by
      refine Prod.ext (Subtype.ext ?_) ?_ <;> simp
    right_inv := fun z => by
      refine Prod.ext (Subtype.ext ?_) ?_ <;> simp }⟩

end schanuel

/-! ### Finite free resolutions -/

/-- There is an exact sequence `0 → ℤ[K]^c₂ → ℤ[K]^c₁ → ℤ[K]^c₀ → ℤ → 0`. -/
def FinRes (K : Type) [Group K] (c₂ c₁ c₀ : ℕ) : Prop :=
  ∃ (d₂ : (Fin c₂ → ZG K) →ₗ[ZG K] (Fin c₁ → ZG K)) (d₁ : (Fin c₁ → ZG K) →ₗ[ZG K] (Fin c₀ → ZG K))
    (e : (Fin c₀ → ZG K) →ₗ[ZG K] Triv K),
    Function.Injective d₂ ∧ Function.Exact d₂ d₁ ∧ Function.Exact d₁ e ∧ Function.Surjective e

/-- Integral cohomological dimension at most one: there is an exact sequence `0 → P₁ → P₀ → ℤ → 0`
with projective modules. -/
def CdLeOne (K : Type) [Group K] : Prop :=
  ∃ (P₁ P₀ : Type) (_ : AddCommGroup P₁) (_ : Module (ZG K) P₁) (_ : AddCommGroup P₀)
    (_ : Module (ZG K) P₀) (i : P₁ →ₗ[ZG K] P₀) (p : P₀ →ₗ[ZG K] Triv K),
    Projective (ZG K) P₁ ∧ Projective (ZG K) P₀ ∧
    Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p

section compare

variable {K : Type} [Group K] {c₂ c₁ c₀ : ℕ}

/-- With cohomological dimension at most one, the alternating sum of ranks is at most one. -/
theorem FinRes.not_cdLeOne (h : FinRes K c₂ c₁ c₀) (hc : c₁ + 1 < c₂ + c₀) : ¬ CdLeOne K := by
  rintro ⟨P₁, P₀, _, _, _, _, i, p, hP₁, hP₀, hi, hip, hp⟩
  obtain ⟨d₂, d₁, e, h2, h21, h1, h0⟩ := h
  -- the kernel of `e` is projective
  obtain ⟨φ⟩ := schanuel p e hp h0
  let ψ : P₁ ≃ₗ[ZG K] LinearMap.ker p :=
    (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hip).symm)
  have : Projective (ZG K) (LinearMap.ker p) := .of_equiv ψ
  have : Projective (ZG K) (LinearMap.ker e × P₀) := .of_equiv φ
  have : Projective (ZG K) (LinearMap.ker e) :=
    .of_split (LinearMap.inl _ _ P₀) (LinearMap.fst _ _ P₀) (by ext; rfl)
  -- so `d₁` splits, and `d₂` has a retraction
  let d₁' : (Fin c₁ → ZG K) →ₗ[ZG K] LinearMap.ker e := d₁.codRestrict _ fun x => h1.apply_apply_eq_zero x
  have hd : Function.Surjective d₁' := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx⟩ := (h1 y).mp hy; exact ⟨x, Subtype.ext hx⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property d₁' LinearMap.id hd
  have hσ : ∀ y, d₁' (σ y) = y := fun y => LinearMap.congr_fun hσ y
  obtain ⟨u, hu⟩ := h0 (show Triv K from (1 : ℤ))
  -- a surjection of free modules
  let ε : ZG K →ₗ[ZG K] (Fin c₀ → ZG K) := LinearMap.toSpanSingleton _ _ u
  have key : ∀ (z : Fin c₂ → ZG K) (w : Fin c₀ → ZG K), ∃ (y : Fin c₁ → ZG K) (r : ZG K),
      y - σ (d₁' y) = d₂ z ∧ d₁ y + r • u = w := by
    intro z w
    let r : ZG K := MonoidAlgebra.single 1 (show ℤ from e w)
    have hr : e (w - r • u) = 0 := by
      rw [map_sub, map_smul, hu, triv_smul, aug_single]
      exact (by intro z; ring : ∀ z : ℤ, z - z * 1 = 0) (show ℤ from e w)
    let k : LinearMap.ker e := ⟨w - r • u, hr⟩
    have h3 : d₁' (d₂ z) = 0 := Subtype.ext (h21.apply_apply_eq_zero z)
    refine ⟨d₂ z + σ k, r, ?_, ?_⟩
    · rw [map_add, h3, hσ, zero_add]; abel
    · have : d₁ (σ k) = w - r • u := congrArg Subtype.val (hσ k)
      rw [map_add, h21.apply_apply_eq_zero, this]; abel
  let π : (Fin c₁ → ZG K) →ₗ[ZG K] LinearMap.range d₂ :=
    (LinearMap.id - σ ∘ₗ d₁').codRestrict _ fun y => by
      have : d₁' (y - σ (d₁' y)) = 0 := by rw [map_sub, hσ, sub_self]
      exact (h21 _).mp (congrArg Subtype.val this)
  let ρ := (LinearEquiv.ofInjective d₂ h2).symm.toLinearMap ∘ₗ π
  let Θ : ((Fin c₁ → ZG K) × ZG K) →ₗ[ZG K] ((Fin c₂ → ZG K) × (Fin c₀ → ZG K)) :=
    (ρ ∘ₗ LinearMap.fst _ _ _).prod (d₁ ∘ₗ LinearMap.fst _ _ _ + ε ∘ₗ LinearMap.snd _ _ _)
  have hΘ : Function.Surjective Θ := by
    rintro ⟨z, w⟩
    obtain ⟨y, r, h3, h4⟩ := key z w
    refine ⟨(y, r), Prod.ext ?_ h4⟩
    show (LinearEquiv.ofInjective d₂ h2).symm (π y) = z
    rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext h3
  let E1 : (Fin c₁ ⊕ Unit → ZG K) ≃ₗ[ZG K] ((Fin c₁ → ZG K) × ZG K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).trans
      ((LinearEquiv.refl _ _).prodCongr (LinearEquiv.funUnique Unit _ _))
  let E2 := (LinearEquiv.sumArrowLequivProdArrow (Fin c₂) (Fin c₀) (ZG K) (ZG K)).symm
  have := rank_le (E2.toLinearMap ∘ₗ Θ ∘ₗ E1.toLinearMap)
    (E2.surjective.comp (hΘ.comp E1.surjective))
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at this
  omega

/-- Two partial resolutions compared: the ranks of a resolution of length two are controlled by any
exact sequence `ℤ[K]^β → ℤ[K]^α → ℤ[K] → ℤ → 0`. -/
theorem FinRes.bound (h : FinRes K c₂ c₁ c₀) {α β : Type} [Finite α] [Finite β]
    (δ₂ : (β →₀ ZG K) →ₗ[ZG K] (α →₀ ZG K)) (δ₁ : (α →₀ ZG K) →ₗ[ZG K] ZG K)
    (δ₀ : ZG K →ₗ[ZG K] Triv K) (g2 : Function.Exact δ₂ δ₁) (g1 : Function.Exact δ₁ δ₀)
    (g0 : Function.Surjective δ₀) : c₂ + (Nat.card α + c₀) ≤ Nat.card β + (c₁ + 1) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨d₂, d₁, e, h2, h21, h1, h0⟩ := h
  let F1 := (Fin c₁ → ZG K) × ZG K
  let F2 := (α →₀ ZG K) × (Fin c₀ → ZG K)
  obtain ⟨φ⟩ := schanuel e δ₀ h0 g0
  -- the two next modules cover the same module
  let d₁' : (Fin c₁ → ZG K) →ₗ[ZG K] LinearMap.ker e := d₁.codRestrict _ fun x => h1.apply_apply_eq_zero x
  let δ₁' : (α →₀ ZG K) →ₗ[ZG K] LinearMap.ker δ₀ := δ₁.codRestrict _ fun x => g1.apply_apply_eq_zero x
  have hd : Function.Surjective d₁' := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx⟩ := (h1 y).mp hy; exact ⟨x, Subtype.ext hx⟩
  have hδ : Function.Surjective δ₁' := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx⟩ := (g1 y).mp hy; exact ⟨x, Subtype.ext hx⟩
  let p : F1 →ₗ[ZG K] (LinearMap.ker δ₀ × (Fin c₀ → ZG K)) :=
    φ.toLinearMap ∘ₗ (d₁'.prodMap LinearMap.id)
  let q : F2 →ₗ[ZG K] (LinearMap.ker δ₀ × (Fin c₀ → ZG K)) := δ₁'.prodMap LinearMap.id
  have hp : Function.Surjective p := φ.surjective.comp (hd.prodMap Function.surjective_id)
  have hq : Function.Surjective q := hδ.prodMap Function.surjective_id
  obtain ⟨χ⟩ := schanuel p q hp hq
  -- the kernels
  have kp : ∀ x : LinearMap.ker p, ∃ z, (d₂ z, (0 : ZG K)) = x.1 := by
    rintro ⟨⟨y, r⟩, hx⟩
    have : (d₁' y, r) = 0 := φ.injective (by rw [map_zero]; exact hx)
    obtain ⟨z, hz⟩ := (h21 y).mp (congrArg Subtype.val (congrArg Prod.fst this))
    exact ⟨z, Prod.ext hz (congrArg Prod.snd this).symm⟩
  let a : LinearMap.ker p →ₗ[ZG K] (Fin c₂ → ZG K) :=
    (LinearEquiv.ofInjective d₂ h2).symm.toLinearMap ∘ₗ
      ((LinearMap.fst _ _ _ ∘ₗ (LinearMap.ker p).subtype).codRestrict (LinearMap.range d₂)
        fun x => by obtain ⟨z, hz⟩ := kp x; exact ⟨z, congrArg Prod.fst hz⟩)
  have ha : Function.Surjective a := by
    intro z
    refine ⟨⟨(d₂ z, 0), ?_⟩, ?_⟩
    · show φ (d₁' (d₂ z), (0 : ZG K)) = 0
      have : d₁' (d₂ z) = 0 := Subtype.ext (h21.apply_apply_eq_zero z)
      rw [this]; exact map_zero _
    · show (LinearEquiv.ofInjective d₂ h2).symm _ = z
      rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext rfl
  let b : (β →₀ ZG K) →ₗ[ZG K] LinearMap.ker q :=
    (LinearMap.inl _ _ _ ∘ₗ δ₂).codRestrict _ fun x => by
      show (δ₁' (δ₂ x), (0 : Fin c₀ → ZG K)) = 0
      have : δ₁' (δ₂ x) = 0 := Subtype.ext (g2.apply_apply_eq_zero x)
      rw [this]; rfl
  have hb : Function.Surjective b := by
    rintro ⟨⟨y, r⟩, hx⟩
    have hx : (δ₁' y, r) = 0 := hx
    obtain ⟨z, hz⟩ := (g2 y).mp (congrArg Subtype.val (congrArg Prod.fst hx))
    exact ⟨z, Subtype.ext (Prod.ext hz (congrArg Prod.snd hx).symm)⟩
  let Θ : ((β →₀ ZG K) × F1) →ₗ[ZG K] ((Fin c₂ → ZG K) × F2) :=
    (a.prodMap LinearMap.id) ∘ₗ χ.symm.toLinearMap ∘ₗ (b.prodMap LinearMap.id)
  have hΘ : Function.Surjective Θ :=
    (ha.prodMap Function.surjective_id).comp
      (χ.symm.surjective.comp (hb.prodMap Function.surjective_id))
  let U : (Fin c₁ ⊕ Unit → ZG K) ≃ₗ[ZG K] F1 :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).trans
      ((LinearEquiv.refl _ _).prodCongr (LinearEquiv.funUnique Unit _ _))
  let V : (α ⊕ Fin c₀ → ZG K) ≃ₗ[ZG K] F2 :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).trans
      ((Finsupp.linearEquivFunOnFinite _ _ _).symm.prodCongr (LinearEquiv.refl _ _))
  let E1 : (β ⊕ (Fin c₁ ⊕ Unit) → ZG K) ≃ₗ[ZG K] ((β →₀ ZG K) × F1) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).trans
      ((Finsupp.linearEquivFunOnFinite _ _ _).symm.prodCongr U)
  let E2 : (Fin c₂ ⊕ (α ⊕ Fin c₀) → ZG K) ≃ₗ[ZG K] ((Fin c₂ → ZG K) × F2) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).trans ((LinearEquiv.refl _ _).prodCongr V)
  have := rank_le (E2.symm.toLinearMap ∘ₗ Θ ∘ₗ E1.toLinearMap)
    (E2.symm.surjective.comp (hΘ.comp E1.surjective))
  simpa [Fintype.card_sum, Nat.card_eq_fintype_card] using this

end compare

/-! ### Presentations -/

/-- A presentation of `K` with generators `x i` and relators `r j`. -/
structure Pres (K : Type) [Group K] (α β : Type) where
  x : α → K
  r : β → FreeGroup α
  rel : ∀ j, FreeGroup.lift x (r j) = 1
  gen : Subgroup.closure (Set.range x) = ⊤
  uni : ∀ {E : Type} [Group E] (y : α → E), (∀ j, FreeGroup.lift y (r j) = 1) →
    ∃ f : K →* E, ∀ i, f (x i) = y i

namespace Pres

variable {K : Type} [Group K] {α β : Type}

/-- The affine map `m ↦ x • m + v`. -/
noncomputable def aff {M : Type} [AddCommGroup M] [Module (ZG K) M] (x : K) (v : M) : Equiv.Perm M where
  toFun m := (MonoidAlgebra.single x 1 : ZG K) • m + v
  invFun m := (MonoidAlgebra.single x⁻¹ 1 : ZG K) • (m - v)
  left_inv m := by
    show (MonoidAlgebra.single x⁻¹ 1 : ZG K) • (_ + v - v) = m
    rw [add_sub_cancel_right, smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
    exact one_smul _ m
  right_inv m := by
    show (MonoidAlgebra.single x 1 : ZG K) • (MonoidAlgebra.single x⁻¹ 1 : ZG K) • (m - v) + v = m
    rw [smul_smul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]
    rw [show (MonoidAlgebra.single (1 : K) (1 : ℤ) : ZG K) = 1 from rfl, one_smul, sub_add_cancel]

/-- Permutations that are affine with linear part `k`. -/
def IsAff {M : Type} [AddCommGroup M] [Module (ZG K) M] (k : K) (e : Equiv.Perm M) : Prop :=
  ∀ m, e m = (MonoidAlgebra.single k 1 : ZG K) • m + e 0

lemma IsAff.one {M : Type} [AddCommGroup M] [Module (ZG K) M] : IsAff (M := M) (1 : K) 1 := by
  intro m
  rw [show (MonoidAlgebra.single (1 : K) (1 : ℤ) : ZG K) = 1 from rfl, one_smul]
  exact (add_zero m).symm

lemma IsAff.mul {M : Type} [AddCommGroup M] [Module (ZG K) M] {k l : K} {e f : Equiv.Perm M}
    (he : IsAff k e) (hf : IsAff l f) : IsAff (k * l) (e * f) := by
  intro m
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he (f m), he (f 0), hf m, smul_add, smul_smul,
    MonoidAlgebra.single_mul_single, one_mul, add_assoc]

lemma IsAff.inv {M : Type} [AddCommGroup M] [Module (ZG K) M] {k : K} {e : Equiv.Perm M}
    (he : IsAff k e) : IsAff k⁻¹ e⁻¹ := by
  have key : ∀ m, e⁻¹ m = (MonoidAlgebra.single k⁻¹ 1 : ZG K) • (m - e 0) := by
    intro m
    have h := he (e⁻¹ m)
    rw [show e (e⁻¹ m) = m from e.apply_symm_apply m] at h
    conv_rhs => rw [h]
    rw [add_sub_cancel_right, smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
    exact (one_smul (ZG K) _).symm
  intro m
  rw [key m, key 0, ← smul_add]; congr 1; abel

lemma aff_isAff {M : Type} [AddCommGroup M] [Module (ZG K) M] (x : K) (v : M) :
    IsAff x (aff x v) := by
  intro m
  show _ + v = _ + (_ • (0 : M) + v)
  rw [smul_zero, zero_add]

/-- The exact sequence of a presentation. -/
theorem exact (P : Pres K α β) : ∃ (δ₂ : (β →₀ ZG K) →ₗ[ZG K] (α →₀ ZG K)) (δ₁ : (α →₀ ZG K) →ₗ[ZG K] ZG K)
    (δ₀ : ZG K →ₗ[ZG K] Triv K), Function.Exact δ₂ δ₁ ∧ Function.Exact δ₁ δ₀ ∧
      Function.Surjective δ₀ := by
  classical
  let s : K → ZG K := fun k => MonoidAlgebra.single k 1
  have s1 : s 1 = 1 := rfl
  have sm : ∀ k l, s (k * l) = s k * s l := fun k l => by
    simp only [s, MonoidAlgebra.single_mul_single, one_mul]
  let ex : α → (α →₀ ZG K) := fun i => Finsupp.single i 1
  let Y : FreeGroup α →* Equiv.Perm (α →₀ ZG K) := FreeGroup.lift fun i => aff (P.x i) (ex i)
  let D : FreeGroup α → (α →₀ ZG K) := fun w => Y w 0
  let δ₂ : (β →₀ ZG K) →ₗ[ZG K] (α →₀ ZG K) := Finsupp.linearCombination _ fun j => D (P.r j)
  let δ₁ : (α →₀ ZG K) →ₗ[ZG K] ZG K := Finsupp.linearCombination _ fun i => s (P.x i) - 1
  let δ₀ : ZG K →ₗ[ZG K] Triv K :=
    { toFun := fun r => (aug K r : ℤ)
      map_add' := fun r r' => map_add (aug K) r r'
      map_smul' := fun r r' => map_mul (aug K) r r' }
  have hYa : ∀ w, IsAff (FreeGroup.lift P.x w) (Y w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, map_one]; exact .one
    | of i =>
      simp only [Y, FreeGroup.lift_apply_of]; exact aff_isAff _ _
    | inv_of i h => rw [map_inv, map_inv]; exact h.inv
    | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul hb
  have e1 : ∀ i, δ₁ (ex i) = s (P.x i) - 1 := fun i => by simp [δ₁, ex]
  -- the fundamental identity
  have fund : ∀ w, δ₁ (D w) = s (FreeGroup.lift P.x w) - 1 := by
    have mul : ∀ a b, D (a * b) = s (FreeGroup.lift P.x a) • D b + D a := fun a b => by
      show Y (a * b) 0 = _
      rw [map_mul, Equiv.Perm.mul_apply, hYa a (Y b 0)]
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, s1, sub_self]; show δ₁ (Y 1 0) = 0; rw [map_one]; exact map_zero _
    | of i =>
      have : D (FreeGroup.of i) = ex i := by
        show Y _ 0 = _
        simp only [Y, FreeGroup.lift_apply_of]
        show _ • (0 : α →₀ ZG K) + _ = _
        rw [smul_zero, zero_add]
      rw [this, e1, FreeGroup.lift_apply_of]
    | inv_of i h =>
      have h1 := mul (FreeGroup.of i)⁻¹ (FreeGroup.of i)
      rw [inv_mul_cancel] at h1
      have h0 : D 1 = 0 := by show Y 1 0 = 0; rw [map_one]; rfl
      have h2 : D (FreeGroup.of i)⁻¹ = -(s (FreeGroup.lift P.x (FreeGroup.of i)⁻¹) •
          D (FreeGroup.of i)) := by rw [h0] at h1; exact eq_neg_of_add_eq_zero_right h1.symm
      rw [h2, map_neg, map_smul, h, smul_eq_mul, mul_sub, ← sm, map_inv, inv_mul_cancel, s1]
      simp
    | mul a b ha hb =>
      rw [mul, map_add, map_smul, ha, hb, smul_eq_mul, mul_sub, ← sm, map_mul]; simp
  -- the quotient by the relators
  let N := LinearMap.range δ₂
  let M := (α →₀ ZG K) ⧸ N
  let q : (α →₀ ZG K) →ₗ[ZG K] M := N.mkQ
  let Z : FreeGroup α →* Equiv.Perm M := FreeGroup.lift fun i => aff (P.x i) (q (ex i))
  have hZa : ∀ w, IsAff (FreeGroup.lift P.x w) (Z w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, map_one]; exact .one
    | of i => simp only [Z, FreeGroup.lift_apply_of]; exact aff_isAff _ _
    | inv_of i h => rw [map_inv, map_inv]; exact h.inv
    | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul hb
  have hZq : ∀ w m, Z w (q m) = q (Y w m) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => intro m; rw [map_one, map_one]; rfl
    | of i =>
      intro m
      simp only [Z, Y, FreeGroup.lift_apply_of]
      show s (P.x i) • q m + q (ex i) = q (s (P.x i) • m + ex i)
      rw [map_add, map_smul]
    | inv_of i h =>
      intro m
      rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, h,
        show Y (.of i) ((Y (.of i))⁻¹ m) = m from (Y (.of i)).apply_symm_apply m]
    | mul a b ha hb =>
      intro m
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb, ha]
  obtain ⟨f, hf⟩ := P.uni (fun i => aff (P.x i) (q (ex i))) (by
    intro j
    show Z (P.r j) = 1
    ext m
    rw [hZa (P.r j) m, P.rel j]
    have : Z (P.r j) 0 = 0 := by
      have := hZq (P.r j) 0
      rw [map_zero] at this; rw [this]
      refine (Submodule.Quotient.mk_eq_zero N).mpr ⟨Finsupp.single j 1, ?_⟩
      simp [δ₂, D]
    rw [this, add_zero]; exact one_smul (ZG K) m)
  have hfa : ∀ k, IsAff k (f k) := by
    intro k
    have hk : k ∈ Subgroup.closure (Set.range P.x) := by rw [P.gen]; trivial
    induction hk using Subgroup.closure_induction with
    | mem k hk => obtain ⟨i, rfl⟩ := hk; rw [hf]; exact aff_isAff _ _
    | one => rw [map_one]; exact .one
    | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb
    | inv a _ ha => rw [map_inv]; exact ha.inv
  let Λ : ZG K →+ M := (Finsupp.liftAddHom fun k => (zmultiplesHom M (f k 0))).comp
    (MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)
  have hΛ : ∀ k a, Λ (MonoidAlgebra.single k a) = a • f k 0 := fun k a => by
    simp [Λ, MonoidAlgebra.coeffAddEquiv]
  have back : ∀ z, Λ (δ₁ z) = q z := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single i r =>
      induction r using ring_ind with
      | h0 => rw [Finsupp.single_zero, map_zero, map_zero, map_zero]
      | ha r r' h h' => rw [Finsupp.single_add, map_add, map_add, map_add, h, h']
      | hs k a =>
        have t1 : (Finsupp.single i (MonoidAlgebra.single k a) : α →₀ ZG K) =
            a • (s k • ex i) := by
          simp only [ex, s, Finsupp.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.smul_single]
        have t2 : s k * (s (P.x i) - 1) = s (k * P.x i) - s k := by rw [mul_sub, ← sm, mul_one]
        rw [t1, map_zsmul, map_zsmul, map_zsmul, δ₁.map_smul, q.map_smul, e1, smul_eq_mul, t2, map_sub,
          hΛ, hΛ, one_smul, one_smul, map_mul, Equiv.Perm.mul_apply, hfa k (f _ 0), hf]
        refine congrArg (a • ·) ?_
        show s k • (s (P.x i) • (0 : M) + q (ex i)) + f k 0 - f k 0 = s k • q (ex i)
        rw [smul_zero, zero_add, add_sub_cancel_right]
  refine ⟨δ₂, δ₁, δ₀, ?_, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      have := back z
      rw [hz, map_zero] at this
      exact (Submodule.Quotient.mk_eq_zero N).mp this.symm
    · rintro ⟨y, rfl⟩
      induction y using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | single j r =>
        have : δ₂ (Finsupp.single j r) = r • D (P.r j) := by simp [δ₂]
        rw [this, map_smul, fund, P.rel, s1, sub_self, smul_zero]
  · have hs : ∀ k, s k - 1 ∈ LinearMap.range δ₁ := by
      intro k
      have hk : k ∈ Subgroup.closure (Set.range P.x) := by rw [P.gen]; trivial
      induction hk using Subgroup.closure_induction with
      | mem k hk => obtain ⟨i, rfl⟩ := hk; exact ⟨ex i, e1 i⟩
      | one => rw [s1, sub_self]; exact zero_mem _
      | mul a b _ _ ha hb =>
        have : s (a * b) - 1 = s a • (s b - 1) + (s a - 1) := by
          rw [smul_eq_mul, mul_sub, ← sm]; simp
        rw [this]; exact add_mem (Submodule.smul_mem _ _ hb) ha
      | inv a _ ha =>
        have : s a⁻¹ - 1 = -(s a⁻¹ • (s a - 1)) := by
          rw [smul_eq_mul, mul_sub, ← sm, inv_mul_cancel, s1]; simp
        rw [this]; exact neg_mem (Submodule.smul_mem _ _ ha)
    have hr : ∀ r : ZG K, r - MonoidAlgebra.single 1 (aug K r) ∈ LinearMap.range δ₁ := by
      intro r
      induction r using ring_ind with
      | h0 => rw [map_zero, MonoidAlgebra.single_zero, sub_zero]; exact zero_mem _
      | ha r r' h h' =>
        rw [map_add, MonoidAlgebra.single_add, add_sub_add_comm]; exact add_mem h h'
      | hs k a =>
        have : (MonoidAlgebra.single k a : ZG K) - MonoidAlgebra.single 1 (aug K (MonoidAlgebra.single k a)) =
            a • (s k - 1) := by
          rw [aug_single, ← s1, smul_sub]; simp [s, MonoidAlgebra.smul_single]
        rw [this]; exact zsmul_mem (hs k) a
    intro r
    constructor
    · intro h
      have h : aug K r = 0 := h
      have := hr r
      rwa [h, MonoidAlgebra.single_zero, sub_zero] at this
    · rintro ⟨z, rfl⟩
      show aug K (δ₁ z) = 0
      induction z using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | single i r =>
        have : δ₁ (Finsupp.single i r) = r * (s (P.x i) - 1) := by simp [δ₁]
        rw [this, map_mul, map_sub, map_one, aug_single, sub_self, mul_zero]
  · intro z; exact ⟨MonoidAlgebra.single 1 z, aug_single _ _⟩

end Pres

/-- **Euler characteristic at most one.** If `K` has a presentation with at most as many relators as
generators, every finite free resolution of length two has alternating rank sum at most one. -/
theorem FinRes.le_of_pres {K : Type} [Group K] {c₂ c₁ c₀ : ℕ} (h : FinRes K c₂ c₁ c₀) {α β : Type}
    [Finite α] (j : β ↪ α) (P : Pres K α β) : c₂ + c₀ ≤ c₁ + 1 := by
  have : Finite β := Finite.of_injective j j.injective
  obtain ⟨δ₂, δ₁, δ₀, h1, h2, h3⟩ := P.exact
  have := h.bound δ₂ δ₁ δ₀ h1 h2 h3
  have := Nat.card_le_card_of_injective j j.injective
  omega

end CdTwo
