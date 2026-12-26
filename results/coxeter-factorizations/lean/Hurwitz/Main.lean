import Hurwitz.Gen
import Hurwitz.Orbit

/-! The main theorem from the two classical inputs. -/

open MvPolynomial Complex

namespace CaseFree

variable {n : ℕ}

/-- An invariant inner product, as a linear isomorphism to an inner product space. -/
lemma exists_unitary (W : Subgroup (GLn n)) [Finite W] :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (T : (Fin n → ℂ) ≃ₗ[ℂ] V), ∀ w ∈ W, ∀ x, ‖T (w x)‖ = ‖T x‖ := by
  classical
  have := Fintype.ofFinite W
  let L : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (W × Fin n) :=
    { toFun := fun x => WithLp.toLp 2 fun p => (p.1 : GLn n) x p.2
      map_add' := fun x y => by ext p; simp
      map_smul' := fun r x => by ext p; simp }
  have hL : Function.Injective L := fun x y h => by
    funext i
    have := congrArg (fun z : EuclideanSpace ℂ (W × Fin n) => z (1, i)) h
    simpa [L] using this
  refine ⟨LinearMap.range L, inferInstance, inferInstance, LinearEquiv.ofInjective L hL, ?_⟩
  intro w hw x
  change ‖L (w x)‖ = ‖L x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Fintype.sum_equiv ((Equiv.mulRight (⟨w, hw⟩ : W)).prodCongr (Equiv.refl _)) _ _ fun p => ?_
  rfl

section Transfer

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (T : (Fin n → ℂ) ≃ₗ[ℂ] V) {W : Subgroup (GLn n)}
  (hT : ∀ w ∈ W, ∀ x, ‖T (w x)‖ = ‖T x‖)

/-- The group acting by isometries. -/
noncomputable def toIso : W →* (V ≃ₗᵢ[ℂ] V) where
  toFun w := ⟨(T.symm.trans (w : GLn n)).trans T, fun x => by
    have := hT w w.2 (T.symm x)
    rwa [T.apply_symm_apply] at this⟩
  map_one' := by ext x; exact T.apply_symm_apply x
  map_mul' a b := by
    ext x
    change T ((a : GLn n) ((b : GLn n) (T.symm x))) =
      T ((a : GLn n) (T.symm (T ((b : GLn n) (T.symm x)))))
    rw [T.symm_apply_apply]

lemma toIso_apply (w : W) (x : V) : toIso T hT w x = T ((w : GLn n) (T.symm x)) := rfl

lemma toIso_injective : Function.Injective (toIso T hT) := fun a b h => by
  refine Subtype.ext (LinearEquiv.ext fun x => T.injective ?_)
  have := congrArg (fun g : V ≃ₗᵢ[ℂ] V => g (T x)) h
  simpa [toIso_apply] using this

end Transfer

/-- Hurwitz equivalence pushes forward. -/
lemma HurwitzEquiv.map {G H : Type*} [Group G] [Group H] (φ : G →* H) {t t' : List G}
    (h : HurwitzEquiv t t') : HurwitzEquiv (t.map φ) (t'.map φ) := by
  induction h with
  | rel x y h =>
    obtain ⟨l₁, l₂, a, b⟩ := h
    refine .rel _ _ ?_
    have := HurwitzMove.swap (l₁.map φ) (l₂.map φ) (φ a) (φ b)
    simpa using this
  | refl x => exact .refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ h1 h2 => exact Relation.EqvGen.trans _ _ _ h1 h2

/-- Hurwitz equivalence pulls back along an injective homomorphism. -/
lemma HurwitzEquiv.of_map {G H : Type*} [Group G] [Group H] {φ : G →* H}
    (hφ : Function.Injective φ) {t t' : List G}
    (h : HurwitzEquiv (t.map φ) (t'.map φ)) : HurwitzEquiv t t' := by
  have key : ∀ s s' : List H, HurwitzEquiv s s' →
      (∀ t, s = t.map φ → ∃ t', s' = t'.map φ ∧ HurwitzEquiv t t') ∧
      (∀ t', s' = t'.map φ → ∃ t, s = t.map φ ∧ HurwitzEquiv t t') := by
    intro s s' h
    induction h with
    | rel x y h =>
      obtain ⟨l₁, l₂, a, b⟩ := h
      constructor
      · intro t ht
        obtain ⟨m₁, m, rfl, rfl, h1⟩ := List.map_eq_append_iff.1 ht.symm
        obtain ⟨a', m', rfl, rfl, h2⟩ := List.map_eq_cons_iff.1 h1
        obtain ⟨b', m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h2
        exact ⟨m₁ ++ b' :: (b'⁻¹ * a' * b') :: m₂, by simp, .rel _ _ (.swap _ _ _ _)⟩
      · intro t ht
        obtain ⟨m₁, m, rfl, rfl, h1⟩ := List.map_eq_append_iff.1 ht.symm
        obtain ⟨b', m', rfl, rfl, h2⟩ := List.map_eq_cons_iff.1 h1
        obtain ⟨a', m₂, rfl, ha, rfl⟩ := List.map_eq_cons_iff.1 h2
        refine ⟨m₁ ++ (b' * a' * b'⁻¹) :: b' :: m₂, by simp [ha, mul_assoc], ?_⟩
        have := HurwitzMove.swap m₁ m₂ (b' * a' * b'⁻¹) b'
        rw [show b'⁻¹ * (b' * a' * b'⁻¹) * b' = a' by group] at this
        exact .rel _ _ this
    | refl x => exact ⟨fun t h => ⟨t, h, .refl _⟩, fun t h => ⟨t, h, .refl _⟩⟩
    | symm x y _ ih =>
      exact ⟨fun t h => let ⟨t', h1, h2⟩ := ih.2 t h; ⟨t', h1, Relation.EqvGen.symm _ _ h2⟩,
        fun t h => let ⟨t', h1, h2⟩ := ih.1 t h; ⟨t', h1, Relation.EqvGen.symm _ _ h2⟩⟩
    | trans x y z _ _ h1 h2 =>
      constructor
      · intro t h
        obtain ⟨t', a, b⟩ := h1.1 t h
        obtain ⟨t'', a', b'⟩ := h2.1 t' a
        exact ⟨t'', a', Relation.EqvGen.trans _ _ _ b b'⟩
      · intro t h
        obtain ⟨t', a, b⟩ := h2.2 t h
        obtain ⟨t'', a', b'⟩ := h1.2 t' a
        exact ⟨t'', a', Relation.EqvGen.trans _ _ _ b' b⟩
  obtain ⟨u, hu, h1⟩ := (key _ _ h).1 t rfl
  rwa [(List.map_injective_iff.2 hφ) hu]

/-- A reflection moves vectors along a line. -/
lemma IsReflection.line {s : GLn n} (hs : IsReflection s) :
    ∃ e : Fin n → ℂ, ∀ x, s x - x ∈ Submodule.span ℂ {e} := by
  let D : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := s.toLinearMap - LinearMap.id
  have h1 := D.finrank_range_add_finrank_ker
  have h2 : Module.finrank ℂ (LinearMap.ker D) + 1 = n := hs
  rw [Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℂ (LinearMap.range D) = 1 := by omega
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.1 h3
  refine ⟨e, fun x => ?_⟩
  obtain ⟨r, hr⟩ := he ⟨D x, LinearMap.mem_range_self D x⟩
  exact Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩

lemma IsReflection.ne_one {s : GLn n} (hs : IsReflection s) : s ≠ 1 := by
  rintro rfl
  have h1 : fixedSpace (1 : GLn n) = ⊤ := by
    rw [eq_top_iff]; intro x _
    change ((1 : GLn n) x) - x = 0
    simp
  have h2 : Module.finrank ℂ (fixedSpace (1 : GLn n)) + 1 = n := hs
  rw [h1, finrank_top, Module.finrank_fin_fun] at h2
  omega

namespace Dat

variable (S : Dat n)

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (T : (Fin n → ℂ) ≃ₗ[ℂ] V)

/-- The invariants on `V`. -/
noncomputable def F (y : V) (i : Fin n) : ℂ := eval (T.symm y) (S.f i)

variable [FiniteDimensional ℂ V]

lemma F_smooth : ContDiff ℂ 1 (S.F T) := by
  rw [contDiff_pi]
  intro i
  have h1 : ContDiff ℂ 1 fun x => eval x (S.f i) :=
    (AnalyticOnNhd.eval_mvPolynomial (S.f i)).contDiff
  exact h1.comp T.symm.toContinuousLinearEquiv.contDiff

lemma F_fderiv (y z : V) (i : Fin n) :
    fderiv ℂ (S.F T) y z i = dv (S.f i) (T.symm y) (T.symm z) := by
  have h1 : HasFDerivAt (S.F T) (fderiv ℂ (S.F T) y) y :=
    ((S.F_smooth T).differentiable (by simp) y).hasFDerivAt
  have h2 := hasFDerivAt_pi'.1 h1 i
  have h3 : HasFDerivAt (fun y => S.F T y i)
      ((fderiv ℂ (fun x => eval x (S.f i)) (T.symm y)).comp
        T.symm.toContinuousLinearEquiv.toContinuousLinearMap) y :=
    HasFDerivAt.comp y (hasFDerivAt_eval (S.f i) (T.symm y)).differentiableAt.hasFDerivAt
      T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have h4 := congrArg (fun L : V →L[ℂ] ℂ => L z) (h2.unique h3)
  rw [← dv_eq]
  exact h4

lemma F_bij (y : V) (h : eval (T.symm y) S.P ≠ 0) :
    Function.Bijective (fderiv ℂ (S.F T) y) := by
  have hJ := (S.jac (T.symm y)).2 ((S.P_ne _).1 h)
  have hinj : Function.Injective (fderiv ℂ (S.F T) y).toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have h1 : (Matrix.of fun i j => eval (T.symm y) (pderiv j (S.f i))).mulVec (T.symm z) = 0 := by
      funext i
      have := congrFun hz i
      change fderiv ℂ (S.F T) y z i = 0 at this
      rw [F_fderiv] at this
      exact this
    exact T.symm.map_eq_zero_iff.1 (Matrix.eq_zero_of_mulVec_eq_zero hJ h1)
  have hrank : Module.finrank ℂ V = Module.finrank ℂ (Fin n → ℂ) := T.finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

end

/-- The analytic structure attached to the group, with an invariant inner product. -/
noncomputable def mkInv {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : (Fin n → ℂ) ≃ₗ[ℂ] V) (hT : ∀ w ∈ S.W, ∀ x, ‖T (w x)‖ = ‖T x‖)
    {h : ℕ} (hh : coxeterNumber S.W = h) (hdh : ∀ i, S.d i ≤ h)
    (hsum : ∑ i, (S.d i - 1) + ∑ j, S.m j = n * h) {D : MvPolynomial (Fin n) ℂ}
    (hD : ∀ x, eval (fun i => eval x (S.f i)) D = eval x S.P)
    (hwt : ∀ (t : ℂ) a, eval (fun i => t ^ S.d i * a i) D =
      t ^ (∑ i, (S.d i - 1) + ∑ j, S.m j) * eval a D) : Inv V where
  n := n
  h := h
  W := (toIso T hT).range
  fin := by
    have := S.refl.finite
    exact Finite.of_surjective _ (toIso T hT).rangeRestrict_surjective
  f := S.F T
  d := S.d
  Δ := D
  npos := S.npos
  rank := by rw [← T.finrank_eq, Module.finrank_fin_fun]
  smooth := S.F_smooth T
  hom := fun t x i => by rw [F, map_smul]; exact eval_smul_of_hom (S.hom i) t _
  two_le := S.two_le
  d_le := hdh
  inv := by
    rintro g ⟨w, rfl⟩ x
    funext i
    rw [F, toIso_apply, T.symm_apply_apply]
    exact S.f_inv i w w.2 _
  orb := by
    intro x y hxy
    obtain ⟨w, hw, h1⟩ := S.orb fun i => congrFun hxy i
    refine ⟨_, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
    rw [toIso_apply]
    change T (w (T.symm x)) = y
    rw [h1, T.apply_symm_apply]
  bij := fun x hx => S.F_bij T x (by rwa [← hD])
  wt := fun t a => by rw [hwt, hsum]
  v := T S.v
  c := toIso T hT ⟨S.c, S.hc⟩
  hc := ⟨_, rfl⟩
  hcv := by
    rw [toIso_apply, T.symm_apply_apply]
    change T (S.c S.v) = _
    rw [S.hcv, map_smul, hh]
    norm_num
  reg := by
    have := (S.P_ne S.v).2 S.reg
    rw [← hD] at this
    have e : S.F T (T S.v) = fun i => eval S.v (S.f i) := by
      funext i; rw [F, T.symm_apply_apply]
    rw [e]; exact this

/-- The structure used for the transitivity proof. -/
lemma exists_inv : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (T : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (hT : ∀ w ∈ S.W, ∀ x, ‖T (w x)‖ = ‖T x‖) (I : Inv V),
    I.n = n ∧ I.W = (toIso T hT).range ∧ I.c = toIso T hT ⟨S.c, S.hc⟩ := by
  have := S.refl.finite
  obtain ⟨V, i1, i2, T, hT⟩ := exists_unitary S.W
  have i3 : FiniteDimensional ℂ V := T.finiteDimensional
  obtain ⟨h, hh, hdh, hsum⟩ := S.exists_h
  obtain ⟨D, hD, hwt⟩ := S.exists_disc
  exact ⟨V, i1, i2, i3, T, hT, S.mkInv T hT hh hdh hsum hD hwt, rfl, rfl, rfl⟩

/-- What transitivity uses about a reflection. -/
lemma refl_iso {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : (Fin n → ℂ) ≃ₗ[ℂ] V) (hT : ∀ w ∈ S.W, ∀ x, ‖T (w x)‖ = ‖T x‖) {w : S.W}
    (hr : IsReflection (w : GLn n)) : toIso T hT w ≠ 1 ∧
      ∃ e : V, ∀ x, toIso T hT w x - x ∈ Submodule.span ℂ {e} := by
  refine ⟨fun h1 => ?_, ?_⟩
  · have h2 : w = 1 := toIso_injective T hT (by rw [h1, map_one])
    exact hr.ne_one (by rw [h2]; rfl)
  · obtain ⟨e, he⟩ := hr.line
    refine ⟨T e, fun x => ?_⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (he (T.symm x))
    refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
    rw [← map_smul, hr, map_sub, T.apply_symm_apply]; rfl

/-- Any two factorizations are Hurwitz equivalent. -/
theorem transitive {t t' : List (GLn n)} (ht : IsFactorization S.W S.c t)
    (ht' : IsFactorization S.W S.c t') : HurwitzEquiv t t' := by
  obtain ⟨V, _, _, _, T, hT, I, hn, hW, hc⟩ := S.exists_inv
  -- lift to lists in the group
  have lift : ∀ t : List (GLn n), IsFactorization S.W S.c t →
      ∃ τ : List S.W, τ.map S.W.subtype = t := fun t ht =>
    ⟨t.attachWith _ fun s hs => (ht.refl s hs).1, by simp⟩
  obtain ⟨τ, rfl⟩ := lift t ht
  obtain ⟨τ', rfl⟩ := lift t' ht'
  refine HurwitzEquiv.map _ (HurwitzEquiv.of_map (toIso_injective T hT) ?_)
  refine I.transitive fun u hu => ?_
  have main : ∀ τ : List S.W, IsFactorization S.W S.c (τ.map S.W.subtype) →
      (τ.map (toIso T hT)).length = I.n ∧ (∀ g ∈ τ.map (toIso T hT), g ∈ I.W ∧ g ≠ 1 ∧
        ∃ e : V, ∀ x, g x - x ∈ Submodule.span ℂ {e}) ∧ (τ.map (toIso T hT)).prod = I.c := by
    intro τ h
    refine ⟨?_, ?_, ?_⟩
    · have := h.length; rw [List.length_map] at this ⊢; rw [hn, this]
    · intro g hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hg
      have hr := h.refl _ (List.mem_map.2 ⟨w, hw, rfl⟩)
      exact ⟨hW ▸ ⟨w, rfl⟩, S.refl_iso T hT hr.2⟩
    · rw [← map_list_prod, hc]
      congr 1
      refine Subtype.ext ?_
      have := h.prod
      rwa [← map_list_prod] at this
  rcases hu with rfl | rfl
  · exact main τ ht
  · exact main τ' ht'

/-- `c` has no nonzero fixed vector. -/
lemma c_fixed {x : Fin n → ℂ} (hx : S.c x = x) : x = 0 := by
  obtain ⟨V, _, _, _, T, hT, I, hn, hW, hc⟩ := S.exists_inv
  have : I.c (T x) = T x := by
    rw [hc, toIso_apply, T.symm_apply_apply]; exact congrArg T hx
  exact T.map_eq_zero_iff.1 (I.c_fixed this)

/-- A product of `k` reflections fixes a space of dimension at least `n - k`. -/
lemma length_ge {t : List (GLn n)} (ht : ∀ s ∈ t, IsReflection s) (hp : t.prod = S.c) :
    n ≤ t.length := by
  have key : ∀ t : List (GLn n), (∀ s ∈ t, IsReflection s) →
      ∃ U : Submodule ℂ (Fin n → ℂ), n ≤ Module.finrank ℂ U + t.length ∧
        ∀ x ∈ U, t.prod x = x := by
    intro t
    induction t with
    | nil => exact fun _ => ⟨⊤, by simp, fun x _ => rfl⟩
    | cons s t ih =>
      intro h
      obtain ⟨U, h1, h2⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      refine ⟨fixedSpace s ⊓ U, ?_, fun x hx => ?_⟩
      · have h3 := Submodule.finrank_sup_add_finrank_inf_eq (fixedSpace s) U
        have h4 : Module.finrank ℂ (fixedSpace s) + 1 = n := h s (by simp)
        have h5 := Submodule.finrank_le (fixedSpace s ⊔ U)
        rw [Module.finrank_fin_fun] at h5
        rw [List.length_cons]; omega
      · rw [List.prod_cons]
        change s (t.prod x) = x
        rw [h2 x hx.2]
        exact sub_eq_zero.1 hx.1
  obtain ⟨U, h1, h2⟩ := key t ht
  have h3 : U = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => S.c_fixed (by rw [← hp]; exact h2 x hx)
  rw [h3, finrank_bot] at h1
  omega

end Dat

/-- **Main theorem.** Given the two classical theorems, the factorizations of a Coxeter element
of an irreducible finite reflection group into `n` reflections form one Hurwitz orbit, their
entries generate the group, and no shorter factorization into reflections exists. -/
theorem main (h₁ : BasicInvariants) (h₂ : BasicFields) : MainStatement := by
  intro n W c hn hW hirr hne hc
  obtain ⟨f, d, hom, dpos, ai, gen, prodd, sumd, jac⟩ := h₁ n W hW
  obtain ⟨X, m, Xhom, Xeq, summ, detX⟩ := h₂ n W hW
  obtain ⟨hcW, v, reg, hcv⟩ := hc
  let S : Dat n :=
    { W := W, npos := hn, refl := hW, irr := hirr, ne := hne, f := f, d := d, hom := hom,
      dpos := dpos, ai := ai, gen := gen, prodd := prodd, sumd := sumd, jac := jac, X := X,
      m := m, Xhom := Xhom, Xeq := Xeq, summ := summ, detX := detX, c := c, hc := hcW, v := v,
      reg := reg, hcv := hcv }
  refine ⟨fun t t' ht ht' => S.transitive ht ht', fun t ht => ?_, fun t ht hp =>
    S.length_ge (fun s hs => (ht s hs).2) hp⟩
  have hle : Subgroup.closure {s | s ∈ t} ≤ W :=
    (Subgroup.closure_le _).2 fun s hs => (ht.refl s hs).1
  refine S.subgroup_eq h₁ hle ⟨?_, ?_⟩ ?_
  · have := hW.finite
    exact Finite.of_injective _ (Subgroup.inclusion_injective hle)
  · refine le_antisymm ((Subgroup.closure_le _).2 fun s hs => hs.1) ?_
    exact (Subgroup.closure_le _).2 fun s hs =>
      Subgroup.subset_closure ⟨Subgroup.subset_closure hs, (ht.refl s hs).2⟩
  · change c ∈ _
    rw [← ht.prod]
    exact Subgroup.list_prod_mem _ fun s hs => Subgroup.subset_closure hs

end CaseFree
