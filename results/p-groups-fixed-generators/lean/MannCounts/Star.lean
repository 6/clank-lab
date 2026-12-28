import Mathlib

/-! # Commutators with the whole group, the operation `T ↦ T^p[T,F]`, and index bounds -/

namespace Mann

open Subgroup
open scoped commutatorElement

variable {F : Type*} [Group F]

/-- `T^p [T,F]`. -/
def star (p : ℕ) (T : Subgroup F) : Subgroup F :=
  ⁅T, (⊤ : Subgroup F)⁆ ⊔ closure {x | ∃ t ∈ T, t ^ p = x}

theorem comm_le_star (p : ℕ) (T : Subgroup F) : ⁅T, (⊤ : Subgroup F)⁆ ≤ star p T := le_sup_left

theorem pow_mem_star {p : ℕ} {T : Subgroup F} {t : F} (ht : t ∈ T) : t ^ p ∈ star p T :=
  mem_sup_right (subset_closure ⟨t, ht, rfl⟩)

theorem comm_mem {T : Subgroup F} {t : F} (ht : t ∈ T) (x : F) : ⁅t, x⁆ ∈ ⁅T, (⊤ : Subgroup F)⁆ :=
  commutator_mem_commutator ht (mem_top x)

theorem comm_mem_star {p : ℕ} {T : Subgroup F} {t : F} (ht : t ∈ T) (x : F) : ⁅t, x⁆ ∈ star p T :=
  comm_le_star p T (comm_mem ht x)

theorem star_le {p : ℕ} {T M : Subgroup F} (h1 : ⁅T, (⊤ : Subgroup F)⁆ ≤ M)
    (h2 : ∀ t ∈ T, t ^ p ∈ M) : star p T ≤ M :=
  sup_le h1 ((closure_le _).2 (by rintro _ ⟨t, ht, rfl⟩; exact h2 t ht))

theorem star_mono {p : ℕ} {T T' : Subgroup F} (h : T ≤ T') : star p T ≤ star p T' :=
  star_le ((commutator_mono h le_rfl).trans (comm_le_star p T')) fun _ ht => pow_mem_star (h ht)

theorem normal_of_comm_le {T M : Subgroup F} (hM : M ≤ T) (h : ⁅T, (⊤ : Subgroup F)⁆ ≤ M) :
    M.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have h1 : ⁅n, g⁆ ∈ M := h (comm_mem (hM hn) g)
  have h2 : g * n * g⁻¹ = ⁅n, g⁆⁻¹ * n := by simp [commutatorElement_def, mul_assoc]
  rw [h2]
  exact M.mul_mem (M.inv_mem h1) hn

theorem comm_le_self (T : Subgroup F) [T.Normal] : ⁅T, (⊤ : Subgroup F)⁆ ≤ T :=
  commutator_le_left T ⊤

theorem star_le_self (p : ℕ) (T : Subgroup F) [T.Normal] : star p T ≤ T :=
  star_le (comm_le_self T) fun _ ht => T.pow_mem ht p

instance star_normal (p : ℕ) (T : Subgroup F) [T.Normal] : (star p T).Normal :=
  normal_of_comm_le (star_le_self p T) (comm_le_star p T)

/-- Modulo `[T,F]`, the `p`-th power map on `T` is multiplicative. -/
theorem mul_pow_mem {p : ℕ} {T M : Subgroup F} [T.Normal] (hM : ⁅T, (⊤ : Subgroup F)⁆ ≤ M)
    {s t : F} (hs : s ∈ T) (h1 : s ^ p ∈ M) (h2 : t ^ p ∈ M) : (s * t) ^ p ∈ M := by
  let N := ⁅T, (⊤ : Subgroup F)⁆
  have hc : Commute (s : F ⧸ N) (t : F ⧸ N) := by
    rw [← commutatorElement_eq_one_iff_commute]
    exact (QuotientGroup.eq_one_iff _).2 (comm_mem hs t)
  have h3 : ((s ^ p * t ^ p : F) : F ⧸ N) = ((s * t) ^ p : F) := by
    push_cast; exact (hc.mul_pow p).symm
  have h4 := hM (QuotientGroup.eq.1 h3)
  have h5 := M.mul_mem (M.mul_mem h1 h2) h4
  rwa [mul_inv_cancel_left] at h5

/-- The elements of `T` whose `p`-th power lies in `M ≥ [T,F]`. -/
def powInto (p : ℕ) (T M : Subgroup F) [T.Normal] (hM : ⁅T, (⊤ : Subgroup F)⁆ ≤ M) :
    Subgroup F where
  carrier := {t | t ∈ T ∧ t ^ p ∈ M}
  mul_mem' := fun ⟨a, b⟩ ⟨c, e⟩ => ⟨T.mul_mem a c, mul_pow_mem hM a b e⟩
  one_mem' := ⟨T.one_mem, by simp [M.one_mem]⟩
  inv_mem' := fun ⟨a, b⟩ => ⟨T.inv_mem a, by rw [inv_pow]; exact M.inv_mem b⟩

/-! ### The central bilinear map -/

section bilinear
variable (T Z : Subgroup F) [Z.Normal]

theorem comm_central {T Z : Subgroup F} [Z.Normal] (h : ⁅⁅T, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆ ≤ Z)
    {t : F} (ht : t ∈ T) (x : F) : ((⁅t, x⁆ : F) : F ⧸ Z) ∈ center (F ⧸ Z) := by
  rw [mem_center_iff]
  intro g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have : ⁅((⁅t, x⁆ : F) : F ⧸ Z), (g : F ⧸ Z)⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).2 (h (comm_mem (comm_mem ht x) g))
  exact (commutatorElement_eq_one_iff_mul_comm.1 this).symm

/-- `t ↦ [t,x]` modulo `Z`. -/
def comL (h : ⁅⁅T, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆ ≤ Z) (x : F) :
    T →* center (F ⧸ Z) where
  toFun t := ⟨((⁅(t : F), x⁆ : F) : F ⧸ Z), comm_central h t.2 x⟩
  map_one' := by ext; simp
  map_mul' s t := by
    ext
    have hc := mem_center_iff.1 (comm_central h t.2 x) (s : F ⧸ Z)
    have e : ⁅(s : F) * t, x⁆ = s * ⁅(t : F), x⁆ * (s : F)⁻¹ * ⁅(s : F), x⁆ := by
      simp [commutatorElement_def, mul_assoc]
    have hc2 := mem_center_iff.1 (comm_central h t.2 x) ((⁅(s : F), x⁆ : F) : F ⧸ Z)
    simp only [Subgroup.coe_mul, e, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hc,
      mul_inv_cancel_right]
    exact hc2.symm

/-- `x ↦ [t,x]` modulo `Z`. -/
def comR (h : ⁅⁅T, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆ ≤ Z) (t : T) :
    F →* center (F ⧸ Z) where
  toFun x := ⟨((⁅(t : F), x⁆ : F) : F ⧸ Z), comm_central h t.2 x⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    have hc := mem_center_iff.1 (comm_central h t.2 y) (x : F ⧸ Z)
    have e : ⁅(t : F), x * y⁆ = ⁅(t : F), x⁆ * (x * ⁅(t : F), y⁆ * x⁻¹) := by
      simp [commutatorElement_def, mul_assoc]
    simp only [Subgroup.coe_mul, e, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hc,
      mul_inv_cancel_right]

end bilinear

/-- `d` homomorphisms into a commutative group, each killing `U`, have images inside a common
subgroup of order at most `|A : U|^d`. -/
theorem exists_small {A C : Type*} [Group A] [Group C] [IsMulCommutative C] (U : Subgroup A)
    [U.Normal] (hU : U.index ≠ 0) {d : ℕ} (γ : Fin d → A →* C) (hγ : ∀ k, U ≤ (γ k).ker) :
    ∃ R : Subgroup C, Finite R ∧ Nat.card R ≤ U.index ^ d ∧ ∀ k a, γ k a ∈ R := by
  let : CommGroup C := { ‹Group C› with mul_comm := mul_comm' }
  have : Finite (A ⧸ U) := Nat.finite_of_card_ne_zero hU
  let g : Fin d → (A ⧸ U) →* C := fun k => QuotientGroup.lift U (γ k) (hγ k)
  let Ψ : (Fin d → A ⧸ U) →* C :=
    { toFun := fun t => ∏ k, g k (t k)
      map_one' := by simp
      map_mul' := fun s t => by simp [Finset.prod_mul_distrib] }
  refine ⟨Ψ.range, Set.finite_range Ψ, ?_, fun k a => ?_⟩
  · have := Nat.card_le_card_of_surjective _ Ψ.rangeRestrict_surjective
    refine this.trans (le_of_eq ?_)
    rw [Nat.card_fun, Nat.card_fin]; rfl
  · refine ⟨Pi.mulSingle k (a : A ⧸ U), ?_⟩
    change ∏ j, g j ((Pi.mulSingle k (a : A ⧸ U) : Fin d → A ⧸ U) j) = _
    rw [Finset.prod_eq_single k]
    · simp [g]
    · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
    · simp

/-- Bounding a relative index by the image in the quotient. -/
theorem relIndex_le_of_map {Z K : Subgroup F} [Z.Normal] {R : Subgroup (center (F ⧸ Z))}
    [Finite R] (h : ∀ x ∈ K, ∃ r ∈ R, ((r : center (F ⧸ Z)) : F ⧸ Z) = x) :
    Z.relIndex K ≠ 0 ∧ Z.relIndex K ≤ Nat.card R := by
  have e : Z.relIndex K = Nat.card (K.map (QuotientGroup.mk' Z)) := by
    conv_lhs => rw [← QuotientGroup.ker_mk' Z]
    exact relIndex_ker _ _
  have hle : K.map (QuotientGroup.mk' Z) ≤ R.map (center (F ⧸ Z)).subtype := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hx⟩ := h x hx
    exact ⟨r, hr, hx⟩
  have hfin : Finite (R.map (center (F ⧸ Z)).subtype) := by
    have : Set.Finite (R : Set (center (F ⧸ Z))) := Set.toFinite _
    exact this.image _
  have hfin2 : Finite (K.map (QuotientGroup.mk' Z)) := Finite.of_injective _ (inclusion_injective hle)
  rw [e]
  refine ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ (inclusion_injective hle)).trans ?_⟩
  exact (Nat.card_congr (R.equivMapOfInjective _ (subtype_injective _)).toEquiv).symm.le

/-- The elements whose class modulo `Z` comes from `R`. -/
def pull (Z : Subgroup F) [Z.Normal] (R : Subgroup (center (F ⧸ Z))) : Subgroup F :=
  (R.map (center (F ⧸ Z)).subtype).comap (QuotientGroup.mk' Z)

theorem mem_pull {Z : Subgroup F} [Z.Normal] {R : Subgroup (center (F ⧸ Z))} {x : F} :
    x ∈ pull Z R ↔ ∃ r ∈ R, ((r : center (F ⧸ Z)) : F ⧸ Z) = x := by
  simp [pull, Subgroup.mem_map]

theorem le_pull (Z : Subgroup F) [Z.Normal] (R : Subgroup (center (F ⧸ Z))) : Z ≤ pull Z R := by
  intro z hz
  exact mem_pull.2 ⟨1, R.one_mem, ((QuotientGroup.eq_one_iff z).2 hz).symm⟩

/-- If all `[t, x k]` lie in `pull Z R` and the `x k` generate, then `[T,F] ≤ pull Z R`. -/
theorem comm_le_pull {T Z : Subgroup F} [Z.Normal]
    (h : ⁅⁅T, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆ ≤ Z) {R : Subgroup (center (F ⧸ Z))}
    {ι : Type*} {x : ι → F} (hx : closure (Set.range x) = ⊤)
    (hR : ∀ (t : T) k, comL T Z h (x k) t ∈ R) : ⁅T, (⊤ : Subgroup F)⁆ ≤ pull Z R := by
  rw [commutator_le]
  intro t ht y _
  have : (⊤ : Subgroup F) ≤ R.comap (comR T Z h ⟨t, ht⟩) := by
    rw [← hx, closure_le]
    rintro _ ⟨k, rfl⟩
    exact hR ⟨t, ht⟩ k
  exact mem_pull.2 ⟨_, this (mem_top y), rfl⟩

/-- **The commutator count.** `|[T,F]Z : Z| ≤ |T:U|^d` when `[T,F] ≤ U` and `[U,F] ≤ Z`. -/
theorem comm_count {d : ℕ} {x : Fin d → F} (hx : closure (Set.range x) = ⊤)
    {T U Z : Subgroup F} [U.Normal] [Z.Normal] (hTU : ⁅T, (⊤ : Subgroup F)⁆ ≤ U)
    (hUZ : ⁅U, (⊤ : Subgroup F)⁆ ≤ Z) (hfin : U.relIndex T ≠ 0) :
    Z.relIndex (⁅T, (⊤ : Subgroup F)⁆ ⊔ Z) ≠ 0 ∧
      Z.relIndex (⁅T, (⊤ : Subgroup F)⁆ ⊔ Z) ≤ U.relIndex T ^ d := by
  have h : ⁅⁅T, (⊤ : Subgroup F)⁆, (⊤ : Subgroup F)⁆ ≤ Z := (commutator_mono hTU le_rfl).trans hUZ
  obtain ⟨R, hRf, hRc, hR⟩ := exists_small (C := center (F ⧸ Z)) (U.subgroupOf T) hfin (fun k => comL T Z h (x k)) (by
    intro k u hu
    rw [MonoidHom.mem_ker]
    ext
    exact (QuotientGroup.eq_one_iff _).2 (hUZ (comm_mem (T := U) (t := (u : F)) hu (x k))))
  have := relIndex_le_of_map (Z := Z) (K := ⁅T, (⊤ : Subgroup F)⁆ ⊔ Z) (R := R)
    (fun y hy => mem_pull.1 (sup_le (comm_le_pull h hx fun t k => hR k t) (le_pull Z R) hy))
  exact ⟨this.1, this.2.trans hRc⟩

end Mann
