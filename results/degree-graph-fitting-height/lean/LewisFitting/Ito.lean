import LewisFitting.Constituent

/- Itô divisibility via integral traces of
weight projections times group elements. -/
namespace Lewis.Ito
open Module Representation
noncomputable section
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ X V) {P : Subgroup X} [Fintype P] (χ : P →* ℂ)

def E : End ℂ V := (Nat.card P : ℂ)⁻¹ • ∑ x : P, χ x • ρ x.val⁻¹

theorem left (x : P) (v : V) : ρ x.val (E ρ χ v) = χ x • E ρ χ v := by
  simp only [E,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  rw [smul_comm (χ x)]
  apply congrArg ((Nat.card P : ℂ)⁻¹ • · : V → V)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight x).symm _ _ ?_
  intro y
  change χ y • (ρ x.val * ρ y.val⁻¹) v =
    χ x • χ (y*x⁻¹) • ρ (y*x⁻¹).val⁻¹ v
  rw [← map_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,smul_smul,← map_mul]
  rw [map_mul χ,mul_comm (χ x),← map_mul,inv_mul_cancel_right]

theorem proj {v : V} (h : ∀ x : P, ρ x.val v = χ x • v) : E ρ χ v = v := by
  simp only [E,LinearMap.smul_apply,LinearMap.sum_apply]
  have eq (x : P) : χ x • ρ x.val⁻¹ v = v := by
    rw [← Subgroup.coe_inv,h,smul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_eq_nat_card,
    ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') _

theorem projOr {v : V} (h : ∀ x : P, ∃ c : ℂ, ρ x.val v = c • v) :
    E ρ χ v = 0 ∨ E ρ χ v = v := by
  choose c hc using h
  let z := (Nat.card P : ℂ)⁻¹ * ∑ x : P, χ x * c x⁻¹
  have eq : E ρ χ v = z • v := by
    simp only [E,z,LinearMap.smul_apply,LinearMap.sum_apply,mul_smul,Finset.sum_smul,
      ← Subgroup.coe_inv,hc]
  by_cases n : z = 0
  · left; rw [eq,n,zero_smul]
  right
  apply proj
  intro x
  have e := left ρ χ x v
  rw [eq,map_smul,smul_comm (χ x)] at e
  simpa [inv_smul_smul₀ n] using congrArg (z⁻¹ • ·) e

variable [P.Normal] [Finite X] [FiniteDimensional ℂ V]
theorem coeff (g : X) :
    IsIntegral ℤ (LinearMap.trace ℂ V (E ρ χ * ρ g)) := by
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_sum fun z hz => ?_
  obtain ⟨v,hv⟩ := (End.hasEigenvalue_iff_isRoot_charpoly ..).2
    (Polynomial.isRoot_of_mem_roots hz) |>.exists_hasEigenvector
  by_cases nz : z = 0
  · rw [nz]; exact isIntegral_zero
  have ev : E ρ χ (ρ g v) = z • v := hv.apply_eq_smul
  have ha (x : P) : ρ x.val v = χ x • v := by
    have e := left ρ χ x (ρ g v)
    rw [ev,map_smul,smul_comm (χ x)] at e
    simpa [inv_smul_smul₀ nz] using congrArg (z⁻¹ • ·) e
  have hb (x : P) : ∃ c : ℂ, ρ x.val (ρ g v) = c • ρ g v := by
    let y := MulAut.conjNormal g⁻¹ x
    refine ⟨χ y,?_⟩
    rw [← map_smul,← ha,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul]
    simp [y,mul_assoc]
  have he := (projOr ρ χ hb).resolve_left (by rw [ev]; exact smul_ne_zero nz hv.2)
  have h : End.HasEigenvector (ρ g) z v := ⟨End.mem_eigenspace_iff.mpr (he.symm.trans ev),hv.2⟩
  have z1 : z ^ orderOf g = 1 := smul_left_injective ℂ hv.2 (by
    change z ^ orderOf g • v = (1 : ℂ) • v
    rw [← h.pow_apply,← map_pow,pow_orderOf_eq_one,map_one,one_smul]; rfl)
  exact IsIntegral.of_pow (orderOf_pos g) (z1 ▸ isIntegral_one)

variable [Fintype X] [ρ.IsIrreducible]
omit [Finite X] in
theorem central :
    (∑ g : X, ρ.character g⁻¹ • ρ g) =
      ((Nat.card X : ℂ) / finrank ℂ V) • (1 : End ℂ V) := by
  obtain ⟨c,e⟩ := schurScalar ρ (∑ g, ρ.character g⁻¹ • ρ g) (by
    intro h
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ ?_
    intro x
    change _ = ρ h * (ρ.character (h⁻¹ * x * (h⁻¹)⁻¹)⁻¹ • ρ (h⁻¹ * x * (h⁻¹)⁻¹))
    rw [show (h⁻¹ * x * (h⁻¹)⁻¹)⁻¹ = h⁻¹ * x⁻¹ * (h⁻¹)⁻¹ by simp [mul_assoc],
      char_conj,smul_mul_assoc,mul_smul_comm,← map_mul,← map_mul]
    simp [mul_assoc])
  have h := congrArg (LinearMap.trace ℂ V) e
  simp only [map_sum,map_smul,smul_eq_mul,LinearMap.trace_one] at h
  change ∑ g, ρ.character g⁻¹ * ρ.character g = _ at h
  rw [show (∑ g, ρ.character g⁻¹ * ρ.character g) =
      ∑ g, ρ.character g * ρ.character g⁻¹ from Finset.sum_congr rfl (fun _ _ => mul_comm _ _),
    selfSum] at h
  have : Nontrivial V := nonzeroRep (σ := ρ) inferInstance
  rw [e,(eq_div_iff (Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne')).mpr h.symm]

omit [Finite X] [P.Normal] in
theorem orbitSum [Fintype (X ⧸ P)] {v : V} (h : ∀ x : P, ρ x.val v = χ x • v) :
    ((P.index : ℂ) / finrank ℂ V) • v =
      ∑ i : X ⧸ P, LinearMap.trace ℂ V (E ρ χ * ρ i.out⁻¹) • ρ i.out v := by
  have d := congrArg (fun f : End ℂ V => f v) (central ρ)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,End.one_apply] at d
  have eq : (P.index : ℂ) / finrank ℂ V =
      (Nat.card P : ℂ)⁻¹ * ((Nat.card X : ℂ) / finrank ℂ V) := by
    rw [← P.index_mul_card,Nat.cast_mul,mul_comm (P.index : ℂ),← mul_div_assoc,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  let e : (X ⧸ P) × P ≃ X := Equiv.ofBijective (fun a => a.1.out * a.2.val) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      change i.out * x.val = j.out * y.val at h
      have u := congrArg (fun g : X => (↑g : X ⧸ P)) h
      change (↑(i.out*x.val) : X ⧸ P) = ↑(j.out*y.val) at u
      rw [QuotientGroup.mk_mul_of_mem _ x.property,QuotientGroup.mk_mul_of_mem _ y.property,
        show (↑i.out : X ⧸ P) = i from i.out_eq,show (↑j.out : X ⧸ P) = j from j.out_eq] at u
      subst j
      rw [Subtype.ext (mul_left_cancel h)]
    intro g
    let i := (↑g : X ⧸ P)
    exact ⟨(i,⟨i.out⁻¹*g,QuotientGroup.eq.mp i.out_eq⟩),mul_inv_cancel_left _ _⟩)
  rw [eq,mul_smul,← d,← Equiv.sum_comp e (fun g => ρ.character g⁻¹ • ρ g v),
    Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [E,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,smul_eq_mul,mul_smul,
    Finset.sum_smul]
  apply congrArg ((Nat.card P : ℂ)⁻¹ • · : V → V)
  refine Finset.sum_congr rfl ?_
  intro x _
  change ρ.character (i.out * x.val)⁻¹ • ρ (i.out * x.val) v = _
  rw [mul_inv_rev,map_mul ρ,End.mul_apply,h,map_smul,smul_comm,smul_smul,
    ← map_mul ρ, mul_smul]
  rfl

theorem natural {d n : ℕ} (hd : d ≠ 0) (h : IsIntegral ℤ ((n : ℂ) / d)) : d ∣ n := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hq : IsIntegral ℤ ((n : ℚ) / d) := (isIntegral_algebraMap_iff (B := ℂ)).mp
    (by simpa using h)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hd),mul_comm] at ha
  apply Int.natCast_dvd_natCast.mp
  refine ⟨a,?_⟩
  change (d : ℚ) * (a : ℚ) = n at ha
  apply Int.cast_injective (α := ℚ)
  simpa using ha.symm

include ρ in
omit [Finite X] [Fintype P] in
theorem dvd (ab : abel P) : finrank ℂ V ∣ P.index := by
  classical
  let := Fintype.ofFinite P
  let := Fintype.ofFinite (X ⧸ P)
  have : Nontrivial V := nonzeroRep (σ := ρ) inferInstance
  obtain ⟨χ,v,hv,h⟩ := eigenvector (ρ.comp P.subtype)
    (fun x y => Subtype.ext (ab _ x.property _ y.property))
  let R := integralClosure ℤ ℂ
  let L := Submodule.span R (Set.range fun g => ρ g v)
  have mem (g) : ρ g v ∈ L := Submodule.subset_span ⟨g,rfl⟩
  have ne : L ≠ ⊥ := by
    intro eq
    have h1 := mem 1
    rw [eq,map_one] at h1
    exact hv h1
  apply natural finrank_pos.ne'
  apply isIntegral_trans (A := R)
  apply isIntegral_of_smul_mem_submodule L ne (Submodule.fg_span (Set.finite_range _))
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g,rfl⟩ := hw
    rw [← map_smul,orbitSum ρ χ h,map_sum]
    apply L.sum_mem
    intro i _
    rw [map_smul,← End.mul_apply,← map_mul]
    exact L.smul_mem (⟨_,coeff ρ χ _⟩ : R) (mem _)
  | zero => rw [smul_zero]; exact L.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact L.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact L.smul_mem a hx

end
end Lewis.Ito
