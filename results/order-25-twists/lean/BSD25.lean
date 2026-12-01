import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup

open scoped BigOperators

namespace BSD25

/-- The exact cardinal formula for an additive homomorphism on a finite group. -/
theorem card_eq_card_range_mul_card_ker
    {G T : Type*} [AddGroup G] [AddGroup T] [Finite G] (f : G →+ T) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

/-- A cardinal comparison from the actual restriction map and its zero kernel. -/
theorem card_le_card_mul_of_zero_kernel
    {H T : Type*} [AddGroup H] [AddGroup T] [Finite T]
    (A B : AddSubgroup H) [Finite A] [Finite B] (f : A →+ T)
    (zeroKernel : ∀ x : A, f x = 0 → (x : H) ∈ B) :
    Nat.card A ≤ Nat.card B * Nat.card T := by
  let toB : f.ker → B := fun x => ⟨(x.1 : H), zeroKernel x.1 x.2⟩
  have kernelBound : Nat.card f.ker ≤ Nat.card B :=
    Nat.card_le_card_of_injective toB (by
      intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : H)) h)))
  have rangeBound : Nat.card f.range ≤ Nat.card T :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [card_eq_card_range_mul_card_ker f, Nat.mul_comm (Nat.card B) (Nat.card T)]
  exact Nat.mul_le_mul rangeBound kernelBound

section Local

variable {Place H : Type*} {L : Place → Type*}
  [AddGroup H] [∀ v, AddGroup (L v)]

/-- Global classes satisfying all the given local conditions on a common ambient group. -/
def selmer (res : ∀ v, H →+ L v) (condition : ∀ v, AddSubgroup (L v)) :
    AddSubgroup H where
  carrier := {x | ∀ v, res v x ∈ condition v}
  zero_mem' v := by rw [map_zero]; exact (condition v).zero_mem
  add_mem' hx hy v := by rw [map_add]; exact (condition v).add_mem (hx v) (hy v)
  neg_mem' hx v := by rw [map_neg]; exact (condition v).neg_mem (hx v)

@[simp] theorem mem_selmer
    (res : ∀ v, H →+ L v) (condition : ∀ v, AddSubgroup (L v)) (x : H) :
    x ∈ selmer res condition ↔ ∀ v, res v x ∈ condition v :=
  Iff.rfl

/-- The simultaneous restriction at the places in the finite set S. -/
def restrictAt (res : ∀ v, H →+ L v) (S : Finset Place) (A : AddSubgroup H) :
    A →+ (∀ v : ↥S, L v.1) where
  toFun x v := res v.1 x.1
  map_zero' := funext fun v => map_zero (res v.1)
  map_add' x y := funext fun v => map_add (res v.1) x.1 y.1

theorem restrictAt_eq_zero_iff (res : ∀ v, H →+ L v) (S : Finset Place)
    (A : AddSubgroup H) (x : A) :
    restrictAt res S A x = 0 ↔ ∀ v ∈ S, res v (x : H) = 0 := by
  constructor
  · intro h v hv
    exact congrFun h ⟨v, hv⟩
  · intro h
    exact funext fun v => h v.1 v.2

/-- With agreement away from S, only the conditions at S remain to be checked. -/
theorem mem_other_selmer_iff (res : ∀ v, H →+ L v) (S : Finset Place)
    (conditionA conditionB : ∀ v, AddSubgroup (L v))
    (agreeOutside : ∀ v, v ∉ S → conditionA v = conditionB v)
    (x : selmer res conditionA) :
    (x : H) ∈ selmer res conditionB ↔ ∀ v ∈ S, res v (x : H) ∈ conditionB v := by
  classical
  constructor
  · intro hx v _
    exact (mem_selmer res conditionB _).mp hx v
  · intro hx
    apply (mem_selmer res conditionB _).mpr
    intro v
    by_cases hv : v ∈ S
    · exact hx v hv
    · rw [← agreeOutside v hv]
      exact (mem_selmer res conditionA _).mp x.2 v

theorem zero_kernel_mem_other_selmer (res : ∀ v, H →+ L v) (S : Finset Place)
    (conditionA conditionB : ∀ v, AddSubgroup (L v))
    (agreeOutside : ∀ v, v ∉ S → conditionA v = conditionB v)
    (x : selmer res conditionA) (hx : restrictAt res S (selmer res conditionA) x = 0) :
    (x : H) ∈ selmer res conditionB := by
  apply (mem_other_selmer_iff res S conditionA conditionB agreeOutside x).mpr
  intro v hv
  rw [(restrictAt_eq_zero_iff res S _ x).mp hx v hv]
  exact (conditionB v).zero_mem

/-- The factors are the full local group orders at S. Only these local groups
    and the two Selmer groups are assumed finite. -/
theorem selmer_card_le_card_mul_local (res : ∀ v, H →+ L v) (S : Finset Place)
    (conditionA conditionB : ∀ v, AddSubgroup (L v))
    [Finite (selmer res conditionA)] [Finite (selmer res conditionB)]
    [∀ v : ↥S, Finite (L v.1)]
    (agreeOutside : ∀ v, v ∉ S → conditionA v = conditionB v) :
    Nat.card (selmer res conditionA) ≤
      Nat.card (selmer res conditionB) * ∏ v : ↥S, Nat.card (L v.1) := by
  rw [← Nat.card_pi]
  exact card_le_card_mul_of_zero_kernel _ _ (restrictAt res S _)
    (zero_kernel_mem_other_selmer res S conditionA conditionB agreeOutside)

end Local

namespace LocalExample

def res (v : Bool) : ZMod 5 →+ ZMod 5 := if v then AddMonoidHom.id _ else 0
def conditionA (_ : Bool) : AddSubgroup (ZMod 5) := ⊤
def conditionB (v : Bool) : AddSubgroup (ZMod 5) := if v then ⊥ else ⊤

theorem selmerA_eq_top : selmer res conditionA = ⊤ := by
  ext x
  simp [conditionA]

theorem selmerB_eq_bot : selmer res conditionB = ⊥ := by
  ext x
  simp [conditionB, Bool.forall_bool, res]

theorem cardA : Nat.card (selmer res conditionA) = 5 := by
  rw [selmerA_eq_top]
  simp [Nat.card_eq_fintype_card]

theorem cardB : Nat.card (selmer res conditionB) = 1 := by
  rw [selmerB_eq_bot]
  simp

theorem agreeOutside_singleton :
    ∀ v : Bool, v ∉ ({true} : Finset Bool) → conditionA v = conditionB v := by
  intro v hv
  cases v <;> simp_all [conditionA, conditionB]

/-- A one-dimensional residual example where the local factor is attained. -/
theorem local_bound_is_sharp :
    Nat.card (selmer res conditionA) =
      Nat.card (selmer res conditionB) *
        ∏ _v : ↥({true} : Finset Bool), Nat.card (ZMod 5) := by
  rw [cardA, cardB]
  simp [Nat.card_eq_fintype_card, Finset.prod_const]

/-- Mutation: dropping the local factor fails even with agreement off S. -/
theorem no_bound_without_local_factor :
    ¬ Nat.card (selmer res conditionA) ≤ Nat.card (selmer res conditionB) := by
  rw [cardA, cardB]
  decide

/-- Mutation: agreement on S in place of agreement off S gives a false bound. -/
theorem no_bound_with_agreement_inside_only :
    (∀ v : Bool, v ∈ (∅ : Finset Bool) → conditionA v = conditionB v) ∧
    ¬ Nat.card (selmer res conditionA) ≤
      Nat.card (selmer res conditionB) *
        ∏ _v : ↥(∅ : Finset Bool), Nat.card (ZMod 5) := by
  constructor
  · simp
  · rw [cardA, cardB]
    simp

/-- The wrong-side agreement can also fail to give kernel containment for nonempty S. -/
theorem zero_kernel_counterexample_inside_only :
    (∀ v : Bool, v ∈ ({false} : Finset Bool) → conditionA v = conditionB v) ∧
    ∃ x : selmer res conditionA,
      restrictAt res {false} (selmer res conditionA) x = 0 ∧
      (x : ZMod 5) ∉ selmer res conditionB := by
  constructor
  · intro v hv
    cases v <;> simp_all [conditionA, conditionB]
  · refine ⟨⟨1, by rw [selmerA_eq_top]; trivial⟩, ?_, ?_⟩
    · apply (restrictAt_eq_zero_iff res {false} _ _).mpr
      intro v hv
      cases v <;> simp_all [res]
    · rw [selmerB_eq_bot]
      change (1 : ZMod 5) ≠ 0
      decide

end LocalExample

end BSD25

#print axioms BSD25.card_eq_card_range_mul_card_ker
#print axioms BSD25.selmer_card_le_card_mul_local
#print axioms BSD25.mem_other_selmer_iff
#print axioms BSD25.LocalExample.local_bound_is_sharp
#print axioms BSD25.LocalExample.no_bound_without_local_factor
#print axioms BSD25.LocalExample.no_bound_with_agreement_inside_only
#print axioms BSD25.LocalExample.zero_kernel_counterexample_inside_only

namespace BSD25

section PrimeSquare

variable (G : Type*) [AddCommGroup G]

/-- Multiplication by 5 on the additive group. -/
def fiveMap : G →+ G := nsmulAddMonoidHom 5

/-- The subgroup G[5]. -/
def fiveTorsion : AddSubgroup G := (fiveMap G).ker

/-- The subgroup 5G. -/
def fiveImage : AddSubgroup G := (fiveMap G).range

@[simp] theorem mem_fiveTorsion (x : G) :
    x ∈ fiveTorsion G ↔ (5 : ℕ) • x = 0 :=
  Iff.rfl

theorem mem_fiveImage (y : G) :
    y ∈ fiveImage G ↔ ∃ x : G, (5 : ℕ) • x = y :=
  Iff.rfl

/-- The exponent hypothesis means every element is killed by 25. -/
theorem fiveImage_le_fiveTorsion
    (killedBy25 : ∀ x : G, (25 : ℕ) • x = 0) :
    fiveImage G ≤ fiveTorsion G := by
  intro y hy
  obtain ⟨x, rfl⟩ := (mem_fiveImage G y).mp hy
  rw [mem_fiveTorsion, ← mul_smul]
  exact killedBy25 x

theorem card_fiveImage_dvd_card_fiveTorsion [Finite G]
    (killedBy25 : ∀ x : G, (25 : ℕ) • x = 0) :
    Nat.card (fiveImage G) ∣ Nat.card (fiveTorsion G) :=
  AddSubgroup.card_dvd_of_le (fiveImage_le_fiveTorsion G killedBy25)

/-- The numerator and denominator of 5^b, with b signed. -/
def fiveNumerator (b : ℤ) : ℕ := 5 ^ b.toNat
def fiveDenominator (b : ℤ) : ℕ := 5 ^ (-b).toNat

theorem card_eq_card_fiveImage_mul_card_fiveTorsion [Finite G] :
    Nat.card G = Nat.card (fiveImage G) * Nat.card (fiveTorsion G) :=
  card_eq_card_range_mul_card_ker (fiveMap G)

variable [Finite G]

/-- Cancel the positive order of G[5] in the cross-multiplied duality identity. -/
theorem five_image_dual_identity (Alpha DualG : Type*) [Finite Alpha] [Finite DualG]
    (b : ℤ)
    (duality : Nat.card G * Nat.card Alpha * fiveDenominator b =
      fiveNumerator b * Nat.card (fiveTorsion G) * Nat.card DualG) :
    Nat.card (fiveImage G) * Nat.card Alpha * fiveDenominator b =
      fiveNumerator b * Nat.card DualG := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := fiveTorsion G))
  calc
    _ = (Nat.card (fiveImage G) * Nat.card (fiveTorsion G)) *
        Nat.card Alpha * fiveDenominator b := by ac_rfl
    _ = fiveNumerator b * Nat.card (fiveTorsion G) * Nat.card DualG := by
      rw [← card_eq_card_fiveImage_mul_card_fiveTorsion G, duality]
    _ = _ := by ac_rfl

/-- The lower bound for the order of 5G, with all denominators cleared. -/
theorem five_image_dual_lower_bound (Alpha DualG Beta : Type*)
    [Finite Alpha] [Finite DualG] [Finite Beta] (b : ℤ)
    (duality : Nat.card G * Nat.card Alpha * fiveDenominator b =
      fiveNumerator b * Nat.card (fiveTorsion G) * Nat.card DualG)
    (dualComparison : Nat.card Beta ≤ Nat.card DualG) :
    fiveNumerator b * Nat.card Beta ≤
      Nat.card (fiveImage G) * Nat.card Alpha * fiveDenominator b := by
  rw [five_image_dual_identity G Alpha DualG b duality]
  exact Nat.mul_le_mul_left _ dualComparison

/-- If the comparison bounds |Alpha| by |Beta| times a loss factor, the same
    factor bounds the loss in the lower bound for |5G|. -/
theorem five_image_loss_bound (Alpha DualG Beta : Type*)
    [Finite Alpha] [Finite DualG] [Finite Beta] [Nonempty Beta] (b : ℤ) (lossFactor : ℕ)
    (duality : Nat.card G * Nat.card Alpha * fiveDenominator b =
      fiveNumerator b * Nat.card (fiveTorsion G) * Nat.card DualG)
    (dualComparison : Nat.card Beta ≤ Nat.card DualG)
    (alphaComparison : Nat.card Alpha ≤ Nat.card Beta * lossFactor) :
    fiveNumerator b ≤ Nat.card (fiveImage G) * lossFactor * fiveDenominator b := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := Beta))
  calc
    _ = fiveNumerator b * Nat.card Beta := by ac_rfl
    _ ≤ Nat.card (fiveImage G) * Nat.card Alpha * fiveDenominator b :=
      five_image_dual_lower_bound G Alpha DualG Beta b duality dualComparison
    _ ≤ Nat.card (fiveImage G) * (Nat.card Beta * lossFactor) * fiveDenominator b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ alphaComparison)
    _ = _ := by ac_rfl

/-- Use the full local orders as the loss factor when Alpha and Beta are the
    two Selmer groups on a common ambient group. -/
theorem five_image_loss_bound_of_selmer_comparison
    {Place H : Type*} {L : Place → Type*}
    [AddGroup H] [∀ v, AddGroup (L v)]
    (res : ∀ v, H →+ L v) (S : Finset Place)
    (conditionA conditionB : ∀ v, AddSubgroup (L v))
    [Finite (selmer res conditionA)] [Finite (selmer res conditionB)]
    [∀ v : ↥S, Finite (L v.1)]
    (agreeOutside : ∀ v, v ∉ S → conditionA v = conditionB v)
    (DualG : Type*) [Finite DualG] (b : ℤ)
    (duality : Nat.card G * Nat.card (selmer res conditionA) * fiveDenominator b =
      fiveNumerator b * Nat.card (fiveTorsion G) * Nat.card DualG)
    (dualComparison : Nat.card (selmer res conditionB) ≤ Nat.card DualG) :
    fiveNumerator b ≤
      Nat.card (fiveImage G) * (∏ v : ↥S, Nat.card (L v.1)) * fiveDenominator b :=
  five_image_loss_bound G _ DualG _ b _ duality dualComparison
    (selmer_card_le_card_mul_local res S conditionA conditionB agreeOutside)

end PrimeSquare

section Quotient

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

/-- A homomorphism induces a homomorphism 5G → 5Q. -/
def fiveImageMap (q : G →+ Q) : fiveImage G →+ fiveImage Q where
  toFun x := ⟨q x.1, by
    obtain ⟨g, hg⟩ := (mem_fiveImage G x.1).mp x.2
    exact (mem_fiveImage Q _).mpr ⟨q g, by rw [← map_nsmul, hg]⟩⟩
  map_zero' := Subtype.ext (map_zero q)
  map_add' x y := Subtype.ext (map_add q x.1 y.1)

theorem fiveImageMap_surjective (q : G →+ Q) (surjective : Function.Surjective q) :
    Function.Surjective (fiveImageMap q) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, hz⟩ := (mem_fiveImage Q y).mp hy
  obtain ⟨x, hx⟩ := surjective z
  refine ⟨⟨(5 : ℕ) • x, (mem_fiveImage G _).mpr ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
  change q ((5 : ℕ) • x) = y
  rw [map_nsmul, hx, hz]

/-- The exact loss factor is the intersection of 5G with the quotient kernel. -/
theorem card_fiveImage_eq_card_quotient_mul_card_inf_ker [Finite G]
    (q : G →+ Q) (surjective : Function.Surjective q) :
    Nat.card (fiveImage G) =
      Nat.card (fiveImage Q) * Nat.card (fiveImage G ⊓ q.ker : AddSubgroup G) := by
  let f := fiveImageMap q
  have fSurjective : Function.Surjective f := fiveImageMap_surjective q surjective
  have rangeCard : Nat.card f.range = Nat.card (fiveImage Q) :=
    Nat.card_congr (Equiv.ofBijective (Subtype.val : f.range → fiveImage Q)
      ⟨Subtype.val_injective, fun y => ⟨⟨y, fSurjective y⟩, rfl⟩⟩)
  let kernelEquiv : f.ker ≃ (fiveImage G ⊓ q.ker : AddSubgroup G) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg (fun y : fiveImage Q => (y : Q))
        (show f x.1 = 0 from x.2)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext (show q x.1 = 0 from x.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_eq_card_range_mul_card_ker f, rangeCard, Nat.card_congr kernelEquiv]

/-- For the quotient by K, the order of 5G can drop by at most the order of K. -/
theorem card_fiveImage_le_card_kummer_quotient_mul [Finite G] (K : AddSubgroup G) :
    Nat.card (fiveImage G) ≤ Nat.card (fiveImage (G ⧸ K)) * Nat.card K := by
  rw [card_fiveImage_eq_card_quotient_mul_card_inf_ker (QuotientAddGroup.mk' K)
    (QuotientAddGroup.mk'_surjective K), QuotientAddGroup.ker_mk']
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (AddSubgroup.inclusion inf_le_right) (AddSubgroup.inclusion_injective _))

end Quotient

namespace PrimeExample

theorem zmod25_killed_by_25 (x : ZMod 25) : (25 : ℕ) • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem zmod25_has_element_of_order_25 : addOrderOf (1 : ZMod 25) = 25 :=
  ZMod.addOrderOf_one 25

theorem card_fiveImage_zmod25 : Nat.card (fiveImage (ZMod 25)) = 5 := by
  have imageEq : fiveImage (ZMod 25) = AddSubgroup.zmultiples (5 : ZMod 25) := by
    ext x
    rw [mem_fiveImage, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(y.val : ℤ), ?_⟩
      rw [zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
      rfl
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ZMod 25), ?_⟩
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_comm]
      rfl
  rw [imageEq, Nat.card_zmultiples]
  change addOrderOf ((5 : ℕ) : ZMod 25) = 5
  rw [ZMod.addOrderOf_coe 5 (by decide : (25 : ℕ) ≠ 0)]
  decide

theorem card_fiveTorsion_zmod25 : Nat.card (fiveTorsion (ZMod 25)) = 5 := by
  have h := card_eq_card_fiveImage_mul_card_fiveTorsion (ZMod 25)
  rw [card_fiveImage_zmod25,
    show Nat.card (ZMod 25) = 25 by simp [Nat.card_eq_fintype_card]] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) h.symm

/-- With b = -1, take dual Alpha of order 1 and dual G and Beta of order 25. -/
theorem negative_exponent_identity :
    Nat.card (ZMod 25) * Nat.card (ZMod 1) * fiveDenominator (-1) =
      fiveNumerator (-1) * Nat.card (fiveTorsion (ZMod 25)) * Nat.card (ZMod 25) := by
  rw [card_fiveTorsion_zmod25]
  simp [Nat.card_eq_fintype_card, fiveNumerator, fiveDenominator]

theorem negative_exponent_bound :
    fiveNumerator (-1) * Nat.card (ZMod 25) ≤
      Nat.card (fiveImage (ZMod 25)) * Nat.card (ZMod 1) * fiveDenominator (-1) :=
  five_image_dual_lower_bound (ZMod 25) (ZMod 1) (ZMod 25) (ZMod 25) (-1)
    negative_exponent_identity le_rfl

/-- Mutation: dropping the signed denominator makes the same bound false. -/
theorem no_bound_without_signed_denominator :
    ¬ fiveNumerator (-1) * Nat.card (ZMod 25) ≤
      Nat.card (fiveImage (ZMod 25)) * Nat.card (ZMod 1) := by
  rw [card_fiveImage_zmod25]
  simp [Nat.card_eq_fintype_card, fiveNumerator]

open LocalExample in
/-- With b = 2, local comparison and prime-square cancellation attain equality. -/
theorem positive_selmer_loss_is_sharp :
    fiveNumerator 2 =
      Nat.card (fiveImage (ZMod 25)) *
        (∏ _v : ↥({true} : Finset Bool), Nat.card (ZMod 5)) * fiveDenominator 2 := by
  have duality :
      Nat.card (ZMod 25) * Nat.card (selmer res conditionA) * fiveDenominator 2 =
        fiveNumerator 2 * Nat.card (fiveTorsion (ZMod 25)) * Nat.card (ZMod 1) := by
    rw [cardA, card_fiveTorsion_zmod25]
    simp [Nat.card_eq_fintype_card, fiveNumerator, fiveDenominator]
  have dualComparison : Nat.card (selmer res conditionB) ≤ Nat.card (ZMod 1) := by
    rw [cardB]
    simp [Nat.card_eq_fintype_card]
  apply Nat.le_antisymm
    (five_image_loss_bound_of_selmer_comparison (ZMod 25) res {true}
      conditionA conditionB agreeOutside_singleton (ZMod 1) 2 duality dualComparison)
  rw [card_fiveImage_zmod25]
  simp [Nat.card_eq_fintype_card, Finset.prod_const, fiveNumerator, fiveDenominator]

end PrimeExample

end BSD25

#print axioms BSD25.fiveImage_le_fiveTorsion
#print axioms BSD25.card_fiveImage_dvd_card_fiveTorsion
#print axioms BSD25.five_image_dual_identity
#print axioms BSD25.five_image_dual_lower_bound
#print axioms BSD25.five_image_loss_bound
#print axioms BSD25.five_image_loss_bound_of_selmer_comparison
#print axioms BSD25.fiveImageMap_surjective
#print axioms BSD25.card_fiveImage_eq_card_quotient_mul_card_inf_ker
#print axioms BSD25.card_fiveImage_le_card_kummer_quotient_mul
#print axioms BSD25.PrimeExample.negative_exponent_bound
#print axioms BSD25.PrimeExample.no_bound_without_signed_denominator
#print axioms BSD25.PrimeExample.positive_selmer_loss_is_sharp
#print axioms BSD25.PrimeExample.zmod25_has_element_of_order_25
