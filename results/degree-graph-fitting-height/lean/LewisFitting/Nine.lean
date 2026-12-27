import LewisFitting.CDPS
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/- The exception in CDPS 3.6.
Use the four antipodal pairs. No structure theorem on GL(2,3) is required. -/
namespace Lewis
variable {A : Type} [AddCommGroup A]

def Lines3 (A : Type) [AddCommGroup A] := {s : Set A // ∃ a, a ≠ 0 ∧ s = {a,-a}}

def through {a : A} (ha : a ≠ 0) : Lines3 A := ⟨{a,-a},a,ha,rfl⟩

theorem sameLine {a : A} (ha : a ≠ 0) (s : Lines3 A) (h : a ∈ s.val) :
    s = through ha := by
  rcases s with ⟨_,b,hb,rfl⟩
  apply Subtype.ext
  change ({b,-b} : Set A) = {a,-a}
  rcases Set.mem_insert_iff.mp h with e|e
  · rw [e]
  · change a = -b at e
    rw [e, neg_neg, Set.pair_comm]

theorem nonzero {s : Lines3 A} {a : A} (ha : a ∈ s.val) : a ≠ 0 := by
  rcases s with ⟨_,b,hb,rfl⟩
  rcases Set.mem_insert_iff.mp ha with e|e
  · exact e.symm ▸ hb
  · change a = -b at e
    rw [e]
    exact neg_ne_zero.mpr hb

noncomputable def partition3 :
    (Σ s : Lines3 A, s.val) ≃ ↥((Set.univ : Set A) \ {0}) where
  toFun x := ⟨x.2.val,Set.mem_univ _,nonzero x.2.property⟩
  invFun x := ⟨through (show x.val ≠ 0 from x.property.2),x.val,Set.mem_insert _ _⟩
  left_inv := by
    rintro ⟨s,⟨a,h⟩⟩
    have hx : a ≠ 0 := nonzero h
    obtain rfl := sameLine hx s h
    rfl
  right_inv _ := rfl

instance [Finite A] : Finite (Lines3 A) := by
  unfold Lines3
  infer_instance

theorem fourLines [Finite A] (ha : Nat.card A = 9) (e : ∀ a : A, (3:ℕ) • a = 0) :
    Nat.card (Lines3 A) = 4 := by
  let := Fintype.ofFinite (Lines3 A)
  have size : ∀ s : Lines3 A, Nat.card s.val = 2 := by
    rintro ⟨_,a,h,rfl⟩
    apply (Nat.card_coe_set_eq _).trans
    apply Set.ncard_pair
    intro eq
    have zero : a+a = 0 := by nth_rw 2 [eq]; exact add_neg_cancel _
    have f := e a
    rw [show 3 = 2+1 from rfl, succ_nsmul, two_nsmul,zero,zero_add] at f
    exact h f
  have eq := Nat.card_congr (partition3 (A := A))
  rw [Nat.card_sigma, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ,ha] at eq
  simp only [size, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at eq
  omega

def moveLine (g : AutA A) (s : Lines3 A) : Lines3 A :=
  ⟨g '' s.val, by
    rcases s with ⟨_,a,h,rfl⟩
    exact ⟨g a, (map_ne_zero_iff g g.injective).mpr h, by rw [Set.image_pair,map_neg]⟩⟩

theorem move_mul (g h : AutA A) (s : Lines3 A) :
    moveLine (g*h) s = moveLine g (moveLine h s) := by
  apply Subtype.ext
  exact (Set.image_image g h s.val).symm

theorem move_one (s : Lines3 A) : moveLine 1 s = s :=
  Subtype.ext (Set.image_id s.val)

def proj3 : AutA A →* Equiv.Perm (Lines3 A) where
  toFun g :=
    { toFun := moveLine g
      invFun := moveLine g⁻¹
      left_inv := fun s => by rw [← move_mul,inv_mul_cancel,move_one]
      right_inv := fun s => by rw [← move_mul,mul_inv_cancel,move_one] }
  map_one' := Equiv.ext move_one
  map_mul' g h := Equiv.ext (move_mul g h)

theorem square_kernel (g : AutA A) (hg : proj3 g = 1) : g^2 = 1 := by
  apply LinearEquiv.ext
  intro x
  rw [pow_two,LinearEquiv.mul_apply]
  change g (g x) = x
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero]
  have stable : moveLine g (through hx) = through hx := DFunLike.congr_fun hg _
  have h : g x ∈ (through hx).val := by
    rw [← stable]
    exact Set.mem_image_of_mem g (Set.mem_insert _ _)
  rcases Set.mem_insert_iff.mp h with a|a
  · rw [a,a]
  · change g x = -x at a
    rw [a,map_neg,a,neg_neg]

theorem fourth {X : Type} [Finite X] (card : Nat.card X = 4)
    {g : Equiv.Perm X} (hg : g ∈ derivedSeries (Equiv.Perm X) 2) : g^4 = 1 := by
  classical
  let := Fintype.ofFinite X
  have ht : g ∈ ⁅alternatingGroup X,alternatingGroup X⁆ :=
    Subgroup.commutator_mono alternatingGroup.commutator_perm_le
      alternatingGroup.commutator_perm_le hg
  rw [← Subgroup.map_subtype_commutator, ← alternatingGroup.kleinFour_eq_commutator card] at ht
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp ht
  let b : alternatingGroup.kleinFour X := ⟨a,ha⟩
  have hb : b ^ 4 = 1 := by
    rw [← alternatingGroup.kleinFour_card_of_card_eq_four card, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  exact congrArg (fun c : alternatingGroup.kleinFour X => c.val.val) hb

theorem exceptional [Finite A] (ha : Nat.card A = 9) (e : ∀ a : A, (3:ℕ) • a = 0)
    (J : Subgroup (AutA A)) : IsPGroup 2 (derivedSeries J 2) := by
  intro g
  refine ⟨3,?_⟩
  have h := map_derivedSeries_le_derivedSeries (proj3.comp J.subtype) 2
    (Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩)
  have f : proj3 (g.val.val ^ 4) = 1 := by rw [map_pow]; exact fourth (fourLines ha e) h
  have k := square_kernel _ f
  rw [← pow_mul] at k
  exact Subtype.ext (Subtype.ext k)

end Lewis
