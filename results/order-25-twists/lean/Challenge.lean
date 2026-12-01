import BSD25

/-! The two finite-group statements used for the isogeny Selmer group and
its quotient by the image of rational points. -/

open BSD25
open scoped BigOperators

namespace Challenge

theorem localComparison (G : Type*) [AddCommGroup G] [Finite G]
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
  five_image_loss_bound_of_selmer_comparison G res S conditionA conditionB
    agreeOutside DualG b duality dualComparison

theorem quotientIntersection {G Q : Type*} [AddCommGroup G] [AddCommGroup Q] [Finite G]
    (q : G →+ Q) (surjective : Function.Surjective q) :
    Nat.card (fiveImage G) =
      Nat.card (fiveImage Q) * Nat.card (fiveImage G ⊓ q.ker : AddSubgroup G) :=
  card_fiveImage_eq_card_quotient_mul_card_inf_ker q surjective

end Challenge

/-- info: 'Challenge.localComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.localComparison

/-- info: 'Challenge.quotientIntersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.quotientIntersection

/-- info: 'BSD25.card_eq_card_range_mul_card_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.card_eq_card_range_mul_card_ker

/-- info: 'BSD25.selmer_card_le_card_mul_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.selmer_card_le_card_mul_local

/-- info: 'BSD25.mem_other_selmer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.mem_other_selmer_iff

/-- info: 'BSD25.LocalExample.local_bound_is_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.LocalExample.local_bound_is_sharp

/-- info: 'BSD25.LocalExample.no_bound_without_local_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.LocalExample.no_bound_without_local_factor

/-- info: 'BSD25.LocalExample.no_bound_with_agreement_inside_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.LocalExample.no_bound_with_agreement_inside_only

/-- info: 'BSD25.LocalExample.zero_kernel_counterexample_inside_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.LocalExample.zero_kernel_counterexample_inside_only

/-- info: 'BSD25.fiveImage_le_fiveTorsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.fiveImage_le_fiveTorsion

/-- info: 'BSD25.card_fiveImage_dvd_card_fiveTorsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.card_fiveImage_dvd_card_fiveTorsion

/-- info: 'BSD25.five_image_dual_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.five_image_dual_identity

/-- info: 'BSD25.five_image_dual_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.five_image_dual_lower_bound

/-- info: 'BSD25.five_image_loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.five_image_loss_bound

/-- info: 'BSD25.five_image_loss_bound_of_selmer_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.five_image_loss_bound_of_selmer_comparison

/-- info: 'BSD25.fiveImageMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.fiveImageMap_surjective

/-- info: 'BSD25.card_fiveImage_eq_card_quotient_mul_card_inf_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.card_fiveImage_eq_card_quotient_mul_card_inf_ker

/-- info: 'BSD25.card_fiveImage_le_card_kummer_quotient_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.card_fiveImage_le_card_kummer_quotient_mul

/-- info: 'BSD25.PrimeExample.negative_exponent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.PrimeExample.negative_exponent_bound

/-- info: 'BSD25.PrimeExample.no_bound_without_signed_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.PrimeExample.no_bound_without_signed_denominator

/-- info: 'BSD25.PrimeExample.positive_selmer_loss_is_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.PrimeExample.positive_selmer_loss_is_sharp

/-- info: 'BSD25.PrimeExample.zmod25_has_element_of_order_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BSD25.PrimeExample.zmod25_has_element_of_order_25
