import UnfaithfulQuotient

/-!
# Challenge file: an unfaithful impartial misère quotient map of order 14

This file restates the main theorem of `UnfaithfulQuotient.lean` together with
both sides of the exact-order-14 characterization (soundness of `phi` and
pairwise distinguishability of all 14 classes) and kernel normality, and checks
the exact axiom dependencies. No external packages or Mathlib imports are used.

The four games `A = {0}`, `B = {0, A}`, `C = {B, 2B, 2A}`, and `D = {B + C, 2B}`
generate a follower- and sum-closed universe modeled by `Pos` (`Nat × Nat × Nat × Nat`)
whose exact misère quotient has 14 classes (`Fin 14`), losing set
`P14 = {1, 6, 8, 10}`, and normal kernel `K = {8, 11, 12, 13}` with identity `8`.
The quotient map sends `B` and `D` to the same class (`2`), yet `B` and `D`
have normal-play Sprague–Grundy values `2` and `1`.
-/

namespace PlambeckSiegelUnfaithful

/-- Multiplication on the 14-element quotient monoid induced by `applyPos`. -/
def mul14 (x y : Fin 14) : Fin 14 := applyPos (rep14 y) x

/-- Kernel membership predicate: `K = {8, 11, 12, 13}`. -/
def isKernel14 (x : Fin 14) : Bool :=
  match x.val with
  | 8 | 11 | 12 | 13 => true
  | _ => false

/-- The 14-element multiplication is commutative, associative, and has identity 0. -/
theorem mul14_comm : ∀ x y : Fin 14, mul14 x y = mul14 y x := by decide
theorem mul14_assoc : ∀ x y z : Fin 14, mul14 (mul14 x y) z = mul14 x (mul14 y z) := by decide
theorem mul14_zero : ∀ x : Fin 14, mul14 ⟨0, by decide⟩ x = x := by decide

/-- Coordinatewise addition of positions is commutative. -/
theorem add_comm_pos (x y : Pos) : add x y = add y x := by
  cases x; cases y; simp [add, Nat.add_comm]

/-- Upper bound on the quotient order (at most 14 classes): positions with the same
    `phi`-image have identical misère outcomes after adding any position `z : Pos`. -/
theorem phi_sound_equiv :
    ∀ x y z : Pos, phi x = phi y → isMisereP (add x z) = isMisereP (add y z) := by
  intro x y z h
  rw [add_comm_pos x z, add_comm_pos y z, isMisereP_eq_P14, isMisereP_eq_P14, phi_add, phi_add, h]

/-- Class `8` is the minimal idempotent; `K = {8, 11, 12, 13}` is the kernel (an
    elementary abelian 2-group of order 4) and `K ∩ P = {8}`, so the quotient is normal. -/
theorem kernel14_characterization :
    (∀ x : Fin 14, isKernel14 x = true ↔ ∃ y : Fin 14, mul14 ⟨8, by decide⟩ y = x) ∧
    (∀ x : Fin 14, isKernel14 x = true → mul14 x x = ⟨8, by decide⟩) ∧
    (∀ x : Fin 14, (isKernel14 x = true ∧ P14 x = true) ↔ x = ⟨8, by decide⟩) := by
  decide

/-- Dropping faithfulness breaks Plambeck–Siegel Theorem 6.4 even for normal quotients:
    `z · Φ(B) = z · Φ(D)` in the kernel while `G(B) ≠ G(D)`. -/
theorem kernel_projection_collapses_grundy :
    mul14 ⟨8, by decide⟩ (phi posB) = mul14 ⟨8, by decide⟩ (phi posD) ∧
    grundy posB ≠ grundy posD := by
  refine ⟨by decide, ?_⟩
  rw [grundy_B, grundy_D]
  decide

/-- Combined headline theorem:
    (a) `B` and `D` have identical misère outcomes in every additive context `x : Pos`;
    (b) their normal-play Sprague–Grundy values are `2` and `1`;
    (c) `phi : Pos → Fin 14` is surjective (`phi_rep14`), sound (`phi_sound_equiv`,
        giving at most 14 classes), and separates all 14 labels (`quotient_minimal`,
        giving at least 14 classes);
    (d) `K = {8, 11, 12, 13}` meets `P14` only in the idempotent `8`. -/
theorem main_unfaithful_quotient_theorem :
    (∀ x : Pos, isMisereP (add posB x) = isMisereP (add posD x)) ∧
    grundy posB = 2 ∧
    grundy posD = 1 ∧
    (∀ x y z : Pos, phi x = phi y → isMisereP (add x z) = isMisereP (add y z)) ∧
    (∀ q : Fin 14, phi (rep14 q) = q) ∧
    (∀ q1 q2 : Fin 14,
      (∀ y : Fin 14, isMisereP (add (rep14 q1) (rep14 y)) = isMisereP (add (rep14 q2) (rep14 y))) →
      q1 = q2) ∧
    (∀ x : Fin 14, (isKernel14 x = true ∧ P14 x = true) ↔ x = ⟨8, by decide⟩) := by
  refine ⟨misere_equiv_B_D, grundy_B, grundy_D, phi_sound_equiv, phi_rep14, quotient_minimal, ?_⟩
  exact kernel14_characterization.2.2

end PlambeckSiegelUnfaithful

/-- info: 'PlambeckSiegelUnfaithful.main_unfaithful_quotient_theorem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PlambeckSiegelUnfaithful.main_unfaithful_quotient_theorem

/-- info: 'PlambeckSiegelUnfaithful.kernel_projection_collapses_grundy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PlambeckSiegelUnfaithful.kernel_projection_collapses_grundy
