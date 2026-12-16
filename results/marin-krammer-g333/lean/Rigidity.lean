import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/- The orbit-basis argument of BRIDGE.md, after normalization of the central
   scalar. All assumptions are local to the theorem. -/
namespace Marin.Rigidity
open Module

inductive Slot where
  | v | X (i : Fin 3) | A (i : Fin 3) | P | Q
  deriving DecidableEq
open Slot

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {d u : K} {B : Basis Slot K V} {S : V →ₗ[K] V} {T : Fin 3 → V →ₗ[K] V}

structure Orbit (d u : K) (B : Basis Slot K V) (S : V →ₗ[K] V)
    (T : Fin 3 → V →ₗ[K] V) : Prop where
  unit : u ≠ 0
  isoS : Function.Bijective S
  isoT : ∀ i, Function.Bijective (T i)
  braid : ∀ i z, S (T i (S z)) = T i (S (T i z))
  pair : ∀ i j z, T i (T (i-1) z) = T j (T (j-1) z)
  Sv : S (B v) = (u^3)⁻¹ • B v
  Tv : ∀ i, T i (B v) = B (X i)
  SX : ∀ i, S (B (X i)) = B (A i)
  Dv : ∀ i, T i (T (i-1) (B v)) = B P
  DQ : ∀ i, T i (T (i-1) (B Q)) = B v
  delta : T 1 (T 0 (S (T 1 (T 0 (S (B v)))))) = (u^2)⁻¹ • B v
  line : ∀ z, S z = (u^3)⁻¹ • z → ∃ a : K, z = a • B v
  defectS : ∀ z, ∃ a : K, S (S z) = z + d • S z + a • B v

namespace Orbit
variable (h : Orbit d u B S T)
include h

lemma SP : S (B P) = u • B Q := by
  have hu := h.unit
  have hp : T 1 (T 0 (B v)) = B P := h.Dv 1
  have hq : T 1 (T 0 (B Q)) = B v := h.DQ 1
  have e := h.delta
  rw [h.Sv, map_smul, map_smul, hp, map_smul, map_smul, map_smul] at e
  apply (h.isoT 0).1
  apply (h.isoT 1).1
  rw [map_smul, map_smul, hq, ← smul_inv_smul₀ (pow_ne_zero 3 hu) (T 1 _), e]
  match_scalars
  field_simp
  ring

-- STᵢ takes the S-line to the Tᵢ-line and conjugates the quadratic defect.
lemma defectT (i : Fin 3) (z : V) :
    ∃ a : K, T i (T i z) = z + d • T i z + a • B (A i) := by
  obtain ⟨x, rfl⟩ := h.isoS.2 z
  obtain ⟨y, rfl⟩ := (h.isoT i).2 x
  obtain ⟨a, ha⟩ := h.defectS y
  refine ⟨a, ?_⟩
  rw [← h.braid, ← h.braid, ha, map_add, map_add, map_smul, map_smul,
      map_add, map_add, map_smul, map_smul, h.Tv, h.SX]

lemma TA (i : Fin 3) : T i (B (A i)) = (u^3)⁻¹ • B (A i) := by
  have e := h.braid i (B v)
  rw [h.Sv, map_smul, map_smul, h.Tv, h.SX] at e
  exact e.symm

lemma first (i : Fin 3) :
    S (B (A i)) = B (X i) + d • B (A i) - d • B v ∧
    T i (B (X i)) = B v + d • B (X i) - (d * (u^3)⁻¹) • B (A i) := by
  obtain ⟨f, hf⟩ := h.defectS (B (X i))
  obtain ⟨b, hb⟩ := h.defectT i (B v)
  rw [h.SX] at hf
  rw [h.Tv] at hb
  have e := h.braid i (B (A i))
  rw [h.TA, map_smul, map_smul] at e
  obtain ⟨a, ha⟩ := h.line _ e
  rw [hf, map_add, map_add, map_smul, map_smul, h.Tv, h.TA, hb] at ha
  have coord (j : Slot) := congrArg (fun z => B.repr z j) ha
  have cf := coord (X i)
  have cb := coord (A i)
  simp [Finsupp.single_apply] at cf cb
  have fd : f = -d := by linear_combination cf
  have bd : b = -(d * (u^3)⁻¹) := by linear_combination cb
  rw [fd] at hf
  rw [bd] at hb
  simpa only [neg_smul, ← sub_eq_add_neg] using And.intro hf hb

omit h in
private lemma pp (i : Fin 3) : i - 1 - 1 = i + 1 := by revert i; decide
omit h in
private lemma nn (i : Fin 3) : i + 1 + 1 = i - 1 := by revert i; decide
omit h in
private lemma ne (i : Fin 3) : i + 1 ≠ i - 1 := by revert i; decide

lemma TXprev (i : Fin 3) : T i (B (X (i-1))) = B P := by
  rw [← h.Tv, h.Dv]

lemma TQ (i : Fin 3) :
    T i (B Q) = B (X (i+1)) - d • B v + d • B (A (i+1)) := by
  apply (h.isoT (i+1)).1
  have e := h.DQ (i+1)
  rw [add_sub_cancel_right] at e
  rw [e, map_add, map_sub, map_smul, map_smul, h.Tv, h.TA, (h.first _).2]
  module

lemma TAprev (i : Fin 3) : T i (B (A (i-1))) = u • B (A (i+1)) := by
  apply h.isoS.1
  have e := h.braid i (B (X (i-1)))
  rw [h.SX, h.TXprev, h.SP, map_smul, h.TQ] at e
  rw [e, map_smul, (h.first _).1]
  module

private lemma move (i : Fin 3) :
    T (i+1) (T i (B (A (i+1)))) = ((u^3)⁻¹ * u) • B (A i) := by
  have e := h.pair (i+1) (i-1) (B (A (i+1)))
  rw [add_sub_cancel_right, pp, h.TA, map_smul, ← pp i, h.TAprev,
    sub_add_cancel, smul_smul] at e
  simpa only [pp] using e

lemma TAnext (i : Fin 3) :
    T i (B (A (i+1))) = u⁻¹ • B (A (i-1)) + d • B (A (i+1)) -
      (d / u^2) • B (A i) := by
  have hu := h.unit
  have shape (j : Fin 3) : ∃ f : K, T j (B (A (j+1))) =
      u⁻¹ • B (A (j-1)) + d • B (A (j+1)) + f • B (A j) := by
    obtain ⟨a, ha⟩ := h.defectT j (B (A (j-1)))
    rw [h.TAprev, map_smul] at ha
    refine ⟨a/u, ?_⟩
    rw [← inv_smul_smul₀ hu (T j _), ha]
    match_scalars <;> field_simp
  obtain ⟨f, hf⟩ := shape i
  obtain ⟨g, hg⟩ := shape (i+1)
  rw [nn, add_sub_cancel_right] at hg
  have e := h.move i
  have a := h.TAprev (i+1)
  rw [add_sub_cancel_right, nn] at a
  rw [hf, map_add, map_add, map_smul, map_smul, map_smul, hg, h.TA, a] at e
  have c := congrArg (fun z => B.repr z (A (i-1))) e
  have ni : i ≠ i - 1 := by clear * - i; revert i; decide
  simp [Finsupp.single_apply, ne i, Ne.symm (ne i), ni] at c
  have fd : f = -(d / u^2) := by
    field_simp at c ⊢
    linear_combination c
  rw [hf, fd, neg_smul, ← sub_eq_add_neg]

lemma lastT (i : Fin 3) :
    T i (B P) = B (X (i-1)) + d • B P - (d * u * (u^3)⁻¹) • B (A i) ∧
    T i (B (X (i+1))) = B Q + d • T i (B Q) - (d / u) • B (A i) +
      d • B (X i) - d • T i (B (A (i+1))) := by
  obtain ⟨b, hb⟩ := h.defectT i (B (X (i-1)))
  rw [h.TXprev] at hb
  obtain ⟨e, he⟩ := h.defectT i (B Q)
  have hx : T i (B (X (i+1))) = B Q + d • T i (B Q) + e • B (A i) +
      d • B (X i) - d • T i (B (A (i+1))) := by
    nth_rw 1 [h.TQ i] at he
    rw [map_add, map_sub, map_smul, map_smul, h.Tv] at he
    rw [← he]
    module
  have eq := h.pair (i+1) i (B (X (i+1)))
  have a := h.TAprev (i+1)
  have p := h.TXprev (i-1)
  have r := h.TXprev (i+1)
  have q := h.DQ (i+1)
  rw [add_sub_cancel_right, nn] at a
  rw [pp] at p
  rw [add_sub_cancel_right] at r q eq
  rw [p, hb, hx, map_sub, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, q, a, r, h.move, h.TQ (i+1), nn] at eq
  have cf := congrArg (fun z => B.repr z (A (i-1))) eq
  have cb := congrArg (fun z => B.repr z (A i)) eq
  have ni : i ≠ i - 1 := by clear * - i; revert i; decide
  simp [Finsupp.single_apply, ni, Ne.symm ni] at cf cb
  have hu := h.unit
  have ef : e = -(d/u) := by
    field_simp
    linear_combination cf
  have bf : b = -(d * u * (u^3)⁻¹) := by linear_combination -cb
  rw [hb, hx, bf, ef, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]

  exact ⟨rfl,rfl⟩

lemma SQ :
    S (B Q) = u⁻¹ • B P + d • B Q + ((d^2*(1-u^2)-d*u)/u^3) • B v := by
  have hu := h.unit
  obtain ⟨a, ha⟩ := h.defectS (B P)
  rw [h.SP, map_smul] at ha
  have shape : S (B Q) = u⁻¹ • B P + d • B Q + (a/u) • B v := by
    rw [← inv_smul_smul₀ hu (S _), ha]
    match_scalars <;> field_simp
  let i : Fin 3 := 0
  have eq := h.braid i (B (A (i+1)))
  simp only [map_add, map_sub, map_smul, h.Sv, h.Tv, h.SX, h.SP, h.TA i,
    (h.first i).1, (h.first (i-1)).1, (h.first (i+1)).1,
    (h.first i).2, h.TAprev i, h.TAnext i, h.TXprev i, (h.lastT i).2, h.TQ i, shape] at eq
  have c := congrArg (fun z => B.repr z v) eq
  simp [Finsupp.single_apply] at c
  have ac : a/u = (d^2*(1-u^2)-d*u)/u^3 := by
    field_simp at c ⊢
    apply (mul_left_cancel₀ (pow_ne_zero 3 hu))
    linear_combination c
  rw [shape, ac]

theorem unique {S' : V →ₗ[K] V} {T' : Fin 3 → V →ₗ[K] V}
    (h' : Orbit d u B S' T') : S = S' ∧ T = T' := by
  constructor
  · apply B.ext
    rintro (_|i|i|_|_)
    · rw [h.Sv, h'.Sv]
    · rw [h.SX, h'.SX]
    · rw [(h.first i).1, (h'.first i).1]
    · rw [h.SP, h'.SP]
    · rw [h.SQ, h'.SQ]
  · funext i
    apply B.ext
    have cases3 (j : Fin 3) : j = i ∨ j = i-1 ∨ j = i+1 := by
      clear * - i j; revert i j; decide
    rintro (_|j|j|_|_)
    · rw [h.Tv, h'.Tv]
    · rcases cases3 j with rfl|rfl|rfl
      · rw [(h.first _).2, (h'.first _).2]
      · rw [h.TXprev, h'.TXprev]
      · rw [(h.lastT i).2, (h'.lastT i).2, h.TQ, h'.TQ, h.TAnext, h'.TAnext]
    · rcases cases3 j with rfl|rfl|rfl
      · rw [h.TA, h'.TA]
      · rw [h.TAprev, h'.TAprev]
      · rw [h.TAnext, h'.TAnext]
    · rw [(h.lastT i).1, (h'.lastT i).1]
    · rw [h.TQ, h'.TQ]

#print axioms unique
end Orbit
end Marin.Rigidity
