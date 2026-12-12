import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.MvPolynomial.Funext

/-! Coefficient and resultant coordinates for generic reciprocal recovery. -/
noncomputable section
open Polynomial
namespace SZ

def Pal {K : Type} [Field K] (g : ℕ) (f : K[X]) : Prop :=
  f.Monic ∧ f.natDegree = 2 * g ∧ ∀ j ≤ 2 * g, f.coeff j = f.coeff (2 * g - j)

def coeffs {K : Type} [Field K] (g : ℕ) (f : K[X]) (i : Fin g) := f.coeff (i.val + 1)

def Counts {K : Type} [Field K] (g : ℕ) (f q : K[X]) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ g + 1 →
    f.resultant (X ^ n - 1) = q.resultant (X ^ n - 1)

def Claim : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : ℕ), 0 < g →
    ∃ D : MvPolynomial (Fin g) K, D ≠ 0 ∧
      ∀ f q : K[X], Pal g f → Pal g q →
        MvPolynomial.eval (coeffs g f) D ≠ 0 → Counts g f q → f = q

variable {K E : Type} [Field K] [Field E] {g : ℕ}

def traces (K : Type) [Field K] (n : ℕ) : Finset K := by
  classical
  exact (primitiveRoots n K).image (fun z => z + z⁻¹)

def H (a : Fin g → K) (x : K) := ∏ i, (x - a i)

structure Good (S : Fin g → Finset K) (a : Fin g → K) : Prop where
  mem : ∀ i, a i ∈ S i
  away : ∀ i, ∀ x ∈ S i, x ≠ 2
  sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  extreme : ∀ c, (∀ i, c i ∈ S i) → H c 2 = H a 2 → c = a

def L (a : Fin g → K) (i : Fin g) (x : K) :=
  ∏ j ∈ Finset.univ.erase i, ((x - a j) / (2 - a j))

def V (a w : Fin g → K) (x : K) := H a x + ∑ i, w i * L a i x

def P (S : Fin g → Finset K) (a w : Fin g → K) (i : Fin g) :=
  ∏ x ∈ S i, V a w x

def Safe (S : Fin g → Finset K) (a w : Fin g → K) : Prop :=
  V a w 2 ≠ 0 ∧ ∀ i, P S a w i ≠ 0

def Same (S : Fin g → Finset K) (a w v : Fin g → K) : Prop :=
  (∑ i, w i) = ∑ i, v i ∧ ∀ i, P S a w i ^ 2 = P S a v i ^ 2

def UniqueAt (S : Fin g → Finset K) (a w : Fin g → K) : Prop :=
  Safe S a w ∧ ∀ v, Same S a w v → w = v

def Represents (a w : Fin g → K) (f : K[X]) : Prop :=
  ∀ z : K, z ≠ 0 → f.eval z = z ^ g * V a w (z + z⁻¹)

def liftSets (j : K →+* E) (S : Fin g → Finset K) (i : Fin g) :=
  (S i).map ⟨j, j.injective⟩

def Center (j : K →+* E) (w : Fin g → E) : Prop :=
  ∃ (O : ValuationSubring E) (t : E), t ≠ 0 ∧ (∀ x, j x ∈ O) ∧
    t ∈ O.nonunits ∧ ∀ i, w i / t - 1 ∈ O.nonunits

def Branch (S : Fin g → Finset K) (a : Fin g → K) : Prop :=
  ∀ (E : Type) [Field E] (j : K →+* E) (w : Fin g → E),
    Center j w → UniqueAt (liftSets j S) (j ∘ a) w

structure Inputs : Prop where
  nodes : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : ℕ), 0 < g →
    ∃ a : Fin g → K, Good (fun i => traces K (i.val + 2)) a
  chart : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : ℕ), 0 < g →
    ∀ (a : Fin g → K), Good (fun i => traces K (i.val + 2)) a →
    ∃ e : K[X] → (Fin g → K), (∀ f, Pal g f → Represents a (e f) f) ∧
      (∀ f q, Pal g f → Pal g q → e f = e q → f = q) ∧
      ∀ D : MvPolynomial (Fin g) K, D ≠ 0 →
        ∃ B : MvPolynomial (Fin g) K, B ≠ 0 ∧ ∀ f, Pal g f →
          MvPolynomial.eval (coeffs g f) B ≠ 0 → MvPolynomial.eval (e f) D ≠ 0
  recover : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : ℕ), 0 < g →
    ∀ (S : Fin g → Finset K) (a w v : Fin g → K),
    S = (fun i => traces K (i.val + 2)) → Good S a →
    ∀ f q : K[X], Pal g f → Pal g q → Represents a w f → Represents a v q →
      Safe S a w → Counts g f q → Same S a w v
  specialize : ∀ (K : Type) [Field K] [CharZero K] (g : ℕ), 0 < g →
    ∀ (S : Fin g → Finset K) (a : Fin g → K), Good S a → Branch S a →
    ∃ D : MvPolynomial (Fin g) K, D ≠ 0 ∧
      ∀ w, MvPolynomial.eval w D ≠ 0 → UniqueAt S a w
  branch : ∀ (K : Type) [Field K] [CharZero K] (g : ℕ), 0 < g →
    ∀ (S : Fin g → Finset K) (a : Fin g → K), Good S a → Branch S a

theorem main_of_inputs (h : Inputs) : Claim := by
  intro K _ _ _ g hg
  obtain ⟨a, ha⟩ := h.nodes K g hg
  obtain ⟨e, rep, inj, back⟩ := h.chart K g hg a ha
  obtain ⟨D, hd, he⟩ := h.specialize K g hg _ a ha (h.branch K g hg _ a ha)
  obtain ⟨B, hb, hb'⟩ := back D hd
  refine ⟨B, hb, ?_⟩
  intro f q hf hq hfB eq
  obtain ⟨safe, uniq⟩ := he _ (hb' _ hf hfB)
  exact inj f q hf hq (uniq _ (h.recover K g hg _ a _ _ rfl ha f q hf hq
    (rep f hf) (rep q hq) safe eq))

#print axioms main_of_inputs
end SZ
