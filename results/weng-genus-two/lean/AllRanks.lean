module

public import WengGenusTwo
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Finite fields, curves, and the rank arithmetic

The base fields, curve schemes and first two point counts have concrete definitions.
This file also states an abstract theorem parameterized by a geometric source.
The concrete geometric theorem is stated in `QuarticExtraction`.
-/

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

@[expose] public section

namespace WengGenusTwo

noncomputable section

/-- The order of every finite field can be presented this way. -/
structure FieldOrder where
  p : ℕ
  exponent : ℕ
  prime : p.Prime
  exponent_pos : 0 < exponent

instance (F : FieldOrder) : Fact F.p.Prime := ⟨F.prime⟩

abbrev FieldOrder.base (F : FieldOrder) := GaloisField F.p F.exponent

def FieldOrder.q (F : FieldOrder) : ℕ := F.p ^ F.exponent

theorem FieldOrder.card_base (F : FieldOrder) : Nat.card F.base = F.q :=
  GaloisField.card F.p F.exponent F.exponent_pos.ne'

theorem FieldOrder.card_extension_two (F : FieldOrder) :
    Nat.card (FiniteField.Extension F.base F.p 2) = F.q ^ 2 := by
  rw [FiniteField.natCard_extension, F.card_base]

/-- A smooth proper geometrically connected curve over the indicated finite field.
The smooth relative dimension records the curve condition. -/
structure Curve (F : FieldOrder) where
  scheme : Scheme.{0}
  toBase : scheme ⟶ Spec (CommRingCat.of F.base)
  smooth : SmoothOfRelativeDimension 1 toBase
  proper : IsProper toBase
  connected : GeometricallyConnected toBase

/-- Rational points over a specified finite extension, as morphisms over the base. -/
def Curve.points {F : FieldOrder} (X : Curve F) (L : Type) [Field L] [Algebra F.base L] :=
  { f : Spec (CommRingCat.of L) ⟶ X.scheme //
    f ≫ X.toBase = Spec.algebraMap F.base L }

def Curve.N₁ {F : FieldOrder} (X : Curve F) : ℕ := Nat.card (X.points F.base)

def Curve.N₂ {F : FieldOrder} (X : Curve F) : ℕ :=
  Nat.card (X.points (FiniteField.Extension F.base F.p 2))

/-- Coefficients of the genus-two Artin numerator obtained from the point counts. -/
def Curve.artinA {F : FieldOrder} (X : Curve F) : ℚ := (X.N₁ : ℚ) - F.q - 1

def Curve.artinB {F : FieldOrder} (X : Curve F) : ℚ :=
  ((X.N₂ : ℚ) - (F.q : ℚ) ^ 2 - 1 + X.artinA ^ 2) / 2

/-- The integral superset used by the finite arithmetic. The fourth condition
is positivity of the Artin numerator at one, the Jacobian order. -/
def WeilEnvelope (q : ℕ) (a b : ℤ) : Prop :=
  |a| ≤ (q : ℤ) + 1 ∧
  -2 * (q : ℤ) ≤ b ∧ b ≤ 6 * (q : ℤ) ∧
  0 < numerator (q : ℤ) a b 1 ∧
  CircleMargins (q : ℚ) (a : ℚ) (b : ℚ)

def completedArtin (q a b t : ℚ) : ℚ :=
  numerator q a b t / (t * (1 - t) * (1 - q * t))

/-- The empty Weyl factor is one. The factor for a positive index starts with the
residue at the Artin pole. Reciprocity writes that residue as `P(1)/(q-1)`. -/
def v (q a b : ℚ) (j : ℕ) : ℚ :=
  if j = 0 then 1 else
    numerator q a b 1 / (q - 1) *
      ∏ i ∈ Finset.Icc 2 j, completedArtin q a b (q ^ i)⁻¹

def adjacentDenominator (q : ℚ) : List ℕ → ℚ
  | x :: y :: xs => (1 - q ^ (x + y)) * adjacentDenominator q (y :: xs)
  | _ => 1

def weight (q a b : ℚ) (parts : List ℕ) : ℚ :=
  (parts.map (v q a b)).prod / adjacentDenominator q parts

/-- Normalized degree-zero mass, given by the ordered composition sum. -/
def mass (q a b : ℚ) (j : ℕ) : ℚ :=
  ∑ K : Composition j, weight q a b K.blocks

def firstWeighted (q a b : ℚ) (j : ℕ) : ℚ :=
  ∑ K : Composition j, q ^ (1 + K.blocks.headD 0) * weight q a b K.blocks

def lastWeighted (q a b : ℚ) (j : ℕ) : ℚ :=
  ∑ K : Composition j, (q ^ K.blocks.getLastD 0)⁻¹ * weight q a b K.blocks

/-- Equation (1) of the uniform manuscript. In rank one these are the Artin
coefficients. In ranks above one the common normalizing mass is `M_(n-1)`. -/
def rankCoefficients (q a b : ℚ) (n : ℕ) : ℚ × ℚ :=
  if n = 1 then (a, b) else
    let m := n - 1
    let Q := q ^ n
    let A := q + 1 + a +
      (firstWeighted q a b m - lastWeighted q a b m -
        ∑ k ∈ Finset.Ico 1 m, lastWeighted q a b k * mass q a b (m - k)) / mass q a b m
    let B := mass q a b n / mass q a b m
    (A - Q - 1, (Q - 1) * B + 2 * Q - (Q + 1) * A)

def rankNumerator (q a b : ℚ) (n : ℕ) (T : ℂ) : ℂ :=
  let coefficients := rankCoefficients q a b n
  numerator ((q ^ n : ℚ) : ℂ) (coefficients.1 : ℂ) (coefficients.2 : ℂ) T

/-- Geometric seam for the two objects that still require a source construction:
the curve's genus and the normalized Weng numerator of its bundle zeta. -/
structure GeometricSource where
  genus : ∀ {F : FieldOrder}, Curve F → ℕ
  normalizedNumerator : ∀ {F : FieldOrder}, Curve F → ℕ → Polynomial ℂ

def Claim (source : GeometricSource) : Prop :=
  ∀ (F : FieldOrder) (X : Curve F), source.genus X = 2 →
    ∀ n : ℕ, 0 < n →
      ∀ T : ℂ, (source.normalizedNumerator X n).eval T = 0 →
        ‖T‖ = (Real.sqrt ((F.q : ℝ) ^ n))⁻¹

/-- The explicitly undischarged obligations of the conditional all-rank theorem. -/
structure Inputs (source : GeometricSource) : Prop where
  artinIdentification : ∀ (F : FieldOrder) (X : Curve F), source.genus X = 2 →
    Finite (X.points F.base) ∧ Finite (X.points (FiniteField.Extension F.base F.p 2)) ∧
    ∃ a b : ℤ, X.artinA = (a : ℚ) ∧ X.artinB = (b : ℚ) ∧ WeilEnvelope F.q a b
  massNormalization : ∀ (F : FieldOrder) (X : Curve F), source.genus X = 2 →
    ∀ n : ℕ, 2 ≤ n → 0 < mass (F.q : ℚ) X.artinA X.artinB (n - 1)
  numeratorIdentification : ∀ (F : FieldOrder) (X : Curve F), source.genus X = 2 →
    ∀ n : ℕ, 0 < n →
      (2 ≤ n → 0 < mass (F.q : ℚ) X.artinA X.artinB (n - 1)) →
      ∀ T : ℂ, (source.normalizedNumerator X n).eval T =
        rankNumerator (F.q : ℚ) X.artinA X.artinB n T
  lowRanks : ∀ (F : FieldOrder) (X : Curve F), source.genus X = 2 →
    ∀ n : ℕ, 2 ≤ n → n ≤ 3 →
      let c := rankCoefficients (F.q : ℚ) X.artinA X.artinB n
      CircleMargins ((F.q : ℚ) ^ n) c.1 c.2
  uniformEstimate : ∀ (F : FieldOrder) (X : Curve F), source.genus X = 2 →
    ∀ n : ℕ, 13 ≤ n ∨ (64 ≤ F.q ∧ 4 ≤ n) →
      let c := rankCoefficients (F.q : ℚ) X.artinA X.artinB n
      |(c.1 : ℝ)| < Real.sqrt ((F.q : ℝ) ^ n) / 2 ∧
      |(c.2 : ℝ)| < (F.q : ℝ) ^ n / 2
  finiteCertificate : ∀ (F : FieldOrder), F.q < 64 →
    ∀ (a b : ℤ), WeilEnvelope F.q a b →
      ∀ n : ℕ, 4 ≤ n → n ≤ 12 →
        let c := rankCoefficients (F.q : ℚ) (a : ℚ) (b : ℚ) n
        CircleMargins ((F.q : ℚ) ^ n) c.1 c.2

/-- The named inputs imply the circle statement for every prime power
and every positive rank on the genus-two curves of the geometric source. -/
theorem main_of_inputs {source : GeometricSource} (inputs : Inputs source) : Claim source := by
  intro F X hgenus n hn T hT
  obtain ⟨_, _, a, b, ha, hb, hweil⟩ := inputs.artinIdentification F X hgenus
  let c := rankCoefficients (F.q : ℚ) X.artinA X.artinB n
  have hq : 0 < F.q := pow_pos F.prime.pos _
  have hQ : 0 < (F.q : ℚ) ^ n := pow_pos (by exact_mod_cast hq) _
  have hid :=
    inputs.numeratorIdentification F X hgenus n hn (inputs.massNormalization F X hgenus n)
  have hroot := (hid T).symm.trans hT
  change numerator (((F.q : ℚ) ^ n : ℚ) : ℂ) (c.1 : ℂ) (c.2 : ℂ) T = 0 at hroot
  have hfromSigns (hsigns : CircleMargins ((F.q : ℚ) ^ n) c.1 c.2) :
      ‖T‖ = (Real.sqrt ((F.q : ℝ) ^ n))⁻¹ := by
    have hcircle := (rationalCircleMargins_iff_allRootsOnCircle hQ).mp hsigns
    have h := hcircle T (by simpa using hroot)
    simpa using h
  by_cases h1 : n = 1
  · apply hfromSigns
    simpa [c, rankCoefficients, h1, ha, hb] using hweil.2.2.2.2
  by_cases hlow : n ≤ 3
  · exact hfromSigns (inputs.lowRanks F X hgenus n (by omega) hlow)
  by_cases huniform : 13 ≤ n ∨ (64 ≤ F.q ∧ 4 ≤ n)
  · obtain ⟨hsmallA, hsmallB⟩ := inputs.uniformEstimate F X hgenus n huniform
    have hsigns := circleMargins_of_small_coefficients (by positivity) hsmallA hsmallB
    have hcircle := (circleMargins_iff_allRootsOnCircle (by positivity)).mp hsigns
    exact hcircle T (by simpa using hroot)
  · apply hfromSigns
    simpa [c, ha, hb] using
      inputs.finiteCertificate F (by omega) a b hweil n (by omega) (by omega)

end

end WengGenusTwo
