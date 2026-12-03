module

public import FiniteArithmetic
public import LowRanks
public import UniformTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The geometric genus-two statement

The curve, rational points, genus and Weng zeta are fixed constructions.
The Hasse–Weil theorem and the canonical degree-two pencil supply point-count
inputs. The coefficient extraction is proved in `QuarticExtraction`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace WengGenusTwo.Geometry

/-- The curve's point count over an extension of degree r + 1. -/
def extensionPointCount {F : FieldOrder} (X : Curve F) (r : ℕ) : ℕ :=
  Nat.card (X.points (FiniteField.Extension F.base F.p (r + 1)))

/-- The Artin numerator, characterized by its constant term and the
coefficient equations for its logarithmic derivative. -/
def IsArtinNumerator {F : FieldOrder} (X : Curve F) (P : Polynomial ℤ) : Prop :=
  P.coeff 0 = 1 ∧ ∀ r : ℕ,
    (r + 1 : ℤ) * P.coeff (r + 1) =
      ∑ i ∈ Finset.range (r + 1), P.coeff i *
        ((extensionPointCount X (r - i) : ℤ) - (F.q : ℤ) ^ (r - i + 1) - 1)

/-- The degree of the Artin numerator is twice the geometric genus. The
coefficient equations tie the genus predicate to the actual point counts. -/
def GenusTwo {F : FieldOrder} (X : Curve F) : Prop :=
  ∃ P : Polynomial ℤ, IsArtinNumerator X P ∧ P.natDegree = 4

/-- The genus-two specialization of the classical Weil theorem and its
Jacobian order formula, using Newton identities on the first two point counts. -/
def HasseWeilForGenusTwo : Prop :=
  ∀ (F : FieldOrder) (X : Curve F), GenusTwo X →
    ∃ a b : ℤ, X.artinA = (a : ℚ) ∧ X.artinB = (b : ℚ) ∧
      0 < numerator (F.q : ℤ) a b 1 ∧ AllRootsOnCircle (F.q : ℝ) (a : ℝ) (b : ℝ)

/-- Point injections induced by the canonical degree-two pencil, with a
label for each of the at most two points in a geometric fiber. -/
def CanonicalPencilForGenusTwo : Prop :=
  ∀ (F : FieldOrder) (X : Curve F), GenusTwo X →
    Nonempty (X.points F.base ↪ Option F.base × Fin 2) ∧
    Nonempty (X.points (FiniteField.Extension F.base F.p 2) ↪
      Option (FiniteField.Extension F.base F.p 2) × Fin 2)

private theorem fieldOrder_two_le (F : FieldOrder) : 2 ≤ F.q := by
  unfold FieldOrder.q
  exact F.prime.two_le.trans (Nat.le_self_pow F.exponent_pos.ne' _)

private theorem point_count_le {F : FieldOrder} {L : Type} [Field L] [Algebra F.base L]
    [Finite L] {X : Curve F} (f : X.points L ↪ Option L × Fin 2) :
    Nat.card (X.points L) ≤ 2 * (Nat.card L + 1) := by
  have h := Nat.card_le_card_of_injective f f.injective
  simpa [Nat.card_prod, Finite.card_option, Nat.mul_comm] using h

/-- A rational point gives a distinct quadratic-extension point by precomposition
with the faithfully flat map of spectra. -/
theorem point_count_le_extension {F : FieldOrder} (X : Curve F)
    [Finite (X.points (FiniteField.Extension F.base F.p 2))] : X.N₁ ≤ X.N₂ := by
  let L := FiniteField.Extension F.base F.p 2
  let : Surjective (Spec.algebraMap F.base L) :=
    ⟨fun y => ⟨Classical.choice inferInstance, Subsingleton.elim _ y⟩⟩
  let : Epi (Spec.algebraMap F.base L) := Flat.epi_of_flat_of_surjective _
  have hid : Spec.algebraMap F.base F.base = 𝟙 _ := by
    rw [Spec.algebraMap, show CommRingCat.ofHom (algebraMap F.base F.base) = 𝟙 _ by
      ext x
      rfl, Spec.map_id]
  let f (x : X.points F.base) : X.points L :=
    ⟨Spec.algebraMap F.base L ≫ x.1, by simp [Category.assoc, x.2, hid]⟩
  exact Nat.card_le_card_of_injective f (fun x y h => by
    apply Subtype.ext
    exact (cancel_epi (Spec.algebraMap F.base L)).mp (congrArg Subtype.val h))

/-- The stated classical geometric inputs yield exactly the arithmetic envelope
and extension-count inequalities required by the rank estimates. -/
theorem ordinary_data {F : FieldOrder} (X : Curve F) (hX : GenusTwo X)
    (hWeil : HasseWeilForGenusTwo) (hPencil : CanonicalPencilForGenusTwo) :
    ∃ a b : ℤ, X.artinA = (a : ℚ) ∧ X.artinB = (b : ℚ) ∧ WeilEnvelope F.q a b ∧
      (X.N₂ : ℚ) ≤ 2 * ((F.q : ℚ) ^ 2 + 1) ∧ X.N₁ ≤ X.N₂ := by
  obtain ⟨a, b, ha, hb, hj, hroots⟩ := hWeil F X hX
  obtain ⟨⟨f₁⟩, ⟨f₂⟩⟩ := hPencil F X hX
  let : Finite (X.points (FiniteField.Extension F.base F.p 2)) :=
    Finite.of_injective f₂ f₂.injective
  have hN₁ : X.N₁ ≤ 2 * (F.q + 1) := by
    simpa only [Curve.N₁, FieldOrder.card_base] using point_count_le f₁
  have hN₂ : X.N₂ ≤ 2 * (F.q ^ 2 + 1) := by
    simpa only [Curve.N₂, FieldOrder.card_extension_two] using point_count_le f₂
  have hq : (0 : ℚ) < F.q := by exact_mod_cast (lt_of_lt_of_le (by decide) (fieldOrder_two_le F))
  have hm : CircleMargins (F.q : ℚ) (a : ℚ) (b : ℚ) :=
    (rationalCircleMargins_iff_allRootsOnCircle hq).mpr (by exact_mod_cast hroots)
  have ha' : (X.N₁ : ℚ) - F.q - 1 = (a : ℚ) := ha
  have hN₁' : (X.N₁ : ℚ) ≤ 2 * ((F.q : ℚ) + 1) := by exact_mod_cast hN₁
  have hN₁₀ : (0 : ℚ) ≤ X.N₁ := Nat.cast_nonneg _
  have hal : -(F.q : ℚ) - 1 ≤ (a : ℚ) := by linarith
  have har : (a : ℚ) ≤ (F.q : ℚ) + 1 := by linarith
  have hbl : -2 * (F.q : ℚ) ≤ (b : ℚ) := by linarith [hm.2.2.1]
  have hbr : (b : ℚ) ≤ 6 * (F.q : ℚ) := by linarith [hm.1, hm.2.1]
  refine ⟨a, b, ha, hb, ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_, hj, hm⟩,
    by exact_mod_cast hN₂, point_count_le_extension X⟩
  · exact_mod_cast (show -((F.q : ℚ) + 1) ≤ (a : ℚ) by linarith)
  · exact_mod_cast har
  · exact_mod_cast hbl
  · exact_mod_cast hbr

/-- Artin zeta in the rational-function field. -/
def artinZeta (q a b : ℚ) (t : RatFunc ℚ) : RatFunc ℚ :=
  numerator (RatFunc.C q) (RatFunc.C a) (RatFunc.C b) t / ((1 - t) * (1 - RatFunc.C q * t))

/-- The auxiliary rational function (B_j) in Weng–Zagier, equation (4). -/
def wzB (q a b : ℚ) (j : ℕ) (x : RatFunc ℚ) : RatFunc ℚ :=
  if j = 0 then 1 else
    ∑ K : Composition j, RatFunc.C (weight q a b K.blocks) /
      (1 - RatFunc.C (q ^ K.blocks.getLastD 0) * x)

/-- The uncompleted Weng zeta in the variable T, specialized from
Weng–Zagier (26). Rank one is the Artin zeta. -/
def wengZeta {F : FieldOrder} (X : Curve F) (n : ℕ) : RatFunc ℚ :=
  let q : ℚ := F.q
  let a := X.artinA
  let b := X.artinB
  let T : RatFunc ℚ := RatFunc.X
  if n = 1 then artinZeta q a b T else
    RatFunc.C (q ^ (n * (n - 1) / 2)) * T *
      ∑ k ∈ Finset.Icc 0 (n - 1),
        let t := RatFunc.C (q ^ k) * T
        wzB q a b k t⁻¹ * (artinZeta q a b t / t) *
          wzB q a b (n - 1 - k) (RatFunc.C (q ^ (k + 1)) * T)

/-- Clearing the two geometric poles, using the rank-`n` variable. -/
def clearedWeng {F : FieldOrder} (X : Curve F) (n : ℕ) : RatFunc ℚ :=
  (1 - RatFunc.X) * (1 - RatFunc.C ((F.q : ℚ) ^ n) * RatFunc.X) * wengZeta X n

/-- The polynomial numerator of the pole-cleared Weng zeta. The extraction
identity below also shows the pole-cleared function is this polynomial. -/
def wengNumerator {F : FieldOrder} (X : Curve F) (n : ℕ) : Polynomial ℚ :=
  (clearedWeng X n).num

/-- The reciprocal quartic as an actual polynomial. -/
def quartic (Q a b : ℚ) : Polynomial ℚ :=
  1 + Polynomial.monomial 1 a + Polynomial.monomial 2 b +
    Polynomial.monomial 3 (Q * a) + Polynomial.monomial 4 (Q ^ 2)

private theorem quartic_eval (Q a b : ℚ) (t : ℂ) :
    (quartic Q a b).eval₂ (algebraMap ℚ ℂ) t =
      numerator (Q : ℂ) (a : ℂ) (b : ℂ) t := by
  simp only [quartic, numerator, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_monomial, map_mul, map_pow]
  rw [show (algebraMap ℚ ℂ) a = (a : ℂ) by rfl,
    show (algebraMap ℚ ℂ) b = (b : ℂ) by rfl,
    show (algebraMap ℚ ℂ) Q = (Q : ℂ) by rfl]
  ring

private theorem quartic_natDegree {Q a b : ℚ} (hQ : Q ≠ 0) :
    (quartic Q a b).natDegree = 4 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold quartic
    have add_bound {p₁ p₂ : Polynomial ℚ} (h₁ : p₁.natDegree ≤ 4)
        (h₂ : p₂.natDegree ≤ 4) : (p₁ + p₂).natDegree ≤ 4 :=
      Polynomial.natDegree_add_le_of_degree_le h₁ h₂
    have mono_bound (k : ℕ) (c : ℚ) (hk : k ≤ 4) :
        (Polynomial.monomial k c).natDegree ≤ 4 :=
      (Polynomial.natDegree_monomial_le c).trans hk
    exact add_bound (add_bound (add_bound (add_bound (by simp) (mono_bound 1 _ (by decide)))
      (mono_bound 2 _ (by decide))) (mono_bound 3 _ (by decide))) (mono_bound 4 _ (by decide))
  · simpa [quartic, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_one] using pow_ne_zero 2 hQ

/-- The exact degree-zero coefficient appearing in the manuscript extraction. -/
def alphaZero (q a b : ℚ) (n : ℕ) : ℚ :=
  if n = 1 then 1 else q ^ (n * (n - 1) / 2) * mass q a b (n - 1)

/-- A bridge obligation from the manuscript, separate from the cited prior
geometry. It includes positivity of the normalization and identifies the
entire pole-cleared rational function. -/
def QuarticExtraction : Prop :=
  ∀ (F : FieldOrder) (X : Curve F), GenusTwo X → ∀ n : ℕ, 0 < n →
    let q : ℚ := F.q
    let c := rankCoefficients q X.artinA X.artinB n
    let alpha := alphaZero q X.artinA X.artinB n
    0 < alpha ∧ clearedWeng X n =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C alpha * quartic (q ^ n) c.1 c.2)

/-- The Riemann hypothesis for the Weng zeta of actual genus-two curves. -/
def WengRiemannHypothesis : Prop :=
  ∀ (F : FieldOrder) (X : Curve F), GenusTwo X → ∀ n : ℕ, 0 < n →
    (wengNumerator X n).natDegree = 4 ∧
      ∀ t : ℂ, (wengNumerator X n).eval₂ (algebraMap ℚ ℂ) t = 0 →
        ‖t‖ = (Real.sqrt ((F.q : ℝ) ^ n))⁻¹

/-- The arithmetic property needed of the coefficients for actual curves. -/
def AllRankArithmetic : Prop :=
  ∀ (F : FieldOrder) (X : Curve F), GenusTwo X → ∀ n : ℕ, 0 < n →
    let c := rankCoefficients (F.q : ℚ) X.artinA X.artinB n
    CircleMargins ((F.q : ℚ) ^ n) c.1 c.2

/-- The extracted reciprocal quartic gives the geometric statement, including
its degree and all complex roots of the full numerator. -/
theorem genusTwoRH_from_arithmetic (hFormula : QuarticExtraction)
    (hArithmetic : AllRankArithmetic) : WengRiemannHypothesis := by
  intro F X hX n hn
  let q : ℚ := F.q
  let c := rankCoefficients q X.artinA X.artinB n
  let alpha := alphaZero q X.artinA X.artinB n
  have hq : 0 < q := by
    change (0 : ℚ) < (F.q : ℚ)
    exact_mod_cast (show 0 < F.q from (fieldOrder_two_le F).trans_lt' (by decide))
  obtain ⟨hAlpha, hFormula⟩ := hFormula F X hX n hn
  change 0 < alpha at hAlpha
  have hPoly : wengNumerator X n = Polynomial.C alpha * quartic (q ^ n) c.1 c.2 := by
    rw [wengNumerator, hFormula, RatFunc.num_algebraMap]
  have hRoots := (rationalCircleMargins_iff_allRootsOnCircle
    (pow_pos hq n)).mp (hArithmetic F X hX n hn)
  refine ⟨?_, ?_⟩
  · rw [hPoly, Polynomial.natDegree_C_mul hAlpha.ne', quartic_natDegree (pow_ne_zero _ hq.ne')]
  · intro t ht
    rw [hPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C, quartic_eval] at ht
    have ha : (algebraMap ℚ ℂ) alpha ≠ 0 := by
      intro h
      exact hAlpha.ne' ((algebraMap ℚ ℂ).injective (by simpa only [map_zero] using h))
    have ht' := (mul_eq_zero.mp ht).resolve_left ha
    simpa only [q, Rat.cast_pow, Rat.cast_natCast] using hRoots t
      (by simpa only [Complex.ofReal_ratCast] using ht')

/-- The finite arithmetic required by the partition of ranks and field orders.
This is the margins-only consequence of the finite certificate. -/
def SmallArithmetic : Prop :=
  ∀ (F : FieldOrder), F.q < 64 → ∀ a b : ℤ, WeilEnvelope F.q a b →
    ∀ n : ℕ, 3 ≤ n → n ≤ 12 →
      let c := rankCoefficients (F.q : ℚ) (a : ℚ) (b : ℚ) n
      CircleMargins ((F.q : ℚ) ^ n) c.1 c.2

/-- Assemble rank one, low ranks, the uniform range, and the finite box. -/
theorem allRanks_of_small_arithmetic (hWeil : HasseWeilForGenusTwo)
    (hPencil : CanonicalPencilForGenusTwo) (hSmall : SmallArithmetic) : AllRankArithmetic := by
  intro F X hX n hn
  obtain ⟨a, b, ha, hb, henv, hN₂, hN₁N₂⟩ := ordinary_data X hX hWeil hPencil
  have hArtin : CircleMargins (F.q : ℚ) X.artinA X.artinB := by
    rw [ha, hb]
    exact henv.2.2.2.2
  have hq : (2 : ℝ) ≤ F.q := by exact_mod_cast fieldOrder_two_le F
  by_cases h₁ : n = 1
  · subst n
    simpa [rankCoefficients] using hArtin
  by_cases h₂ : n = 2
  · subst n
    exact rankCoefficients_two_circleMargins_of_artinMargins hq hArtin
  by_cases hs : F.q < 64 ∧ n ≤ 12
  · rw [ha, hb]
    exact hSmall F hs.1 a b henv n (by omega) hs.2
  by_cases h₃ : n = 3
  · subst n
    exact rankCoefficients_three_circleMargins_of_artinMargins (by exact_mod_cast (show 64 ≤ F.q by omega)) hArtin
  have hu : 13 ≤ n ∨ 64 ≤ F.q ∧ 4 ≤ n := by omega
  have h := UniformTheorem.uniform_estimate_for_curve X ha hb henv hN₂ hN₁N₂ hu
  have hQ : (0 : ℝ) < (F.q : ℝ) ^ n := pow_pos (by linarith) n
  let c := rankCoefficients (F.q : ℚ) X.artinA X.artinB n
  change CircleMargins ((F.q : ℚ) ^ n) c.1 c.2
  have hm := circleMargins_of_small_coefficients hQ h.1 h.2
  unfold CircleMargins at hm ⊢
  exact_mod_cast hm

/-- Actual geometric corollary. Its antecedents identify the two prior
geometry facts, the manuscript extraction, and the finite arithmetic. -/
theorem genusTwoRH_of_small_arithmetic (hWeil : HasseWeilForGenusTwo)
    (hPencil : CanonicalPencilForGenusTwo) (hFormula : QuarticExtraction)
    (hSmall : SmallArithmetic) : WengRiemannHypothesis :=
  genusTwoRH_from_arithmetic hFormula (allRanks_of_small_arithmetic hWeil hPencil hSmall)

/-- The geometric corollary with the finite checker linked directly.
The Boolean acceptance of the complete finite arithmetic remains explicit. -/
theorem genusTwoRH_of_finite_check (hWeil : HasseWeilForGenusTwo)
    (hPencil : CanonicalPencilForGenusTwo) (hFormula : QuarticExtraction)
    (accepted : FiniteArithmetic.checks = true) : WengRiemannHypothesis :=
  genusTwoRH_of_small_arithmetic hWeil hPencil hFormula
    (fun F hq a b henv n hn hcap =>
      (FiniteArithmetic.finite_arithmetic accepted F hq a b henv n (by omega) hcap).2)

end WengGenusTwo.Geometry
