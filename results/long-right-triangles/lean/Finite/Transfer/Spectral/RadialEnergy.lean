import Finite.Transfer.Spectral.Energy
import Interval

/-!
Adapted from the Lean code for *The Euclidean plane is not five-colorable* (reference 8 in the paper) (`OAI/Analysis/PlaneSpectrum/RadialEnergy.lean`) at commit `0364b3e06d1c3b91010358658966a9ae79491f15`
under the Apache License, Version 2.0 (see `Finite/Transfer/THIRD_PARTY_LICENSE-Apache-2.0.txt`).
Modifications: parameterized by `HeightParam` and replaced `cover_mass_positive` using `Graham.Axes.forcing_interval` instead of `NumberFields`/`Selections`.
-/
namespace OAI

noncomputable section
open scoped ComplexConjugate
namespace PlaneFiveColor.Spectral
variable [HeightParam]
omit [HeightParam] in
lemma equal_moduli_quadratic (A B L : ℝ) (hL : L^2 = A*B) (u : Circle) :
    ‖(A : ℂ) - B*(u : ℂ)^2‖ =
      ‖-(L : ℂ) + (A-B : ℝ)*(u : ℂ) + L*(u : ℂ)^2‖ := by
  have hu : (u : ℂ) * conj (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hreal : (u : ℂ).re^2 + (u : ℂ).im^2 = 1 := by
    simpa only [Complex.normSq_apply, sq] using Circle.normSq_coe u
  have hleft : (A : ℂ) - B*(u : ℂ)^2 =
      (u : ℂ) * ((A : ℂ)*conj (u : ℂ) - B*(u : ℂ)) := by
    calc
      _ = A*((u : ℂ)*conj (u : ℂ)) - B*(u : ℂ)^2 := by rw [hu, mul_one]
      _ = _ := by ring
  have hright : -(L : ℂ) + (A-B : ℝ)*(u : ℂ) + L*(u : ℂ)^2 =
      (u : ℂ) * (((A-B : ℝ) : ℂ) + L*((u : ℂ)-conj (u : ℂ))) := by
    calc
      _ = -L*((u : ℂ)*conj (u : ℂ)) + (A-B : ℝ)*(u : ℂ) + L*(u : ℂ)^2 := by rw [hu, mul_one]
      _ = _ := by ring
  rw [hleft, hright, norm_mul, norm_mul, Circle.norm_coe, one_mul, one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.mul_im,
    Complex.add_re, Complex.add_im, zero_mul, sub_zero, zero_add, add_zero]
  nlinarith [mul_self_nonneg (A-B), mul_self_nonneg (A+B),
    congrArg (fun x : ℝ => (A-B)^2*x) hreal,
    congrArg (fun x : ℝ => 4*x*(u : ℂ).im^2) hL]
end PlaneFiveColor.Spectral
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter EuclideanFiveColor
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
namespace PlaneFiveColor.Spectral
variable [HeightParam]
open EuclideanFiveColor.BoundedMeasurable
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable (μ : Measure D) [IsProbabilityMeasure μ] [ErgodicSMul K D μ]
  (q : D → Y) (hq : Measurable q)
  [MulAction K Y] [MeasurableConstSMul K Y]
  (hqcov : ∀ k : K, ∀ᵐ d ∂μ, q (k • d) = k • q d)
  [ErgodicVAdd Rot (D×D) (RelativeProduct.law μ q hq)]

include hq hqcov in
lemma projectedMass_pair_mean [IsProbabilityMeasure (μ.map q)] (M : Amenable.Mean Rot) (a b : E) :
    M.map (Family.energy (μ.map q) (Family.conditional μ q
      (Family.const (G := Rot) (char a) * Family.orbit (scaleHom (G := Rot) 2) (char b)))) =
      projectedMass μ q a * projectedMass μ q b := by
  exact conditional_pair_energy μ q hq (fun g : Rot => hqcov (rotMul g)) M
    (scaleHom (G := Rot) 2) (rot_zsmul_surjective 2 (by decide)) (char a) (char b)

lemma kCoeff_scale_two (g : Rot) : kCoeff (rotMul ((scaleHom (G := Rot) 2) g)) = kCoeff (rotMul g)^2 := by
  change kCoeff ((rotMul g)^2) = _
  simp only [pow_two, kCoeff_mul]
lemma kCoeff_scale_one (g : Rot) : kCoeff (rotMul ((scaleHom (G := Rot) 1) g)) = kCoeff (rotMul g) := by
  change kCoeff (rotMul ((1:ℤ) • g)) = _
  rw [one_zsmul]
lemma char_two_term (a b : E) (g : Rot) :
    (Family.const (G := Rot) (char a) * Family.orbit (scaleHom (G := Rot) 2) (char b)) g =
      char (a + kCoeff (rotMul g)^2*b) := by
  simp only [Family.mul_apply, Family.const_apply, Family.orbit_apply, char_act,
    kCoeff_scale_two, char_add]
lemma char_three_term (a b c : E) (g : Rot) :
    (Family.orbit (scaleHom (G := Rot) 0) (char a) * Family.orbit (scaleHom (G := Rot) 1) (char b) *
      Family.orbit (scaleHom (G := Rot) 2) (char c)) g =
      char (a+kCoeff (rotMul g)*b+kCoeff (rotMul g)^2*c) := by
  simp only [Family.mul_apply, Family.orbit_apply, char_act, kCoeff_scale_one, kCoeff_scale_two,
    char_add]
  congr 2
  change char (kCoeff (rotMul ((0:ℤ) • g))*a) = char a
  simp only [zero_zsmul]
  change char (1*a) = char a
  rw [one_mul]

include hq hqcov in
lemma quadratic_mass_inequality (a b l h k : E)
    (hn : ∀ u : K, ‖((a + kCoeff u^2*b : E) : ℂ)‖ =
      ‖((l+kCoeff u*h+kCoeff u^2*k : E) : ℂ)‖) :
    projectedMass μ q a * projectedMass μ q b ≤ projectedMass μ q h := by
  let : ErgodicVAdd Rot Y (μ.map q) := factor_ergodic μ q hq (fun g : Rot => hqcov (rotMul g))
  let M : Amenable.Mean Rot := MovingMean.toMean (fun _ => 0)
  have he : Family.energy (μ.map q) (Family.conditional μ q
      (Family.const (G := Rot) (char a) * Family.orbit (scaleHom (G := Rot) 2) (char b))) =
      Family.energy (μ.map q) (Family.conditional μ q
        (Family.orbit (scaleHom (G := Rot) 0) (char l) * Family.orbit (scaleHom (G := Rot) 1) (char h) *
          Family.orbit (scaleHom (G := Rot) 2) (char k))) := by
    ext g
    simp only [Family.energy_apply, Family.conditional_apply, char_two_term, char_three_term]
    exact projectedMass_radial μ q hq hqcov (hn (rotMul g))
  rw [← projectedMass_pair_mean μ q hq hqcov M a b, he,
    conditional_integer_triple_energy μ q hq (fun g : Rot => hqcov (rotMul g)) rot_zsmul_surjective]
  calc
    _ ≤ M.map (BoundedContinuousFunction.const Rot (projectedMass μ q h)) := by
      apply M.mono
      intro g
      simp only [Family.energy_apply, Family.mul_apply, Family.orbit_apply,
        BoundedContinuousFunction.const_apply]
      have h1 := l2_mul_norm_le (μ.map q)
        (act (scaleHom (G := Rot) 0 g) (conditional μ q (char l)) * act (scaleHom (G := Rot) 1 g) (conditional μ q (char h)))
        (act (scaleHom (G := Rot) 2 g) (conditional μ q (char k)))
        (fun y => projected_char_bound μ q k ((scaleHom (G := Rot) 2 g) +ᵥ y))
      have h2 := l2_norm_mul_le (μ.map q)
        (act (scaleHom (G := Rot) 0 g) (conditional μ q (char l))) (act (scaleHom (G := Rot) 1 g) (conditional μ q (char h)))
        (fun y => projected_char_bound μ q l ((scaleHom (G := Rot) 0 g) +ᵥ y))
      simp only [one_mul, l2_act, LinearIsometryEquiv.norm_map] at h1 h2
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = _ := M.map_const _
end PlaneFiveColor.Spectral
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter EuclideanFiveColor
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
namespace PlaneFiveColor.Spectral
variable [HeightParam]
open EuclideanFiveColor.BoundedMeasurable

def sqrtF (a : F) : F := ⟨Real.sqrt a, (Graham.Height.closed HeightParam.val).root a.property⟩
lemma sqrtF_sq (a : F) (ha : 0 ≤ a) : sqrtF a ^ 2 = a := by
  apply Subtype.ext
  exact Real.sq_sqrt ha
lemma norm_ofF (a : F) : ‖((ofF a : E) : ℂ)‖ = |(a : ℝ)| := by
  change ‖((a : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs]

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable (μ : Measure D) [IsProbabilityMeasure μ] [ErgodicSMul K D μ]
  (q : D → Y) (hq : Measurable q)
  [MulAction K Y] [MeasurableConstSMul K Y]
  (hqcov : ∀ k : K, ∀ᵐ d ∂μ, q (k • d) = k • q d)
  [ErgodicVAdd Rot (D×D) (RelativeProduct.law μ q hq)]
def massReal (a : F) : ℝ := projectedMass μ q (ofF a)
include hq hqcov in
omit [StandardBorelSpace Y] [Nonempty Y] [ErgodicVAdd Rot (D×D) (RelativeProduct.law μ q hq)] in
lemma projectedMass_neg (a : E) : projectedMass μ q (-a) = projectedMass μ q a := by
  apply projectedMass_radial μ q hq hqcov
  exact norm_neg (a : ℂ)
include hq hqcov in
omit [StandardBorelSpace Y] [Nonempty Y] [ErgodicVAdd Rot (D×D) (RelativeProduct.law μ q hq)] in
lemma massReal_abs (a : F) : massReal μ q |a| = massReal μ q a := by
  apply projectedMass_radial μ q hq hqcov
  rw [norm_ofF, norm_ofF]
  change abs (abs (a : ℝ)) = abs (a : ℝ)
  exact abs_abs _
include hq hqcov in
lemma massReal_difference (A B : F) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    massReal μ q A * massReal μ q B ≤ massReal μ q |A-B| := by
  let l := sqrtF (A*B)
  have hl : (l : ℝ)^2 = (A : ℝ)*(B : ℝ) := by
    exact congrArg (fun x : F => (x : ℝ)) (sqrtF_sq (A*B) (mul_nonneg hA hB))
  have he := quadratic_mass_inequality μ q hq hqcov (ofF A) (-ofF B) (-ofF l) (ofF (A-B)) (ofF l) (fun u => by
    have hh := equal_moduli_quadratic (A : ℝ) (B : ℝ) (l : ℝ) hl u.val
    convert hh using 1 <;> congr 1 <;> simp only [map_sub, ofF, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, kCoeff] <;> push_cast <;> ring)
  rw [projectedMass_neg μ q hq hqcov] at he
  rw [massReal_abs μ q hq hqcov]
  exact he
end PlaneFiveColor.Spectral
end

noncomputable section
namespace PlaneFiveColor.Spectral
variable [HeightParam]
open EuclideanFiveColor

/-- Arithmetic propagation over any height field `Graham.Height.plane H`,
proved directly from `Graham.Axes.forcing_interval` without `NumberFields`/`Selections`. -/
lemma cover_mass_positive (m : F → ℝ) (hm0 : m 0 = 1)
    (hd : ∀ a b : F, 0 ≤ a → 0 ≤ b → m a*m b ≤ m |a-b|)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (r : F) (hr : 0 < r) (Q : Finset E) (hQ : ∀ q ∈ Q, ‖(q:ℂ)‖ = 1)
    (hcover : ∀ v : E, ‖(v:ℂ)‖ = 1 → ∃ q ∈ Q, c ≤ m |2*r*reF (q*v)|) :
    ∃ δ : F, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ s : F, 0 < s → s < δ → ε ≤ m s := by
  classical
  have hQne : Q.Nonempty := by
    obtain ⟨q, hq, _⟩ := hcover 1 (by simp)
    exact ⟨q, hq⟩
  have : Nonempty Q := hQne.to_subtype
  let P : ℝ → ℕ → Prop := fun x k => ∃ y : F, (y : ℝ) = x ∧ 0 ≤ y ∧ c ^ k ≤ m y
  have hmono : ∀ {x i j}, P x i → i ≤ j → P x j := by
    rintro x i j ⟨y, rfl, hy0, hy⟩ hij
    exact ⟨y, rfl, hy0, (pow_le_pow_of_le_one hc0.le hc1 hij).trans hy⟩
  have hzero : P 0 0 := ⟨0, rfl, le_rfl, by rw [pow_zero, hm0]⟩
  have hsub : ∀ {a b i j}, b ≤ a → P a i → P b j → P (a - b) (i + j) := by
    rintro a b i j hba ⟨ya, rfl, hya0, hya⟩ ⟨yb, rfl, hyb0, hyb⟩
    have hnn : 0 ≤ ya - yb := sub_nonneg.mpr hba
    refine ⟨ya - yb, rfl, hnn, ?_⟩
    have hdiff := hd ya yb hya0 hyb0
    rw [abs_of_nonneg hnn] at hdiff
    rw [pow_add]
    exact (mul_le_mul hya hyb (pow_nonneg hc0.le _) ((pow_nonneg hc0.le _).trans hya)).trans hdiff
  have hcov' : ∀ v : ℂ, Graham.Axes.UnitIn E v →
      ∃ j : Q, P (2 * (r : ℝ) * |((j.val : ℂ) * v).re|) 1 := by
    intro v ⟨hvE, hvn⟩
    obtain ⟨q, hq, hgood⟩ := hcover ⟨v, hvE⟩ hvn
    refine ⟨⟨q, hq⟩, |2 * r * reF (q * ⟨v, hvE⟩)|, ?_, abs_nonneg _, by simpa using hgood⟩
    change |(2 : ℝ) * (r : ℝ) * ((q : ℂ) * v).re| = 2 * (r : ℝ) * |((q : ℂ) * v).re|
    rw [abs_mul, abs_of_pos (mul_pos (zero_lt_two : (0 : ℝ) < 2) (show (0 : ℝ) < (r : ℝ) from hr))]
  obtain ⟨ε₀, M, hε₀, hint⟩ := Graham.Axes.forcing_interval
    (Graham.Height.closed HeightParam.val)
    (fun j : Q => (j.val : ℂ))
    (fun j => ⟨j.val.property, hQ j.val j.property⟩)
    (r : ℝ) hr r.property P hmono hzero hsub hcov'
  obtain ⟨δq, hδq0, hδq1⟩ := exists_rat_btwn hε₀
  let δ : F := (δq : F)
  have hδ0 : (0 : F) < δ := by
    change (0 : ℝ) < (δq : ℝ)
    exact_mod_cast hδq0
  refine ⟨δ, hδ0, c ^ (4 * M), pow_pos hc0 _, pow_le_one₀ hc0.le hc1, ?_⟩
  intro s hs0 hsδ
  have hlt : (s : ℝ) < ε₀ := (show (s : ℝ) < (δq : ℝ) from hsδ).trans hδq1
  obtain ⟨y, hy_eq, _, hy⟩ := hint (s : ℝ) s.property hs0.le hlt
  have hys : y = s := Subtype.ext hy_eq
  rwa [← hys]
end PlaneFiveColor.Spectral
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter EuclideanFiveColor
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
namespace PlaneFiveColor.Spectral
variable [HeightParam]
open EuclideanFiveColor.BoundedMeasurable
lemma kCoeff_scale_neg_one (g : Rot) :
    ((kCoeff (rotMul (scaleHom (G := Rot) (-1) g)) : E) : ℂ) = conj ((kCoeff (rotMul g) : E) : ℂ) := by
  change ((rotMul ((-1:ℤ) • g)).val : ℂ) = _
  rw [neg_one_zsmul]
  exact Circle.coe_inv_eq_conj _
lemma char_symmetric (r : F) (g : Rot) :
    (Family.orbit (scaleHom (G := Rot) 1) (char (ofF r)) *
      Family.orbit (scaleHom (G := Rot) (-1)) (char (ofF r))) g =
      char (ofF (2*r*reF (kCoeff (rotMul g)))) := by
  simp only [Family.mul_apply, Family.orbit_apply, char_act, kCoeff_scale_one, ← char_add]
  congr 1
  apply Subtype.ext
  change ((kCoeff (rotMul g) : E) : ℂ)*(r : ℝ) +
    ((kCoeff (rotMul (scaleHom (G := Rot) (-1) g)) : E) : ℂ)*(r : ℝ) =
    ((2*r*reF (kCoeff (rotMul g)) : F) : ℝ)
  rw [kCoeff_scale_neg_one]
  push_cast
  change _ = 2*(r : ℝ)*(((kCoeff (rotMul g) : E) : ℂ).re : ℂ)
  apply Complex.ext <;> simp
  ring

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable (μ : Measure D) [IsProbabilityMeasure μ] [ErgodicSMul K D μ]
  (q : D → Y) (hq : Measurable q)
  [MulAction K Y] [MeasurableConstSMul K Y]
  (hqcov : ∀ k : K, ∀ᵐ d ∂μ, q (k • d) = k • q d)
  [ErgodicVAdd Rot (D×D) (RelativeProduct.law μ q hq)]
def radiusFamily (r : F) : Rot →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => massReal μ q (2*r*reF (kCoeff (rotMul g)))) continuous_of_discreteTopology 1
    (fun g => by
      rw [Real.norm_eq_abs]
      change |projectedMass μ q (ofF _)| ≤ 1
      rw [abs_of_nonneg (projectedMass_nonneg _ _ _)]
      exact projectedMass_le_one μ q hq _)
omit [StandardBorelSpace Y] [Nonempty Y] [ErgodicSMul K D μ]
  [MulAction K Y] [MeasurableConstSMul K Y]
  [ErgodicVAdd Rot (D×D) (RelativeProduct.law μ q hq)] in
@[simp] lemma radiusFamily_apply (r : F) (g : Rot) :
    radiusFamily μ q hq r g = massReal μ q (2*r*reF (kCoeff (rotMul g))) := rfl
include hq hqcov in
lemma radiusFamily_mean (r : F) (M : Amenable.Mean Rot) :
    M.map (radiusFamily μ q hq r) = massReal μ q r ^2 := by
  have he : radiusFamily μ q hq r = Family.energy (μ.map q) (Family.conditional μ q
      (Family.orbit (scaleHom (G := Rot) 1) (char (ofF r)) *
        Family.orbit (scaleHom (G := Rot) (-1)) (char (ofF r)))) := by
    ext g
    simp only [radiusFamily_apply, Family.energy_apply, Family.conditional_apply, char_symmetric]
    rfl
  rw [he, conditional_integer_pair_energy μ q hq (fun g : Rot => hqcov (rotMul g))
    rot_zsmul_surjective M (by decide : (1:ℤ) ≠ -1)]
  exact (pow_two _).symm
include hq hqcov in
lemma radius_syndetic (r : F) (c : ℝ) (hc : c < massReal μ q r ^2) :
    ∃ S : Finset Rot, ∀ v : Rot, ∃ s ∈ S,
      c < massReal μ q (2*r*reF (kCoeff (rotMul (v+s)))) := by
  apply MovingMean.syndetic_of_all_means (radiusFamily μ q hq r) c
  intro M
  rwa [radiusFamily_mean μ q hq hqcov r M]
end PlaneFiveColor.Spectral
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter EuclideanFiveColor
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
namespace PlaneFiveColor.Spectral
variable [HeightParam]
open EuclideanFiveColor.BoundedMeasurable
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable (μ : Measure D) [IsProbabilityMeasure μ] [ErgodicSMul K D μ]
  (q : D → Y) (hq : Measurable q)
  [MulAction K Y] [MeasurableConstSMul K Y]
  (hqcov : ∀ k : K, ∀ᵐ d ∂μ, q (k • d) = k • q d)
  [ErgodicVAdd Rot (D×D) (RelativeProduct.law μ q hq)]

include hq hqcov in
lemma radial_positive_near_zero (r : F) (hr : 0 < r) (hm : massReal μ q r ≠ 0) :
    ∃ δ : F, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ s : F, 0 < s → s < δ → ε ≤ massReal μ q s := by
  classical
  let c := massReal μ q r ^2/2
  have hp : 0 < massReal μ q r := lt_of_le_of_ne (projectedMass_nonneg μ q _) (Ne.symm hm)
  have hc : 0 < c := div_pos (sq_pos_of_pos hp) (by norm_num)
  have hc1 : c ≤ 1 := by
    have h := projectedMass_le_one μ q hq (ofF r)
    change massReal μ q r ≤ 1 at h
    dsimp [c]; nlinarith
  obtain ⟨S,hS⟩ := radius_syndetic μ q hq hqcov r c (by dsimp [c]; nlinarith)
  let Q := S.image (fun s => kCoeff (rotMul s))
  apply cover_mass_positive (massReal μ q) (projectedMass_zero μ q hq)
    (massReal_difference μ q hq hqcov) c hc hc1 r hr Q
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    exact Circle.norm_coe _
  · intro v hv
    let u : K := ⟨⟨(v:ℂ),mem_sphere_zero_iff_norm.mpr hv⟩,v.property⟩
    obtain ⟨s,hs,hsg⟩ := hS (mulRot u)
    refine ⟨kCoeff (rotMul s),Finset.mem_image.mpr ⟨s,hs,rfl⟩,?_⟩
    rw [massReal_abs μ q hq hqcov]
    have he : kCoeff (rotMul (mulRot u+s)) = kCoeff (rotMul s)*v := by
      change kCoeff (u*rotMul s) = _
      rw [kCoeff_mul,mul_comm]
      rfl
    rw [he] at hsg
    exact hsg.le

include hq hqcov in
lemma massReal_vanish (hw : IsWild (DifferenceFourier.differenceLaw (μ.map q) (condDistrib id q μ)))
    (r : F) (hr : 0 < r) : massReal μ q r = 0 := by
  by_contra hn
  obtain ⟨δ,hδ,ε,hε,hε1,hpos⟩ := radial_positive_near_zero μ q hq hqcov r hr hn
  let ν := DifferenceFourier.differenceLaw (μ.map q) (condDistrib id q μ)
  have he (t : F) : lineFourier ν 1 t = (massReal μ q t : ℂ) := by
    simpa only [ν,massReal,lineFourier_eq,one_mul] using differenceFourier_projectedMass μ q hq (ofF t)
  obtain ⟨t,ht,htδ,htε⟩ := exists_small_wild_parameter ({()} : Finset Unit) (by simp)
    ν hw (fun _ => (1:E)) (fun _ => one_ne_zero)
    (fun i t => by rw [he,Complex.ofReal_re]; exact projectedMass_nonneg μ q _)
    (show 0 < (δ:ℝ) from hδ) hε hε1
  have htest : massReal μ q t < ε := by
    have hh := htε () (by simp)
    rwa [he,Complex.ofReal_re] at hh
  have hgood := hpos |t| (abs_pos.mpr ht) (by exact_mod_cast htδ)
  rw [massReal_abs μ q hq hqcov] at hgood
  exact (not_lt_of_ge hgood) htest
end PlaneFiveColor.Spectral
end

end OAI
