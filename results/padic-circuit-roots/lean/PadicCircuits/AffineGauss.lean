import PadicCircuits.DerivativeGauss
import Mathlib.NumberTheory.Padics.Complex

/-! Integral affine pieces of the rational Gauss valuation between critical radii. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace LocalFewnomial.Gauss

private theorem factor_weights {F : Type*} [NormedField F] (z : Multiset F)
    (r r₀ : ℝ≥0) (hr₀ : 0 < r₀)
    (h : ∀ a ∈ z, ‖a‖₊ ≤ r ↔ ‖a‖₊ ≤ r₀) :
    (z.map (fun a => max r ‖a‖₊)).prod =
      (z.map (fun a => max r₀ ‖a‖₊)).prod *
        (r / r₀) ^ (z.filter fun a => ‖a‖₊ ≤ r₀).card := by
  classical
  induction z using Multiset.induction_on with
  | empty => simp
  | cons a z ih =>
    have ha := h a (Multiset.mem_cons_self a z)
    have hz := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    by_cases ha₀ : ‖a‖₊ ≤ r₀
    · have har := ha.mpr ha₀
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons_of_pos (p := fun x : F => ‖x‖₊ ≤ r₀) z ha₀,
        Multiset.card_cons, max_eq_left har, max_eq_left ha₀, hz, pow_succ]
      have hscale : r₀ * (r / r₀) = r := by field_simp
      nth_rw 1 [← hscale]
      ac_rfl
    · have har := mt ha.mp ha₀
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons_of_neg (p := fun x : F => ‖x‖₊ ≤ r₀) z ha₀,
        max_eq_right (le_of_not_ge har), max_eq_right (le_of_not_ge ha₀), hz]
      ring

/-- On any set of radii where the same factors meet the closed disk,
the change in polynomial Gauss norm is their number counted with multiplicity. -/
theorem polyVal_change_radius {K F : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField F] [IsUltrametricDist F] (f : K →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (P : K[X]) (hs : (P.map f).roots.card = (P.map f).natDegree)
    (r r₀ : ℝ≥0) (hr : 0 < r) (hr₀ : 0 < r₀)
    (h : ∀ a ∈ (P.map f).roots, ‖a‖₊ ≤ r ↔ ‖a‖₊ ≤ r₀) :
    polyVal (r : ℝ) (NNReal.coe_pos.mpr hr) P =
      polyVal (r₀ : ℝ) (NNReal.coe_pos.mpr hr₀) P *
        (r / r₀) ^ ((P.map f).roots.filter fun a => ‖a‖₊ ≤ r₀).card := by
  rw [← polyVal_map f hf P (r : ℝ) _, ← polyVal_map f hf P (r₀ : ℝ) _,
    polyVal_roots (P.map f) hs r hr, polyVal_roots (P.map f) hs r₀ hr₀,
    factor_weights _ r r₀ hr₀ h, mul_assoc]

variable {p : ℕ} [Fact p.Prime]

/-- At a rational radius a nonzero polynomial over the base field has a Gauss
valuation in the same integer value group. -/
theorem polyVal_integral (P : ℚ_[p][X]) (hP : P ≠ 0) (w : ℚ_[p]) (hw : w ≠ 0) :
    ∃ t : ℤ, (polyVal ‖w‖ (norm_pos_iff.mpr hw) P : ℝ) = (p : ℝ) ^ (-t) := by
  obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm (NormedField.toAbsoluteValue ℚ_[p]) ‖w‖
  have hn := (P.gaussNorm_eq_zero_iff (NormedField.toAbsoluteValue ℚ_[p])
    (fun a ha => norm_eq_zero.mp ha) (norm_pos_iff.mpr hw)).not.mpr hP
  have hi₀ : P.coeff i ≠ 0 := by
    intro h
    exact hn (by simpa [h] using hi)
  refine ⟨(P.coeff i).valuation + w.valuation * (i : ℤ), ?_⟩
  change P.gaussNorm (NormedField.toAbsoluteValue ℚ_[p]) ‖w‖ = _
  rw [hi, NormedField.toAbsoluteValue_apply, Padic.norm_eq_zpow_neg_valuation hi₀,
    Padic.norm_eq_zpow_neg_valuation hw]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [neg_add, zpow_add₀ hp, ← neg_mul, zpow_mul, zpow_natCast]

/-- The critical radii are taken in the algebraic closure, even when the parameter
and coefficients belong to the base field. -/
def closureRoots (P : ℚ_[p][X]) : Multiset (PadicAlgCl p) :=
  (P.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots

theorem polyVal_on_piece (P : ℚ_[p][X]) (w₀ : ℚ_[p]) (hw₀ : w₀ ≠ 0)
    (b : ℤ) (hb : (polyVal ‖w₀‖ (norm_pos_iff.mpr hw₀) P : ℝ) = (p : ℝ) ^ (-b))
    (w : ℚ_[p]) (hw : w ≠ 0)
    (h : ∀ a ∈ closureRoots P, ‖a‖₊ ≤ ‖w‖₊ ↔ ‖a‖₊ ≤ ‖w₀‖₊) :
    (polyVal ‖w‖ (norm_pos_iff.mpr hw) P : ℝ) =
      (p : ℝ) ^ (-(b + (((closureRoots P).filter fun a => ‖a‖₊ ≤ ‖w₀‖₊).card : ℤ) *
        (w.valuation - w₀.valuation))) := by
  have changeNorm := polyVal_change_radius (algebraMap ℚ_[p] (PadicAlgCl p))
    (PadicAlgCl.norm_extends p) P IsAlgClosed.card_roots_eq_natDegree
    ‖w‖₊ ‖w₀‖₊ (nnnorm_pos.mpr hw) (nnnorm_pos.mpr hw₀) h
  have hc := congrArg (fun x : ℝ≥0 => (x : ℝ)) changeNorm
  let N := ((closureRoots P).filter fun a => ‖a‖₊ ≤ ‖w₀‖₊).card
  change (polyVal ‖w‖ _ P : ℝ) = (polyVal ‖w₀‖ _ P : ℝ) * (‖w‖ / ‖w₀‖) ^ N at hc
  change _ = (p : ℝ) ^ (-(b + (N : ℤ) * (w.valuation - w₀.valuation)))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [hc, hb, Padic.norm_eq_zpow_neg_valuation hw, Padic.norm_eq_zpow_neg_valuation hw₀,
    ← zpow_sub₀ hp, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp]
  congr 1
  ring

/-- A single pair of integer slope and intercept works for every rational
radius that contains the same numerator and denominator roots as the anchor. -/
theorem ratVal_affine_on_piece (P Q : ℚ_[p][X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (w₀ : ℚ_[p]) (hw₀ : w₀ ≠ 0) :
    ∃ q c : ℤ, ∀ (w : ℚ_[p]) (hw : w ≠ 0),
      (∀ a ∈ closureRoots P, ‖a‖₊ ≤ ‖w‖₊ ↔ ‖a‖₊ ≤ ‖w₀‖₊) →
      (∀ a ∈ closureRoots Q, ‖a‖₊ ≤ ‖w‖₊ ↔ ‖a‖₊ ≤ ‖w₀‖₊) →
      (ratVal ‖w‖ (norm_pos_iff.mpr hw)
        (RatFunc.X * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P /
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) Q) : ℝ) =
        (p : ℝ) ^ (-(q * w.valuation + c)) := by
  obtain ⟨bP, hbP⟩ := polyVal_integral P hP w₀ hw₀
  obtain ⟨bQ, hbQ⟩ := polyVal_integral Q hQ w₀ hw₀
  let N (T : ℚ_[p][X]) : ℤ := ((closureRoots T).filter fun a => ‖a‖₊ ≤ ‖w₀‖₊).card
  refine ⟨1 + N P - N Q, bP - bQ - (N P - N Q) * w₀.valuation, ?_⟩
  intro w hw hPw hQw
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [map_div₀, map_mul, ratVal_X, ratVal_poly, NNReal.coe_div]
  change ‖w‖ * (polyVal ‖w‖ (norm_pos_iff.mpr hw) P : ℝ) /
    (polyVal ‖w‖ (norm_pos_iff.mpr hw) Q : ℝ) = _
  rw [polyVal_on_piece P w₀ hw₀ bP hbP w hw hPw, polyVal_on_piece Q w₀ hw₀ bQ hbQ w hw hQw,
    Padic.norm_eq_zpow_neg_valuation hw, ← zpow_add₀ hp, ← zpow_sub₀ hp]
  dsimp only [N]
  congr 1
  ring

end LocalFewnomial.Gauss

namespace LocalFewnomial

open Gauss

/-- A flat annulus whose rational derivative has no change of enclosed factors
has a bounded number of occupied depths. Its affine slope and intercept are
supplied by the numerator and denominator over the base field. -/
theorem segment_depth_card_of_root_flags {p m : ℕ} [Fact p.Prime] (hp : 2 < p)
    (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty)
    (C : ℚ_[p]) (s : Finset ℤ) (P Q : ℚ_[p][X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hD : annularLogDerivative v e =
      RatFunc.X * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P / algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) Q)
    (w₀ : ℚ_[p]) (hw₀ : w₀ ≠ 0)
    (hstable : ∀ (w : ℚ_[p]), w ≠ 0 → w.valuation ∈ s →
      (∀ a ∈ closureRoots P, ‖a‖₊ ≤ ‖w‖₊ ↔ ‖a‖₊ ≤ ‖w₀‖₊) ∧
      (∀ a ∈ closureRoots Q, ‖a‖₊ ≤ ‖w‖₊ ↔ ‖a‖₊ ≤ ‖w₀‖₊))
    (hroots : ∀ t ∈ s, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      (∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖) ∧
      C * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1) :
    s.card ≤ 2 * (Nat.log p (2 * m) + 1) + 2 := by
  obtain ⟨q, c, h⟩ := ratVal_affine_on_piece P Q hP hQ w₀ hw₀
  apply derivative_segment_depth_card hp v e hne C s q c _ hroots
  intro w hw ht
  obtain ⟨h₁, h₂⟩ := hstable w hw ht
  simpa only [hD] using h w hw h₁ h₂

end LocalFewnomial
