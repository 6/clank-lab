import NBody.Count
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The three exponents

With `σ = 2/α` the cost of one region at gap `D` is a power of `D` on each side of `1/v`.
Its values at `D = ℓ, 1/v, v` are `v^e₁, v^e₂, v^e₃`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set Filter
open scoped Topology

variable [Setting]

local notation "δ" => Setting.d

/-- The exponents of the paper for `m = N-3` and the current dimension and power. -/
def e₁ (k : ℕ) : ℝ := 2 * sumMin δ k - (2/α - 1) * (2*δ - 1)
def e₂ (k : ℕ) : ℝ := 2 * sumMin δ k - (2/α - 1) * δ - 2*(2/α) + α
def e₃ (k : ℕ) : ℝ := 2 * sumMin δ k - (2/α - 1) * δ - 2*(2/α) - α - 6 + 2 * min (k+1) δ

lemma e₁_mono {k l : ℕ} (h : k ≤ l) : e₁ k ≤ e₁ l := by
  have : (sumMin δ k : ℝ) ≤ sumMin δ l := by exact_mod_cast sumMin_mono _ h
  unfold e₁; linarith

lemma e₂_mono {k l : ℕ} (h : k ≤ l) : e₂ k ≤ e₂ l := by
  have : (sumMin δ k : ℝ) ≤ sumMin δ l := by exact_mod_cast sumMin_mono _ h
  unfold e₂; linarith

lemma e₃_mono {k l : ℕ} (h : k ≤ l) : e₃ k ≤ e₃ l := by
  have h₁ : (sumMin δ k : ℝ) ≤ sumMin δ l := by exact_mod_cast sumMin_mono _ h
  have h₂ : ((min (k+1) δ : ℕ) : ℝ) ≤ (min (l+1) δ : ℕ) := by
    exact_mod_cast min_le_min_right _ (by omega)
  unfold e₃; linarith

/-- The cost of a region: the pair volume, the outer volume and the rate. -/
def cost (k : ℕ) (v D : ℝ) : ℝ :=
  len v ^ ((δ:ℝ) - α*(δ-2)/2) *
    ((v^2) ^ sumMin δ k * min ((D*v) ^ δ) ((D*v) ^ min (k+1) δ)) *
      (len v^2 / v^2 * D ^ (-(α+3)) * v)

/-- A linear function on an interval is at most the larger of its end values. -/
lemma linear_le {a b s lo hi : ℝ} (h₁ : lo ≤ s) (h₂ : s ≤ hi) :
    a + b*s ≤ max (a + b*lo) (a + b*hi) := by
  rcases le_total 0 b with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- **The count.** For `ℓ ≤ D ≤ v` the cost is at most the largest of the three powers. -/
theorem cost_le (k : ℕ) {v D : ℝ} (hv : 1 < v) (h₁ : len v ≤ D) (h₂ : D ≤ v) :
    cost k v D ≤ v ^ max (e₁ k) (max (e₂ k) (e₃ k)) := by
  have hv0 : 0 < v := by linarith
  have ha := α_pos
  have hl := len_pos hv0
  have hD : 0 < D := hl.trans_le h₁
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, D = v^s := ⟨Real.logb v D, (Real.rpow_logb hv0 hv.ne' hD).symm⟩
  have hs₁ : -(2/α) ≤ s := (Real.rpow_le_rpow_left_iff hv).mp h₁
  have hs₂ : s ≤ 1 := (Real.rpow_le_rpow_left_iff hv).mp (h₂.trans_eq (Real.rpow_one v).symm)
  have hDv : v^s * v = v^(s+1) := by rw [Real.rpow_add hv0, Real.rpow_one]
  have hpw (x : ℝ) (n : ℕ) : (v^x)^n = v^(x*n) := by rw [Real.rpow_mul hv0.le, Real.rpow_natCast]
  have hsq : v^2 = v^(2:ℝ) := by norm_num
  have hform (n : ℕ) : len v ^ ((δ:ℝ) - α*(δ-2)/2) * ((v^2) ^ sumMin δ k * (v^s * v)^n) *
      (len v^2 / v^2 * (v^s) ^ (-(α+3)) * v) =
      v ^ ((2 * sumMin δ k - (2/α-1)*δ - 2*(2/α) - 3 + n) + (n-(α+3))*s) := by
    rw [hDv, hpw, hsq, hpw, len, hpw, ← Real.rpow_mul hv0.le, ← Real.rpow_mul hv0.le,
      ← Real.rpow_add hv0, ← Real.rpow_add hv0, ← Real.rpow_sub hv0, ← Real.rpow_add hv0]
    nth_rw 3 [← Real.rpow_one v]
    rw [← Real.rpow_add hv0, ← Real.rpow_add hv0]
    congr 1
    push_cast
    field_simp
    ring
  have hlin (n : ℕ) (lo hi : ℝ) (i₁ : lo ≤ s) (i₂ : s ≤ hi)
      (j₁ : (2 * sumMin δ k - (2/α-1)*δ - 2*(2/α) - 3 + n) + (n-(α+3))*lo ≤
        max (e₁ k) (max (e₂ k) (e₃ k)))
      (j₂ : (2 * sumMin δ k - (2/α-1)*δ - 2*(2/α) - 3 + n) + (n-(α+3))*hi ≤
        max (e₁ k) (max (e₂ k) (e₃ k))) :
      v ^ ((2 * sumMin δ k - (2/α-1)*δ - 2*(2/α) - 3 + n) + (n-(α+3))*s) ≤
        v ^ max (e₁ k) (max (e₂ k) (e₃ k)) :=
    Real.rpow_le_rpow_of_exponent_le hv.le ((linear_le i₁ i₂).trans (max_le j₁ j₂))
  have hmid (n : ℕ) : (2 * sumMin δ k - (2/α-1)*δ - 2*(2/α) - 3 + n) + (n-(α+3))*(-1) = e₂ k := by
    unfold e₂; ring
  have m₂ : e₂ k ≤ max (e₁ k) (max (e₂ k) (e₃ k)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  unfold cost
  rcases le_total s (-1) with h | h
  · refine le_trans ?_ ((hform δ).le.trans (hlin δ _ _ hs₁ h ?_ ((hmid δ).le.trans m₂)))
    · gcongr
      exact min_le_left _ _
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      unfold e₁
      field_simp
      ring
  · refine le_trans ?_ ((hform (min (k+1) δ)).le.trans (hlin _ _ _ h hs₂ ((hmid _).le.trans m₂) ?_))
    · gcongr
      exact min_le_right _ _
    · refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans (le_max_right _ _))
      unfold e₃
      push_cast
      ring

end NBody
