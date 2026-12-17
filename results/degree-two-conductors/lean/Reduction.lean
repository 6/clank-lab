import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith

/-! Conditional reduction for reader review. No claim that Inputs is inhabited. -/
namespace KPR
noncomputable section
open scoped BigOperators ComplexConjugate

structure Data where
  r : ℕ
  Q : ℝ
  lam : Fin r → ℝ
  mu : Fin r → ℂ
  omega : ℂ
  a : ℕ → ℂ
  F : ℂ → ℂ

def Data.gamma (d : Data) (s : ℂ) :=
  (d.Q : ℂ) ^ s * ∏ j, Complex.Gamma (d.lam j * s + d.mu j)

def Data.regular (d : Data) (s : ℂ) : Prop :=
  s ≠ 1 ∧ ∀ j (m : ℕ), d.lam j * s + d.mu j ≠ -(m : ℂ)

def Data.valid (d : Data) (h : ℝ) : Prop :=
  0 < h ∧ 0 < d.Q ∧ (∀ j, 0 < d.lam j ∧ 0 ≤ (d.mu j).re) ∧
  (∑ j, d.lam j) = 1 ∧
  h = 2 * Real.pi * d.Q * ∏ j, d.lam j ^ d.lam j ∧
  ‖d.omega‖ = 1 ∧
  (∃ s : ℂ, 1 < s.re ∧ d.F s ≠ 0) ∧
  (∀ s : ℂ, 1 < s.re →
    HasSum (fun n : ℕ => d.a n / ((n : ℂ) + 1) ^ s) (d.F s)) ∧
  (∃ (m k : ℕ) (C : ℝ) (E : ℂ → ℂ), 0 < C ∧ Differentiable ℂ E ∧
    (∀ s, s ≠ 1 → E s = (s - 1) ^ m * d.F s) ∧
    (∀ s, ‖E s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ k))) ∧
  (∀ s, d.regular s → d.regular (1 - conj s) →
    d.gamma s * d.F s = d.omega * conj (d.gamma (1 - conj s) * d.F (1 - conj s)))

def Occurs (q : ℝ) : Prop := ∃ (h : ℝ) (d : Data), d.valid h ∧ q = h ^ 2

def Allowed (q : ℝ) : Prop :=
  4 ≤ q ∨ ∃ m : ℕ, 3 ≤ m ∧ q = 4 * Real.cos (Real.pi / m) ^ 2

def Claim : Prop :=
  (∀ q, Occurs q ↔ Allowed q) ∧
  Occurs ((3 + Real.sqrt 5) / 2) ∧ ¬ Occurs ((3 - Real.sqrt 5) / 2)

abbrev Phase := Bool → Bool → ℂ
abbrev Pair := Bool → ℂ → ℂ

def side (z : ℂ) : Bool := decide (0 < z.re)
def Safe (B y : ℝ) (z : ℂ) : Prop :=
  1 / B ≤ |z.re| ∧ |z.re| ≤ B ∧ y / B ≤ z.im ∧ z.im ≤ B * y

/-- Cost counts only inversions. A reversed path reuses the original edges. -/
inductive Path (h B y : ℝ) (χ : Phase) :
    Bool → ℂ → Bool → ℂ → ℂ → ℕ → Prop
  | shift (i z) : Path h B y χ i z i (z + h) 1 0
  | swap (i z) : Safe B y z → Path h B y χ i z (!i) (-1/z) (χ i (side z)) 1
  | back {i z j w p n} : Path h B y χ i z j w p n → Path h B y χ j w i z p⁻¹ n
  | join {i z j w k v p q n m} : Path h B y χ i z j w p n →
      Path h B y χ j w k v q m → Path h B y χ i z k v (p*q) (n+m)

def toll (y : ℝ) := y ^ ((3:ℝ)/8)
def gap (y : ℝ) := y ^ ((1:ℝ)/4)
def Near (z w : ℂ) (t : ℝ) := ‖w - (z + (t * z.im : ℝ))‖ ≤ z.im ^ ((3:ℝ)/2)

def Transfer (h : ℝ) (U : Pair) (χ : Phase) : Prop :=
  (∀ i b, ‖χ i b‖ = 1) ∧ (∀ i z, U i (z+h) = U i z) ∧
  ∀ B : ℝ, 1 ≤ B → ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
    ∀ (y : ℝ), 0 < y → y < r → ∀ (i : Bool) (z : ℂ), Safe B y z →
      ‖U i z - χ i (side z) * U (!i) (-1/z)‖ ≤ C * toll y

def Separation (U : Pair) : Prop :=
  ∃ t : ℝ, ∀ r : ℝ, 0 < r → ∃ z : ℂ, 0 < z.im ∧ z.im < r ∧
    ∀ w : ℂ, Near z w t → gap z.im < ‖U false z - U false w‖

def Returns (h : ℝ) : Prop :=
  ∀ (t : ℝ) (χ : Phase), (∀ i b, ‖χ i b‖ = 1) →
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C : ℝ, 0 < C → ∃ r : ℝ, 0 < r ∧
      ∀ z : ℂ, 0 < z.im → z.im < r → ∃ w : ℂ, ∃ n : ℕ,
        Near z w t ∧ Path h B z.im χ false z false w 1 n ∧
        (n : ℝ) * (C * toll z.im) ≤ gap z.im

structure Inputs : Prop where
  analytic : ∀ (h : ℝ) (d : Data), d.valid h →
    ∃ U χ, Transfer h U χ ∧ Separation U
  geometry : ∀ h : ℝ, 0 < h → ¬ Allowed (h^2) → Returns h
  existence : ∀ q, Allowed q → Occurs q
  plus : Allowed ((3 + Real.sqrt 5) / 2)
  minus : ¬ Allowed ((3 - Real.sqrt 5) / 2)

theorem cost {h B y e : ℝ} {U : Pair} {χ : Phase}
    (unit : ∀ i b, ‖χ i b‖ = 1) (per : ∀ i z, U i (z+h) = U i z)
    (step : ∀ (i : Bool) (z : ℂ), Safe B y z →
      ‖U i z - χ i (side z) * U (!i) (-1/z)‖ ≤ e)
    {i z j w p n} (path : Path h B y χ i z j w p n) :
    ‖p‖ = 1 ∧ ‖U i z - p * U j w‖ ≤ (n:ℝ)*e := by
  induction path with
  | shift i z => simp [per]
  | swap i z hz => exact ⟨unit _ _, by simpa using step i z hz⟩
  | @back i z j w p n _ ih =>
    have hp : p ≠ 0 := norm_pos_iff.mp (by rw [ih.1]; norm_num)
    refine ⟨by rw [norm_inv, ih.1, inv_one], ?_⟩
    rw [← one_mul ‖_‖, ← ih.1, ← norm_mul, mul_sub, mul_inv_cancel_left₀ hp,
      norm_sub_rev]
    exact ih.2
  | @join i z j w k v p q n m _ _ a b =>
    refine ⟨by rw [norm_mul, a.1, b.1, one_mul], ?_⟩
    rw [Nat.cast_add, add_mul, mul_assoc]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (p * U j w) _).trans
    apply add_le_add a.2
    rw [← mul_sub, norm_mul, a.1, one_mul]
    exact b.2

theorem main_of_inputs (I : Inputs) : Claim := by
  have iff : ∀ q, Occurs q ↔ Allowed q := by
    intro q
    refine ⟨?_, I.existence q⟩
    rintro ⟨h,d,hd,rfl⟩
    by_contra bad
    obtain ⟨U,χ,⟨unit,per,step⟩,t,sep⟩ := I.analytic h d hd
    obtain ⟨B,hB,ret⟩ := I.geometry h hd.1 bad t χ unit
    obtain ⟨C,r,hC,hr,est⟩ := step B hB
    obtain ⟨s,hs,go⟩ := ret C hC
    obtain ⟨z,hz,hsmall,jump⟩ := sep (min r s) (lt_min hr hs)
    obtain ⟨w,n,near,path,cheap⟩ := go z hz (lt_min_iff.mp hsmall).2
    have bound := (cost unit per (est z.im hz (lt_min_iff.mp hsmall).1) path).2
    rw [one_mul] at bound
    exact (not_lt_of_ge (bound.trans cheap)) (jump w near)
  exact ⟨iff, I.existence _ I.plus, fun h => I.minus ((iff _).mp h)⟩

#print axioms main_of_inputs
end
end KPR
