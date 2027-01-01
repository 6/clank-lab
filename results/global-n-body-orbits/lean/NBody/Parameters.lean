import NBody.BinaryStop
import NBody.TripleStop

/-!
# Fixed constants for all stopping scales

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {C : ℝ}

structure Parameters (hm : ∀ i, 0 < m i) (A B C : ℝ) : Prop where
  large : ∀ i j, LargeTriple hm A i j
  size : 50 ≤ A
  energy : 1 ≤ B
  mass : ∀ i j, m i*m j ≤ B
  speed : 0 < C
  bound : ∀ i, 2 * allowance ι B ≤ m i * C^2

theorem parameters_exist (hm : ∀ i, 0 < m i) : ∃ A B C, Parameters hm A B C := by
  obtain ⟨A,hA,hA'⟩ := ((eventually_large_triple hm).and (eventually_ge_atTop 50)).exists
  have hb : ∀ᶠ B : ℝ in atTop, ∀ i j, m i*m j ≤ B := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨B,hB,hB'⟩ := (hb.and (eventually_ge_atTop 1)).exists
  have hc : ∀ᶠ C : ℝ in atTop, ∀ i, 2*allowance ι B / m i ≤ C :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C,hC,hC'⟩ := (hc.and (eventually_ge_atTop 1)).exists
  refine ⟨A,B,C,hA,hA',hB',hB,by linarith,fun i => ?_⟩
  rw [← div_le_iff₀' (hm i)]
  exact (hC i).trans (by nlinarith)

def duration (C v : ℝ) := len v/(C*v)
def enlarged (A v : ℝ) := 2*A*len v + 6*len v

namespace Parameters
variable (h : Parameters hm A B C)
include h

lemma speed_cap (hv : 0 < v) : SpeedCap m (B*v^2) (C*v) := by
  refine ⟨(mul_pos h.speed hv).le,fun i => ?_⟩
  have he := mul_le_mul_of_nonneg_right (h.bound i) (sq_nonneg v)
  unfold allowance at he ⊢
  linarith only [he]

lemma duration_pos (hv : 0 < v) : 0 < duration C v := by
  have hc := h.speed
  have hl := len_pos hv
  unfold duration
  positivity

lemma times_speed (hv : 0 < v) : duration C v * (C*v) = len v :=
  div_mul_cancel₀ _ (mul_pos h.speed hv).ne'

lemma guard (hv : 0 < v) {x y : Config ι} (hs : Safe hm A v x y)
    (hf : Function.Injective x) (he : totalEnergy m x y ≤ B*v^2) :
    Guard hm (len v) (B*v^2) x y := by
  have hl := len_pos hv
  refine hs.guard hl ?_ (le_mul_of_one_le_left (sq_nonneg _) h.energy) ?_ he hf
  · exact mul_le_mul_of_nonneg_right (by linarith [h.size]) hl.le
  · intro i j
    rw [len_rpow hv]
    exact mul_le_mul_of_nonneg_right (h.mass i j) (sq_nonneg v)

end Parameters

def Prepared (hm : ∀ i, 0 < m i) (A B v : ℝ) (x y : Config ι) : Prop :=
  totalEnergy m x y ≤ B*v^2 ∧
  (∀ i j, i ≠ j → -(v^2/2) ≤ binding hm x y i j) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → enlarged A v < diameter x i j k

omit [DecidableEq ι] in
lemma Prepared.start {x y : Config ι} (h : Prepared hm A B v x y) (hv : 0 < v) :
    ∀ p, 0 < gap hm A v x y p := by
  intro p
  cases p with
  | inl p =>
    change 0 < binding hm x y p.val.1 p.val.2 + v^2
    linarith only [h.2.1 _ _ p.property,sq_pos_of_pos hv]
  | inr p =>
    apply sub_pos.mpr
    exact (le_add_of_nonneg_right (by have := len_pos hv; positivity)).trans_lt (h.2.2 _ _ _ p.2.1 p.2.2.1 p.2.2.2)

omit [DecidableEq ι] in
lemma eventually_prepared (hm : ∀ i, 0 < m i) (hB : 1 ≤ B)
    {x : Config ι} (hx : Function.Injective x) (y : Config ι) (A : ℝ) :
    ∀ᶠ v : ℝ in atTop, Prepared hm A B v x y := by
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (totalEnergy m x y)]
      with v hv he
    exact he.trans ((show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hB))
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (-2*binding hm x y i j)]
      with v hv he
    intro _
    nlinarith
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd : 0 < diameter x i j k :=
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne (Ne.symm hij)))).trans_le
        ((le_max_left _ _).trans (le_max_left _ _))
    have hlim : Tendsto (fun v : ℝ => enlarged A v) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < 2/α from div_pos two_pos α_pos)
      simpa [enlarged,len] using (h.const_mul (2*A)).add (h.const_mul 6)
    filter_upwards [hlim.eventually_lt_const hd] with v hv
    exact fun _ _ _ => hv


end NBody
