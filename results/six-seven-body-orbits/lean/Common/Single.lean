import Common.MergedVolume

/-! Angular restriction for a marked position and conjugate momentum.
The translated window on all columns may have an arbitrary center. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

def edgeSet (U P R : ℝ) : Set (Space × Space) :=
  {z | ‖z.1‖ ≤ U ∧ ‖z.2‖ ≤ P ∧
    ∀ x y : Space, ‖x‖ = 1 → ‖y‖ = 1 → |wedge z.1 z.2 x y| ≤ R}

lemma edge_closed (U P R : ℝ) : IsClosed (edgeSet U P R) := by
  simp only [edgeSet, wedge, ofPred_and, ofPred_forall]
  apply (isClosed_le (by fun_prop) continuous_const).inter
  apply (isClosed_le (by fun_prop) continuous_const).inter
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

omit [Setting] in
lemma spin_one (n : ℕ) (R : ℝ) :
    spinConst R n 1 = spinConst 1 n 1 * R^(n-1) := by
  cases n with
  | zero => simp [spinConst]
  | succ n =>
    rw [spinConst,spinConst, mul_pow, Nat.succ_sub_one]
    have he : spinConst R n 0 = spinConst 1 n 0 := by cases n <;> simp [spinConst]
    rw [he]
    ring

lemma edge_volume {U P R : ℝ} (hu : 0 < U) (hp : 0 < P) (hr : 0 ≤ R) :
    volume (edgeSet U P R) ≤ ENNReal.ofReal (spinConst 1 d 1 * R^(d-1) * (U*P)) := by
  have hd : 1 ≤ d := by have := Setting.two_le; omega
  rw [← (volume_preserving_funUnique (Fin 1) (Space × Space)).measure_preimage_equiv]
  have h := volume_spinSet_le hr d 1 Space finrank_space (fun _ => U) P 0 (fun _ => hu) hp
  rw [spin_one, Fin.prod_univ_one,Fin.val_zero,Nat.zero_add,min_eq_left hd,pow_one] at h
  refine (measure_mono fun z hz => ?_).trans h
  change z default ∈ edgeSet U P R at hz
  refine ⟨fun i => ?_, fun u w hu hw => ?_⟩
  · rw [Subsingleton.elim i default]
    exact ⟨hz.1,hz.2.1⟩
  · simpa [Fin.sum_univ_one] using hz.2.2 u w hu hw

def edgeWindow (k : ℕ) (B W U P R : ℝ) (A : Fin d → Fin d → ℝ) :=
  window (k+1) B W A ∩ {z | (z.1 (Fin.last k),z.2 (Fin.last k)) ∈ edgeSet U P R}

theorem volume_edgeWindow (hk : k ≤ d) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U P R : ℝ, 0 < W → 0 < U → 0 < P → 0 ≤ R → ∀ A,
      volume (edgeWindow k B W U P R A) ≤
        ENNReal.ofReal (C * W^((k+1)*k) * P * U * R^(d-1)) := by
  let H : ℝ := d*(d*B)
  have hh : 0 ≤ H := by unfold H; positivity
  have hc := spinConst_nonneg hh d k
  have hc' := spinConst_nonneg (by norm_num : (0:ℝ) ≤ 1) d 1
  refine ⟨spinConst H d k * spinConst 1 d 1,by positivity,fun W U P R hw hu hp hr A => ?_⟩
  rw [← (volume_measurePreserving_arrowProdEquivProdArrow Space Space (Fin (k+1))).measure_preimage_equiv]
  have h := restrict_last (U := W) hh k (form A) hw hw (edge_closed U P R).measurableSet
  refine (measure_mono ?_).trans (h.trans ((mul_le_mul_of_nonneg_left (edge_volume hu hp hr)
    (bot_le)).trans_eq ?_))
  · rintro z ⟨hz,he⟩
    refine ⟨?_,he⟩
    have h' := in_spinSet (z := z) hz
    refine ⟨fun i => ?_,h'.2⟩
    have heq : radii k W W i = W := by
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [radii]
    rw [heq]
    exact h'.1 i
  · rw [← ENNReal.ofReal_mul (by positivity),← sq,← pow_mul,twice_sumMin hk,
      Nat.mul_comm k (k+1)]
    congr 1
    ring

end SixSeven
