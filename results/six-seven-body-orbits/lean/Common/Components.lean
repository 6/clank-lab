import Common.Angular

noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 1024

variable [Setting]
local notation "d" => Setting.d

def minor (x p : Space) (i j : Fin d) := x i * p j - x j * p i

def form (A : Fin d → Fin d → ℝ) (u w : Space) :=
  ∑ i, ∑ j, u i * w j * A i j

lemma form_minor (x p u w : Space) : form (minor x p) u w = wedge x p u w := by
  simp only [form,minor,wedge,PiLp.inner_apply, RCLike.inner_apply,conj_trivial,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => u j * x j * (w i * p i))]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma sum_wedge {k : ℕ} (z : Fin k → Space × Space)
    (A : Fin d → Fin d → ℝ) (u w : Space) :
    (∑ l, wedge (z l).1 (z l).2 u w) - form A u w =
    form (fun i j => (∑ l, minor (z l).1 (z l).2 i j) - A i j) u w := by
  simp only [← form_minor, form, mul_sub, Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma form_bound {B : ℝ} {A : Fin d → Fin d → ℝ} (hA : ∀ i j, |A i j| ≤ B)
    (u w : Space) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    |form A u w| ≤ d * (d * B) := by
  have h (v : Space) (hv : ‖v‖ = 1) (i : Fin d) : |v i| ≤ 1 :=
    (PiLp.norm_apply_le v i).trans_eq hv
  have he : (∑ _ : Fin d, ∑ _ : Fin d, B) = d * (d * B) := by simp
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (h u hu i)).trans (h w hw j))).trans (hA i j)

omit [Setting] in
lemma twice_sumMin {D k : ℕ} (hk : k ≤ D) : 2 * sumMin D k = k * (k+1) := by
  induction k with
  | zero => simp [sumMin]
  | succ k ih =>
    unfold sumMin at *
    rw [Finset.sum_range_succ, min_eq_left hk,mul_add,ih (by omega)]
    ring

def window (k : ℕ) (B W : ℝ) (A : Fin d → Fin d → ℝ) :
    Set ((Fin k → Space) × (Fin k → Space)) :=
  {z | ‖z.1‖ ≤ W ∧ ‖z.2‖ ≤ W ∧ ∀ i j, |∑ l, minor (z.1 l) (z.2 l) i j - A i j| ≤ B}

lemma in_spinSet {k : ℕ} {B W : ℝ} {A : Fin d → Fin d → ℝ}
    {z : Fin k → Space × Space} (hz : ((fun i => (z i).1),fun i => (z i).2) ∈ window k B W A) :
    z ∈ spinSet (fun _ => W) W (d*(d*B)) (form A) := by
  refine ⟨fun i => ⟨(norm_le_pi_norm _ i).trans hz.1,(norm_le_pi_norm _ i).trans hz.2.1⟩,
    fun u w hu hw => ?_⟩
  rw [sum_wedge]
  exact form_bound hz.2.2 u w hu hw

theorem volume_window {k : ℕ} (hk : k ≤ d) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 0 < W → ∀ A,
      volume (window k B W A) ≤ ENNReal.ofReal (C * W^(k*(k+1))) := by
  let H : ℝ := d*(d*B)
  have hh : 0 ≤ H := by unfold H; positivity
  have hc := spinConst_nonneg hh d k
  refine ⟨spinConst H d k + 1,by positivity,fun W hw A => ?_⟩
  rw [← (volume_measurePreserving_arrowProdEquivProdArrow Space Space (Fin k)).measure_preimage_equiv]
  have h := volume_spinSet_le hh d k Space finrank_space (fun _ => W) W (form A)
    (fun _ => hw) hw
  rw [prod_const_radii,← sq,← pow_mul,twice_sumMin hk] at h
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
  exact fun z hz => in_spinSet hz

def shortWindow (k : ℕ) (B W U : ℝ) (A : Fin d → Fin d → ℝ) :=
  window (k+1) B W A ∩ {z | ‖z.1 (Fin.last k)‖ ≤ U}

theorem volume_shortWindow {k : ℕ} (hk : k+1 ≤ d) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 0 < W → ∀ U : ℝ, 0 ≤ U → ∀ A,
      volume (shortWindow k B W U A) ≤ ENNReal.ofReal
        (C * W^((k+1)*k) * min ((W*U)^(k+1)) ((W*U)^d)) := by
  obtain ⟨C,hC,h⟩ := angular_volume (by positivity : (0:ℝ) ≤ d*(d*B)) k
  refine ⟨C+1,by positivity,fun W hw U hu A => ?_⟩
  refine ge_of_tendsto (f := fun r : ℝ => ENNReal.ofReal
    ((C+1) * W^((k+1)*k) * min ((W*r)^(k+1)) ((W*r)^d))) (x := 𝓝[>] U)
    (Continuous.continuousWithinAt (by apply ENNReal.continuous_ofReal.comp (f := fun r : ℝ => (C+1) * W^((k+1)*k) * min ((W*r)^(k+1)) ((W*r)^d)); fun_prop)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hur : U ≤ r := le_of_lt hr
  have hr' : 0 < r := lt_of_le_of_lt hu hr
  have hs := h (form A) hw hw hr'
  rw [← sq,← pow_mul,twice_sumMin (by omega : k ≤ d),min_eq_left hk,
    mul_comm k (k+1),mul_comm r W,min_comm,← mul_assoc C] at hs
  rw [← (volume_measurePreserving_arrowProdEquivProdArrow Space Space
    (Fin (k+1))).measure_preimage_equiv]
  refine (measure_mono ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) (by positivity))))
  intro z hz
  obtain ⟨hz',hu'⟩ := hz
  obtain ⟨h₁,h₂⟩ := in_spinSet (z := z) (A := A) (B := B) (W := W) hz'
  refine ⟨fun i => ⟨?_,(h₁ i).2⟩,h₂⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [radii] using (show ‖(z (Fin.last k)).1‖ ≤ U from hu').trans hur
  · simpa [radii] using (h₁ j.castSucc).1

end SixSeven
