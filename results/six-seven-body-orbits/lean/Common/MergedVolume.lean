import Common.Components
import Common.Chart
import NBody.Cover

/-! Relative positions based at one endpoint of a prescribed short edge.
The corresponding momenta have the center velocity subtracted. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072

variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {m : ι → ℝ} {i j : ι}
local notation "d" => Setting.d

namespace Relative

abbrev Model (k : ℕ) := (Space × Space) × (Fin (k+1) → Space) × (Fin (k+1) → Space)

omit [Setting] in
lemma index (hc : Fintype.card ι = k + 2) (hij : i ≠ j) :
    ∃ e : Fin (k+1) ≃ {l // l ≠ i}, (e (Fin.last k)).val = j := by
  have hn : Fintype.card {l // l ≠ i} = k+1 := by
    rw [Fintype.card_subtype_compl (fun l => l = i), hc]
    simp
  let f := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨(Equiv.swap (Fin.last k) (f.symm ⟨j,hij.symm⟩)).trans f,by simp⟩

variable (e : Fin (k+1) ≃ {l // l ≠ i})

omit [Setting] in
lemma extract {A : Type} [AddCommMonoid A] (f : ι → A) :
    (∑ l, f (e l)) + f i = ∑ l, f l := by
  rw [e.sum_comp (fun l => f l.val), ← Finset.sum_subtype (Finset.univ.erase i)
    (p := fun l => l ≠ i) (by simp) f]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

def linear (m : ι → ℝ) : FullPhase ι →ₗ[ℝ] Model k where
  toFun z := ((moment m z.1,moment m z.2), fun l => z.1 (e l) - z.1 i,
    fun l => m (e l) • (z.2 (e l) - (∑ a, m a)⁻¹ • moment m z.2))
  map_add' := by
    intro z w
    simp only [moment, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib, Prod.mk_add_mk, Prod.mk.injEq, true_and]
    constructor <;> funext l <;> simp only [Pi.add_apply] <;> module
  map_smul' := by
    intro c z
    have hm (x : Config ι) : moment m (c • x) = c • moment m x := by
      simp only [moment,Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    simp only [Prod.smul_fst,Prod.smul_snd,hm, RingHom.id_apply,Prod.smul_mk,
      Prod.mk.injEq, true_and]
    constructor <;> funext l <;> simp only [Pi.smul_apply] <;> module

lemma injective (hm : ∀ a, 0 < m a) : Function.Injective (linear e m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  simp only [linear,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero] at hz
  obtain ⟨⟨hq,hu⟩,hx,hp⟩ := hz
  have hq' (a : ι) : z.1 a = z.1 i := by
    by_cases ha : a = i
    · rw [ha]
    simpa [sub_eq_zero] using congrFun hx (e.symm ⟨a,ha⟩)
  have : Nonempty ι := ⟨i⟩
  have hM : 0 < ∑ a, m a := Finset.sum_pos (fun a _ => hm a) Finset.univ_nonempty
  have hi : z.1 i = 0 := by
    unfold moment at hq
    simp only [hq',← Finset.sum_smul] at hq
    exact (smul_eq_zero.mp hq).resolve_left hM.ne'
  have hp' (l : Fin (k+1)) : z.2 (e l) = 0 := by
    simpa [hu, smul_eq_zero,(hm (e l)).ne'] using congrFun hp l
  refine Prod.ext (funext fun a => (hq' a).trans hi) (funext fun a => ?_)
  by_cases ha : a = i
  · subst a
    unfold moment at hu
    rw [← extract e] at hu
    simpa [hp',smul_eq_zero,(hm i).ne'] using hu
  simpa using hp' (e.symm ⟨a,ha⟩)

def chart (hm : ∀ a, 0 < m a) (hc : Fintype.card ι = k+2) :
    FullPhase ι ≃ₗ[ℝ] Model k :=
  (linear e m).linearEquivOfInjective (injective e hm) (by
    simp only [FullPhase, Config, Model, finrank_prod,finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,hc]
    ring)

lemma spin (hm : ∀ a, 0 < m a) (z : FullPhase ι) (a b : Space) :
    (∑ l, wedge ((linear e m z).2.1 l) ((linear e m z).2.2 l) a b) =
    totalSpin m z.1 z.2 a b - (∑ t, m t)⁻¹ * wedge (moment m z.1) (moment m z.2) a b := by
  let c := (∑ t, m t)⁻¹ • moment m z.2
  let p (l : ι) := m l • (z.2 l - c)
  have : Nonempty ι := ⟨i⟩
  have hM : 0 < ∑ t, m t := Finset.sum_pos (fun t _ => hm t) Finset.univ_nonempty
  have hp : (∑ l, p l) = 0 := by
    simp only [p,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [show (∑ l, m l) • c = moment m z.2 by simp [c,smul_smul,hM.ne']]
    exact sub_self _
  have hs : (∑ l, wedge (z.1 i) (p l) a b) = 0 := by
    simp only [wedge,Finset.sum_sub_distrib,← Finset.mul_sum,← sum_inner,hp,inner_zero_left,
      mul_zero,sub_self]
  have he (l : ι) : wedge (z.1 l - z.1 i) (p l) a b =
      m l * wedge (z.1 l) (z.2 l) a b - wedge (m l • z.1 l) c a b -
      wedge (z.1 i) (p l) a b := by
    simp only [wedge,p,inner_sub_left,real_inner_smul_left]
    ring
  have ht := extract e (fun l => wedge (z.1 l - z.1 i) (p l) a b)
  rw [sub_self, show wedge 0 (p i) a b = 0 by simp [wedge], add_zero] at ht
  refine ht.trans ?_
  simp only [he,Finset.sum_sub_distrib,hs,sub_zero]
  unfold totalSpin
  congr 1
  simp only [wedge,Finset.sum_sub_distrib,← Finset.sum_mul,c,
    real_inner_smul_left,moment]
  simp only [sum_inner,real_inner_smul_left]
  ring

lemma spin_minor (x p : Space) (a b : Fin d) :
    wedge x p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = minor x p a b := by
  simp [wedge,minor,EuclideanSpace.inner_single_right]

end Relative

open Relative

def mergedBox (m : ι → ℝ) (i j : ι) (B W U : ℝ) : Set (FullPhase ι) :=
  {z | ‖moment m z.1‖ ≤ B ∧ ‖moment m z.2‖ ≤ B ∧
    (∀ a b, |∑ l, m l * minor (z.1 l) (z.2 l) a b| ≤ B) ∧
    ‖z‖ ≤ W ∧ ‖z.1 j - z.1 i‖ ≤ U}

lemma unit_axis (a : Fin d) : ‖(EuclideanSpace.single a 1 : Space)‖ = 1 := by
  simp [EuclideanSpace.single,PiLp.norm_single]

lemma merged_subset (hm : ∀ a, 0 < m a) (hc : Fintype.card ι = k+2)
    (e : Fin (k+1) ≃ {l // l ≠ i}) (he : (e (Fin.last k)).val = j)
    {B D W U : ℝ} (hD : 0 < D) (hd : ∀ z, ‖chart e hm hc z‖ ≤ D * ‖z‖) :
    mergedBox m i j B W U ⊆ (chart e hm hc) ⁻¹'
      ((closedBall (0 : Space × Space) B) ×ˢ
        shortWindow k (B + (∑ a, m a)⁻¹ * (2 * (B * B))) (D*W) U 0) := by
  rintro z ⟨hq,hu,hs,hz,hj⟩
  have : Nonempty ι := ⟨i⟩
  have hM : 0 < ∑ t, m t := Finset.sum_pos (fun t _ => hm t) Finset.univ_nonempty
  have hn := (hd z).trans (mul_le_mul_of_nonneg_left hz hD.le)
  rw [Prod.norm_def,max_le_iff] at hn
  have hr := hn.2
  rw [Prod.norm_def,max_le_iff] at hr
  refine ⟨?_,⟨hr.1,hr.2,?_⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨hq,hu⟩
  · intro a b
    have hs' := spin e hm z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    simp only [totalSpin,spin_minor] at hs'
    change |(∑ l, minor ((linear e m z).2.1 l) ((linear e m z).2.2 l) a b) - 0| ≤ _
    rw [sub_zero,hs']
    refine (abs_sub _ _).trans (add_le_add (hs a b) ?_)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hM),← spin_minor]
    exact mul_le_mul_of_nonneg_left ((wedge_bound _ _ _ _ (unit_axis a) (unit_axis b)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hq hu (norm_nonneg _) ((norm_nonneg _).trans hq))
        (by norm_num))) (by positivity)
  · change ‖z.1 (e (Fin.last k)) - z.1 i‖ ≤ U
    rwa [he]

omit [DecidableEq ι] in
lemma relative_measure (L : FullPhase ι ≃ₗ[ℝ] Model k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ S : Set (Model k),
      volume (L ⁻¹' S) = ENNReal.ofReal c * volume S := by
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨c,hc⟩ : ∃ c : NNReal, volume.map L = c • (volume : Measure (Model k)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c,c.property,fun S => ?_⟩
  have he : MeasurableEmbedding L :=
    L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← he.map_apply,hc,Measure.smul_apply,ENNReal.smul_def]
  simp

theorem merged_volume_components (hm : ∀ a, 0 < m a)
    (hc : Fintype.card ι = k+2) (hk : k+1 ≤ d) (hij : i ≠ j) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U : ℝ, 0 < W → 0 ≤ U →
      volume (mergedBox m i j B W U) ≤ ENNReal.ofReal (C * W^((k+1)^2) * U^(k+1)) := by
  obtain ⟨e,he⟩ := Relative.index hc hij
  let L := chart e hm hc
  obtain ⟨c, hc', hL⟩ := relative_measure L
  obtain ⟨D, hD,hd⟩ := L.toContinuousLinearEquiv.toContinuousLinearMap.bound
  let H := B + (∑ a, m a)⁻¹ * (2 * (B * B))
  have hM := Finset.sum_nonneg (s := Finset.univ) fun l _ => (hm l).le
  obtain ⟨K,hK,hA⟩ := volume_shortWindow hk (by unfold H; positivity : 0 ≤ H)
  let P := closedBall (0 : Space × Space) B
  have hP : volume P ≠ ⊤ := measure_closedBall_lt_top.ne
  let R := (volume P).toReal
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  refine ⟨c * (R * K) * D^((k+1)^2),by positivity, fun W U hw hu => ?_⟩
  apply (measure_mono (merged_subset hm hc e he hD hd (B := B) (W := W) (U := U))).trans
  change volume (L ⁻¹' (P ×ˢ shortWindow k H (D*W) U 0)) ≤ _
  rw [hL,Measure.volume_eq_prod,Measure.prod_prod]
  have hu' := (hA (D*W) (by positivity) U hu 0).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' bot_le) bot_le).trans
  rw [← ENNReal.ofReal_toReal hP,← ENNReal.ofReal_mul hR,← ENNReal.ofReal_mul hc']
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow (D*W) U, ← mul_assoc (K * _) ,mul_assoc K, ← pow_add,
    show (k+1)*k + (k+1) = (k+1)^2 by ring,mul_pow]
  exact le_of_eq (by unfold R; ring)

theorem merged_volume (hm : ∀ a, 0 < m a)
    (hc : Fintype.card ι = k+2) (hk : k+1 ≤ d) (hij : i ≠ j) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U : ℝ, 0 < W → 0 ≤ U →
      volume {z : FullPhase ι | ‖moment m z.1‖ ≤ B ∧ ‖moment m z.2‖ ≤ B ∧
        (∀ a b, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin m z.1 z.2 a b| ≤ B) ∧
        ‖z‖ ≤ W ∧ ‖z.1 j - z.1 i‖ ≤ U} ≤ ENNReal.ofReal (C * W^((k+1)^2) * U^(k+1)) := by
  obtain ⟨C,hC,h⟩ := merged_volume_components hm hc hk hij hb
  refine ⟨C,hC,fun W U hw hu => (measure_mono ?_).trans (h W U hw hu)⟩
  rintro z ⟨hq,hp,hs,hz,hj⟩
  refine ⟨hq,hp,fun a b => ?_,hz,hj⟩
  simpa only [totalSpin,spin_minor] using hs _ _ (unit_axis a) (unit_axis b)

end SixSeven
