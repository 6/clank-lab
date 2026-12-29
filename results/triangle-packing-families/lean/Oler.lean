import OlerBoundary
import OlerDense
import Tight

/-! Remove the general-position assumption by first making every inequality
strict and then perturbing. Translate the result to the paper's coordinates. -/
namespace TrianglePacking
namespace Oler
open Set Filter Topology

variable {I : Type} [Fintype I]

private def strict (S : ℝ) : Set (I → Pt) :=
  {p | (∀ i, 0 < (p i).1 ∧ 0 < (p i).2 ∧ (p i).1+(p i).2 < S) ∧
    (∀ i j, i ≠ j → 1 < sq (p i) (p j))}

private theorem open_all {X J : Type} [TopologicalSpace X] [Finite J] {P : X → J → Prop}
    (h : ∀ i, IsOpen {x | P x i}) : IsOpen {x | ∀ i, P x i} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite h

private theorem open_strict (S : ℝ) : IsOpen (strict S (I := I)) := by
  unfold strict
  rw [ofPred_and]
  apply IsOpen.inter
  · apply open_all
    intro i
    rw [ofPred_and,ofPred_and]
    exact IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
      (IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
        (isOpen_lt (by fun_prop) continuous_const))
  · apply open_all
    intro i
    apply open_all
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_implies, sq]
      exact isOpen_lt continuous_const (by fun_prop)

theorem triangle_bound {p : I → Pt} {S : ℝ} (hS : 0 ≤ S) (h : ∀ i, InTri S (p i))
    (hs : Spaced p) : 2*(Fintype.card I : ℝ) ≤ (S+1)*(S+2) := by
  have hc : Continuous (fun t : ℝ => ((1+t)*S+3*t+1)*((1+t)*S+3*t+2)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => ((1+t)*S+3*t+1)*((1+t)*S+3*t+2))
      (𝓝[>] 0) (𝓝 ((S+1)*(S+2))) := by
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  let q : I → Pt := fun i => ((1+t)*(p i).1+t,(1+t)*(p i).2+t)
  have hq : q ∈ strict ((1+t)*S+3*t) := by
    constructor
    · intro i
      obtain ⟨hx,hy,hxy⟩ := h i
      dsimp [q]
      refine ⟨by positivity,by positivity,?_⟩
      linarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ 1+t by positivity)]
    · intro i j hij
      have he : sq (q i) (q j) = (1+t)^2 * sq (p i) (p j) := by unfold sq q; ring
      rw [he]
      exact lt_of_lt_of_le (show 1 < (1+t)^2 by nlinarith)
        (le_mul_of_one_le_right (sq_nonneg _) (hs i j hij))
  obtain ⟨r,hg,hr⟩ := generic_dense.exists_mem_open (open_strict _) ⟨q,hq⟩
  exact generic_bound hg (by positivity)
    (fun i => ⟨(hr.1 i).1.le,(hr.1 i).2.1.le,(hr.1 i).2.2.le⟩)
    (fun i j hij => (hr.2 i j hij).le)

noncomputable def oblique (a : ℝ × ℝ) : Pt := (a.1-a.2/√3,2*(a.2/√3))

theorem oblique_sq (a b : ℝ × ℝ) :
    sq (oblique a) (oblique b) = (a.1-b.1)^2 + (a.2-b.2)^2 := by
  calc
    _ = (a.1-b.1)^2 + 3*((a.2-b.2)/√3)^2 := by unfold sq oblique; ring
    _ = _ := by rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

end Oler

theorem oler : OlerBound := by
  rintro n S hS ⟨P,hP,h,hs⟩
  let p : P → Oler.Pt := fun i => Oler.oblique i.val
  have ha (i : P) : Oler.InTri S (p i) := by
    obtain ⟨hy,hx,hz⟩ := h i.val i.property
    have h3 : 0 < √3 := by positivity
    rw [mul_comm] at hx hz
    have h1 := (div_le_iff₀ h3).mpr hx
    have h2 := (div_le_iff₀ h3).mpr hz
    unfold p Oler.InTri Oler.oblique
    dsimp
    exact ⟨sub_nonneg.mpr h1,by positivity,by linarith⟩
  have hb : Oler.Spaced p := by
    intro i j hij
    unfold p
    rw [Oler.oblique_sq]
    exact hs _ i.property _ j.property (fun he => hij (Subtype.ext he))
  simpa only [Fintype.card_coe,hP] using Oler.triangle_bound hS ha hb

end TrianglePacking
