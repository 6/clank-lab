import Flight.RadialPair

/-! # Two aligned edges in canonical rectangles -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}

def alignedPair (m : ι → ℝ) (i j l : ι) (B W U V P Q t s : ℝ) :=
  {z : FullPhase ι | Frame m B W z ∧ ‖z.1 j-z.1 i‖ ≤ U ∧ ‖z.1 l-z.1 i‖ ≤ V ∧
    ‖(z.2 j-z.2 i) - t • (z.1 j-z.1 i)‖ ≤ 6*P ∧
    ‖(z.2 l-z.2 i) - s • (z.1 l-z.1 i)‖ ≤ 6*Q}

def gapMap (k : ℕ) (r p f U V Q D t s : ℝ) :=
  pushPair (drift r f Q D s t) (second r p f U V) ∘ adjust k r p f U V t s

variable (e : Fin (k+2) ≃ {u // u ≠ i})

set_option maxHeartbeats 800000 in
lemma gap_rect (hj : (e (b k)).val = j) (hl : (e (a k)).val = l)
    (hm : ∀ u, 0 < m u) (hu : 0 < U) (hv : 0 < V) (hP : 0 < P) (hpq : P ≤ Q) (hd : Q ≤ D)
    (hg : |s-t| * min U V ≤ 2*D) (hg' : D ≤ 8*Q ∨ D ≤ 4*(|s-t| * min U V))
    {z : FullPhase ι} (hz : z ∈ alignedPair m i j l B W U V P Q t s)
    {K : ℝ} (hcap : ‖jac e m j l z‖ ≤ K*W) :
    let r := frac m i j
    let p := reduced m i j
    let f := red m i j l
    let A := gain r p f
    let H := B + (∑ u, m u)⁻¹*(2*B*B)
    gapMap k r p f U V Q D t s (jac e m j l z).2 ∈
      rect k H (K*W) ((A+A^2)*max V U) ((8*A+A^2)*(min U V*Q/D)) (A*D) (A*P) := by
  intro r p f A H
  obtain ⟨hfr,hx,hy,he,hh⟩ := hz
  have hr : 0 < r := div_pos (hm j) (add_pos (hm i) (hm j))
  have hp : 0 < p := reduced_pos hm i j
  have hf : 0 < f := div_pos (mul_pos (add_pos (hm i) (hm j)) (hm l))
    (add_pos (add_pos (hm i) (hm j)) (hm l))
  have h₁ : (jac e m j l z).2.1 (b k) = z.1 j-z.1 i := by
    simp only [jac,outerChange,Relative.shear,linear,LinearMap.coe_mk,AddHom.coe_mk,
      true_or,ite_true,hj,show b k = Fin.last (k+1) from rfl]
  have h₂ : (jac e m j l z).2.1 (a k) = z.1 l-z.1 i - r • (z.1 j-z.1 i) := by
    simp only [jac,outerChange,Relative.shear,linear,LinearMap.coe_mk,AddHom.coe_mk,
      or_true,ite_true,show a k ≠ Fin.last (k+1) from ab,ite_false,hl]
    change z.1 l-z.1 i - r • (z.1 (e (b k))-z.1 i) = _
    rw [hj]
  have h₃ : (jac e m j l z).2.2 (b k) = p • (z.2 j-z.2 i) := by
    simp only [jac,outerChange,LinearMap.coe_mk,AddHom.coe_mk,ab.symm,ite_false]
    exact edge_momentum e hj hm z
  have h₄ := secondary e hj hl hm z
  refine ⟨pushPair_spin _ _ _ (mix_spin _ ab.symm _ (tilt_spin _ _
    (outerSpin _ _ (frame_spin e r hm hfr)))),?_,?_⟩
  · rw [Prod.norm_def,max_le_iff] at hcap
    have h := hcap.2
    rw [Prod.norm_def,max_le_iff] at h
    intro o
    simp only [gapMap,Function.comp_apply,pushPair,adjust,mix,LinearMap.coe_mk,AddHom.coe_mk,
      tilt,slopes,a,b,Fin.castSucc_inj,Fin.castSucc_ne_last,ite_false,zero_smul,sub_zero]
    exact ⟨(norm_le_pi_norm _ _).trans h.1,(norm_le_pi_norm _ _).trans h.2⟩
  simp only [gapMap,Function.comp_apply,pushPair,adjust,mix,LinearMap.coe_mk,AddHom.coe_mk,
    tilt,slopes,ab,ab.symm,ite_false,ite_true,h₁,h₂,h₃,h₄]
  exact transformed hr hp hf hu hv hP hpq hd hg hg' hx hy he hh

end SixSeven.Flight.Twin
