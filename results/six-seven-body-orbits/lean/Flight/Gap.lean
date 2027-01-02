import Flight.Rectangle

/-! # Symmetric position shear using a gap between radial slopes -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

def pushPair (c g : ℝ) (z : Phase k) : Phase k :=
  (fun i => if i = b k then z.1 i - c • (z.2 (a k) - g • z.2 (b k))
    else if i = a k then z.1 i - c • z.2 (b k) else z.1 i,z.2)

lemma pushPair_mp (c g : ℝ) : MeasurePreserving (pushPair (k:=k) c g) := by
  let f := fun p : Config (Fin (k+2)) => fun i : Fin (k+2) =>
    if i = b k then -(c • (p (a k) - g • p (b k))) else
    if i = a k then -(c • p (b k)) else 0
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    unfold f
    split_ifs <;> fun_prop
  have hs : MeasurePreserving (Prod.swap : Phase k → Phase k) := Measure.measurePreserving_swap
  convert hs.comp ((Splitting.shear hf).comp hs) using 1
  apply funext; intro z; refine Prod.ext (funext fun i => ?_) rfl
  simp only [pushPair,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,
    Pi.add_apply,f]; split_ifs <;> simp [sub_eq_add_neg,add_comm]

lemma pushPair_spin (c g : ℝ) (z : Phase k) {H : ℝ} (h : angular z H) :
    angular (pushPair c g z) H := by
  intro u w hu hw
  convert h u w hu hw using 2
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc (f := fun i => wedge (z.1 i) (z.2 i) u w)]
  simp only [pushPair,b,a,Fin.castSucc_ne_last,Fin.castSucc_inj,ite_false,ite_true,
    Fin.sum_univ_castSucc]
  simp only [wedge,inner_sub_left,real_inner_smul_left]
  ring

/-- In the close case the original short position suffices. Otherwise
the conjugate of the smaller velocity error is the other error divided
by the slope gap. -/
lemma gap_bounds {A L U P Q D : ℝ} (ha : 1 ≤ A) (hl : 0 < L) (hu : L ≤ U)
    (hp : 0 < P) (hpq : P ≤ Q) (hd : Q ≤ D) {x y p q : Space}
    (hx : ‖x‖ ≤ A*L) (hy : ‖y‖ ≤ A*U) (h₁ : ‖p‖ ≤ A*P)
    {c g : ℝ} (h : (c = 0 ∧ D ≤ 8*Q) ∨
      (|c| *D ≤ A*L ∧ ‖x - c • (q - g • p)‖ ≤ A^2*(L*Q/D))) :
    ‖y - c • p‖ ≤ (A+A^2)*U ∧ ‖x - c • (q - g • p)‖ ≤ (8*A+A^2)*(L*Q/D) := by
  have hD := hp.trans_le (hpq.trans hd)
  have hA : 0 < A := by linarith
  have hU := hl.trans_le hu
  have hQ := hp.trans_le hpq
  rcases h with ⟨rfl,hh⟩|⟨hc,hq⟩
  · simp only [zero_smul,sub_zero]
    refine ⟨hy.trans (by gcongr; nlinarith),hx.trans ?_⟩
    rw [← mul_div_assoc,le_div_iff₀ hD]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A*L)).trans
      (by nlinarith [mul_nonneg (sq_nonneg A) (mul_nonneg hl.le hQ.le)])
  refine ⟨(norm_sub_le _ _).trans ?_,hq.trans (by gcongr;linarith)⟩
  rw [norm_smul,Real.norm_eq_abs,add_mul]
  refine add_le_add hy ((mul_le_mul_of_nonneg_left h₁ (abs_nonneg c)).trans ?_)
  calc
    _ = A*(|c| *P) := by ring
    _ ≤ A*(A*U) := by apply mul_le_mul_of_nonneg_left _ hA.le; exact ((mul_le_mul_of_nonneg_left (hpq.trans hd)
      (abs_nonneg c)).trans hc).trans (by gcongr)
    _ = _ := by ring

end SixSeven.Flight.Twin
