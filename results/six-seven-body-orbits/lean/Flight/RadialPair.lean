import Flight.DoubleChart

/-! # Removing two radial slopes in the Jacobi chart -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {U V r p f P Q D t s : ℝ}

def center (U V t s : ℝ) := if V ≤ U then t else s

def second (r p f U V : ℝ) := -(f*r/p + coeff r U V)

def adjust (k : ℕ) (r p f U V t s : ℝ) :=
  (mix (b k) (a k) (coeff r U V)) ∘ tilt (slopes k (p*t) (f*center U V t s))

lemma momentum_identity (hr : 0 < r) (hp : 0 < p) (x y u w : Space) :
    f • (w - r • u) - (f*center U V t s) • (y-r • x) -
      coeff r U V • (p • u - (p*t) • x) =
    f • (w-s • y) + second r p f U V • (p • (u-t • x)) +
      (f*r*(s-t)) • (x + coeff r U V • (y-r • x)) := by
  rw [show second r p f U V • (p • (u-t • x)) =
      -(f*r + coeff r U V*p) • (u-t • x) by
    rw [smul_smul,second,neg_mul,add_mul,div_mul_cancel₀ _ hp.ne']]
  unfold center coeff
  split_ifs
  · rw [smul_sub r⁻¹ y (r • x),inv_smul_smul₀ hr.ne',add_sub_cancel,smul_smul (f*r*(s-t)) r⁻¹,
      show f*r*(s-t)*r⁻¹ = f*(s-t) by field_simp]
    module
  · module

def gain (r p f : ℝ) :=
  1 + (1+r) + (1+r⁻¹) + 6*p + (6*f + (f*r/p + r⁻¹)*(6*p) + (f*r*2)*(1+r⁻¹)) +
    4/(f*r) + 6*f

omit [Setting] in
lemma gain_one (hr : 0 < r) (hp : 0 < p) (hf : 0 < f) : 1 ≤ gain r p f := by
  unfold gain
  repeat' apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_rfl

omit [Setting] in
lemma second_le (hr : 0 < r) (hp : 0 < p) (hf : 0 < f) :
    |second r p f U V| ≤ f*r/p + r⁻¹ := by
  unfold second coeff
  rw [abs_neg]
  split_ifs <;> rw [abs_of_pos (by positivity)]; simp [hr.le]

def drift (r f Q D s t : ℝ) := if D ≤ 8*Q then 0 else (f*r*(s-t))⁻¹

lemma transformed {x y u w : Space} (hr : 0 < r) (hp : 0 < p) (hf : 0 < f)
    (hu : 0 < U) (hv : 0 < V) (hP : 0 < P) (hpq : P ≤ Q) (hd : Q ≤ D)
    (hg : |s-t| * min U V ≤ 2*D) (hg' : D ≤ 8*Q ∨ D ≤ 4*(|s-t| * min U V))
    (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ V) (he : ‖u-t • x‖ ≤ 6*P) (hh : ‖w-s • y‖ ≤ 6*Q) :
    let A := gain r p f
    let c := drift r f Q D s t
    let g := second r p f U V
    let Y := y-r • x
    let X := x+coeff r U V • Y
    let E := p • u - (p*t) • x
    let F := f • (w-r • u) - (f*center U V t s) • Y - coeff r U V • E
    ‖Y - c • E‖ ≤ (A+A^2)*max V U ∧ ‖F‖ ≤ A*D ∧
      ‖X - c • (F - g • E)‖ ≤ (8*A+A^2)*(min U V*Q/D) ∧ ‖E‖ ≤ A*P := by
  intro A c g Y X E F
  have hL := lt_min hu hv
  have hQ := hP.trans_le hpq
  have hD := hQ.trans_le hd
  have ha : 1 ≤ A := gain_one hr hp hf
  have hA : 0 < A := by linarith
  have hg₀ : 0 < (f*r/p + r⁻¹)*(6*p) := by positivity
  have hg₁ : 0 < (f*r*2)*(1+r⁻¹) := by positivity
  have hg₂ : 0 < 4/(f*r) := by positivity
  have hg₃ := inv_pos.mpr hr
  have hA₁ : 1+r ≤ A := by unfold A gain; linarith
  have hA₂ : 1+r⁻¹ ≤ A := by unfold A gain; linarith
  have hA₃ : 6*p ≤ A := by unfold A gain; linarith
  have hA₄ : 6*f + (f*r/p + r⁻¹)*(6*p) + (f*r*2)*(1+r⁻¹) ≤ A := by
    unfold A gain; linarith
  have hA₅ : 4/(f*r) ≤ A ∧ 6*f ≤ A := by unfold A gain; constructor <;> linarith
  have hE : ‖E‖ ≤ 6*p*P := by
    unfold E
    rw [mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left he hp.le).trans_eq (by ring)
  have hE' := hE.trans (mul_le_mul_of_nonneg_right hA₃ hP.le)
  have hF : F = f • (w-s • y) + g • E + (f*r*(s-t)) • X := by
    simpa only [F,X,Y,g,E,smul_sub,mul_smul] using
      (momentum_identity (U:=U) (V:=V) (t:=t) (s:=s) (f:=f) hr hp x y u w)
  have hY : ‖Y‖ ≤ (1+r)*max V U := (short hr hx hy).1
  have hX : ‖X‖ ≤ (1+r⁻¹)*min U V := by rw [min_comm]; exact (short hr hx hy).2
  have hF' : ‖F‖ ≤ A*D := by
    rw [hF]
    refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hA₄ hD.le))
    rw [add_mul]
    refine add_le_add ?_ ?_
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hf,add_mul]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (hh.trans (by gcongr : 6*Q ≤ 6*D)) hf.le).trans_eq (by ring)
      rw [mul_assoc]
      exact mul_le_mul (second_le hr hp hf)
        (hE.trans (mul_le_mul_of_nonneg_left (hpq.trans hd) (by positivity))) (norm_nonneg _) (by positivity)
    · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hf hr)]
      refine (mul_le_mul_of_nonneg_left hX (by positivity)).trans ?_
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hg
        (by positivity : 0 ≤ f*r*(1+r⁻¹))).trans_eq (by ring))
  have hh' : c = 0 ∧ D ≤ 8*Q ∨
      |c| * D ≤ A*min U V ∧ ‖X - c • (F - g • E)‖ ≤ A^2*(min U V*Q/D) := by
    unfold c drift
    split_ifs with hd'
    · exact Or.inl ⟨rfl,hd'⟩
    right
    have hgap := hg'.resolve_left hd'
    have hn : s-t ≠ 0 := by intro h; rw [h,abs_zero,zero_mul,mul_zero] at hgap; linarith
    have hc : |(f*r*(s-t))⁻¹| * D ≤ A*min U V := by
      rw [abs_inv,abs_mul,abs_of_pos (mul_pos hf hr)]
      apply le_trans _ (mul_le_mul_of_nonneg_right hA₅.1 hL.le)
      have hst := abs_pos.mpr hn
      field_simp
      linarith
    refine ⟨hc,?_⟩
    rw [hF,add_right_comm,add_sub_cancel_right,smul_add,inv_smul_smul₀ (by positivity : f*r*(s-t) ≠ 0),
      sub_add_cancel_right,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hf]
    rw [← mul_div_assoc,le_div_iff₀ hD]
    have h' := mul_le_mul hc (mul_le_mul_of_nonneg_left hh hf.le) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hA₅.2 (show 0 ≤ A*min U V*Q by positivity)]
  have h := gap_bounds ha hL ((min_le_right U V).trans (le_max_left V U)) hP hpq hd
    (hX.trans (by gcongr)) (hY.trans (by gcongr)) hE' hh'
  exact ⟨h.1,hF',h.2,hE'⟩

end SixSeven.Flight.Twin
