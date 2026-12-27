import Probe.Moments

open MeasureTheory
noncomputable section
namespace Probe

/-- Sign, current balance and neutral heat on a directed path.
The electrical energy moment plus the passive heat equals J. -/
structure Arm (f : Density) (a b I J : ℝ) : Prop where
  reg : Regular f
  net : mass f = I
  pos : ∀ e, 0 ≤ a * e + b → 0 ≤ f e
  neg : ∀ e, a * e + b ≤ 0 → f e ≤ 0
  neutral : 0 ≤ a * (J - heat f)

variable {a b I J t p : ℝ} {f : Density}

/-- Integrated entropy inequality, retaining passive flows. -/
theorem Arm.balance (hf : Arm f a b I J) : 0 ≤ a * J + b * I := by
  have hp : 0 ≤ ∫ e, (a * (e * f e) + b * f e) := by
    apply integral_nonneg
    intro e
    change 0 ≤ a * (e * f e) + b * f e
    rw [← mul_assoc, ← add_mul]
    rcases le_total 0 (a * e + b) with h | h
    · exact mul_nonneg h (hf.pos e h)
    · exact mul_nonneg_of_nonpos_of_nonpos h (hf.neg e h)
  rw [integral_add (hf.reg.m1.const_mul a) (hf.reg.m0.const_mul b),
    integral_const_mul, integral_const_mul] at hp
  change 0 ≤ a * heat f + b * mass f at hp
  rw [hf.net] at hp
  linarith [hf.neutral]

/-- Signed particle current of the path with the chosen rising affinity. -/
structure Rising (f : Density) (t I J : ℝ) : Prop where
  reg : Regular f
  net : mass f = I
  above : ∀ e, t ≤ e → 0 ≤ f e
  below : ∀ e, e ≤ t → f e ≤ 0
  passive : heat f ≤ J

structure Falling (f : Density) (p I J : ℝ) : Prop where
  reg : Regular f
  net : mass f = I
  above : ∀ e, p ≤ e → f e ≤ 0
  below : ∀ e, e ≤ p → 0 ≤ f e
  passive : J ≤ heat f

theorem Arm.rises (hf : Arm f a b I J) (ha : 0 < a) (ht : a*t+b=0) :
    Rising f t I J := by
  refine ⟨hf.reg, hf.net, fun e he => hf.pos e ?_, fun e he => hf.neg e ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left he ha.le]
  · linarith [mul_le_mul_of_nonneg_left he ha.le]
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hf.neutral ha)

theorem Arm.falls (hf : Arm f a b I J) (ha : a < 0) (hp : a*p+b=0) :
    Falling f p I J := by
  refine ⟨hf.reg, hf.net, fun e he => hf.neg e ?_, fun e he => hf.pos e ?_, ?_⟩
  · linarith [mul_le_mul_of_nonpos_left he ha.le]
  · linarith [mul_le_mul_of_nonpos_left he ha.le]
  · by_contra! h
    exact (mul_neg_of_neg_of_pos ha (sub_pos.mpr h)).not_ge hf.neutral

theorem Rising.strict (hf : Rising f t I J) (hi : 0 < I) : t * I < J := by
  rw [← hf.net] at hi ⊢
  refine lt_of_lt_of_le (center_pos hf.reg hi ?_ ?_) hf.passive
  · intro e
    rcases le_total e t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (hf.below e h)
    · exact mul_nonneg (sub_nonneg.mpr h) (hf.above e h)
  · exact le_antisymm (hf.below t le_rfl) (hf.above t le_rfl)

theorem Falling.bound (hf : Falling f p I J) : J ≤ p * I := by
  have h : mass (center p f) ≤ 0 := by
    apply integral_nonpos
    intro e
    rcases le_total e p with he | he
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (hf.below e he)
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (hf.above e he)
  rw [center_eq p hf.reg, hf.net] at h
  exact hf.passive.trans (sub_nonpos.mp h)

end Probe
