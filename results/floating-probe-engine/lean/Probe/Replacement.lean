import Probe.Routes

open MeasureTheory
noncomputable section
namespace Probe


/-- An admissible elastic transmission with channel bound N. -/
structure FilterOK (D : Density) (N : ℝ) : Prop where
  meas : Measurable D
  bounds : ∀ e, 0 ≤ D e ∧ D e ≤ N

def flow (D h : Density) : Density := fun e => D e * h e

def spare (D h : Density) (N : ℝ) : Density := fun e => (N - D e) * max (h e) 0

def Replaces (h : Density) (N M Q : ℝ) : Prop :=
  ∃ T : Density, FilterOK T N ∧ Regular (flow T h) ∧
    mass (flow T h) = M ∧ heat (flow T h) ≤ Q

variable {D h w r : Density} {N I J a b c d : ℝ}

theorem add_filter (hd : FilterOK D N) (hx : Measurable h)
    (hf : Regular (flow D h)) (hc : Fits (spare D h N) I J) :
    Replaces h N (mass (flow D h) + I) (heat (flow D h) + J) := by
  obtain ⟨g, hg, hm, hh, hb⟩ := hc
  let T := D + g / h
  have hT : ∀ e, (0 ≤ T e ∧ T e ≤ N) ∧ T e * h e = D e * h e + g e := by
    intro e
    obtain ⟨h₀,h₁⟩ := hd.bounds e
    obtain ⟨hg₀,hg₁⟩ := hb e
    change g e ≤ (N - D e) * max (h e) 0 at hg₁
    simp only [T, Pi.add_apply, Pi.div_apply]
    rcases lt_or_ge 0 (h e) with he | he
    · rw [max_eq_left he.le] at hg₁
      refine ⟨⟨add_nonneg h₀ (div_nonneg hg₀ he.le), ?_⟩, ?_⟩
      · linarith only [(div_le_iff₀ he).mpr hg₁]
      · rw [add_mul, div_mul_cancel₀ _ he.ne']
    · rw [max_eq_right he, mul_zero] at hg₁
      simp [le_antisymm hg₁ hg₀, h₀, h₁]
  have heq : flow T h = flow D h + g := funext fun e => (hT e).2
  refine ⟨T, ⟨hd.meas.add (hg.meas.div hx), fun e => (hT e).1⟩, ?_⟩
  rw [heq, mass_add hf hg, heat_add hf hg, hm]
  exact ⟨hf.plus hg, rfl, add_le_add le_rfl hh⟩

/-- In counterflow, scale down the direct transmission. -/
theorem counterflow (hd : FilterOK D N) (hf : Regular (flow D h))
    (hi : I ≤ 0) (hm : 0 < mass (flow D h) + I) {s k : ℝ}
    (hs : 0 < s) (ht : 0 ≤ s * heat (flow D h) + k * mass (flow D h))
    (hu : 0 ≤ s * J + k * I) :
    Replaces h N (mass (flow D h) + I) (heat (flow D h) + J) := by
  let f := flow D h
  change 0 < mass f + I at hm
  change 0 ≤ s * heat f + k * mass f at ht
  have hp : 0 < mass f := by linarith
  let l := (mass f + I) / mass f
  have hl : 0 ≤ l := (div_pos hm hp).le
  have hl' : l ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hq : l * heat f ≤ heat f + J := by
    unfold l
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_nonpos_of_nonpos_of_nonneg hi ht, mul_nonneg hp.le hu]
  have heq : flow (times l D) h = times l f := by
    funext e
    simp [flow, times, f, mul_assoc]
  refine ⟨times l D, ⟨measurable_const.mul hd.meas, ?_⟩, ?_⟩
  · intro e
    obtain ⟨h₀,h₁⟩ := hd.bounds e
    exact ⟨mul_nonneg hl h₀, (mul_le_of_le_one_left h₀ hl').trans h₁⟩
  · rw [heq, mass_times, heat_times]
    exact ⟨hf.times l, div_mul_cancel₀ _ hp.ne', hq⟩

theorem replace (hd : FilterOK D N) (hx : Measurable h)
    (hf : Arm (flow D h) (a+c) (b+d) (mass (flow D h)) (heat (flow D h)))
    (hw : Arm w a b I J) (hr : Arm r c d I J)
    (hm : 0 < mass (flow D h) + I) (hs : 0 < a+c)
    (hb : ∀ e, 0 ≤ a*e+b → 0 ≤ c*e+d → w e + r e ≤ spare D h N e) :
    Replaces h N (mass (flow D h) + I) (heat (flow D h) + J) := by
  rcases lt_or_ge 0 I with hi | hi
  · exact add_filter hd hx hf.reg (pack hw hr hi hs
      (fun e => mul_nonneg (sub_nonneg.mpr (hd.bounds e).2) (le_max_right _ _)) hb)
  · exact counterflow hd hf.reg hi hm hs hf.balance (by linarith only [hw.balance,hr.balance])

end Probe
