import Probe

open MeasureTheory
noncomputable section
namespace Challenge

/- Theorem 1. The three unordered pairs are LR, LM and MR. Work in
   units h = k_B = 1 with the hot chemical potential at zero. -/
abbrev Density := ℝ → ℝ
def f (β μ : ℝ) : Density := fun e => 1 / (1 + Real.exp (β * (e - μ)))
def m (g : Density) : ℝ := ∫ e, g e
def q (g : Density) : ℝ := ∫ e, e * g e

def portsOK (D U W : Density) (nL nR nM : ℕ) : Prop :=
  Measurable D ∧ Measurable U ∧ Measurable W ∧
  (∀ e, 0 ≤ D e) ∧ (∀ e, 0 ≤ U e) ∧ (∀ e, 0 ≤ W e) ∧
  (∀ e, D e + U e ≤ nL) ∧ (∀ e, D e + W e ≤ nR) ∧ (∀ e, U e + W e ≤ nM)

def probeOK (L R B K H : ℝ) (y : Density) : Prop :=
  (∃ M : ℝ, 0 < M ∧ y = f M B ∧ 0 ≤ (M - L) * K ∧ 0 ≤ (R - M) * H) ∨
  ((Measurable y ∧ (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
    (∀ e, e < B → y e = 1) ∧ (∀ e, B < e → y e = 0)) ∧ 0 ≤ K ∧ H ≤ 0)

def direct (L R V : ℝ) (D : Density) : Density := fun e => D e * (f L 0 e - f R V e)
def enter (L : ℝ) (U y : Density) : Density := fun e => U e * (f L 0 e - y e)
def leave (R V : ℝ) (W y : Density) : Density := fun e => W e * (y e - f R V e)

def elastic (L R V N i Q : ℝ) : Prop :=
  ∃ T : Density, Measurable T ∧ (∀ e, 0 ≤ T e ∧ T e ≤ N) ∧
    let g := direct L R V T
    Measurable g ∧ Integrable g ∧ Integrable (fun e => e * g e) ∧
    m g = i ∧ V * m g = V * i ∧ 0 < q g ∧ q g ≤ Q ∧ 0 < Q ∧ V * i / Q ≤ V * m g / q g

theorem engine_ceiling {nL nR nM : ℕ} {D U W y : Density} {L R V B K H F : ℝ}
    (ports : portsOK D U W nL nR nM) (hL : 0 < L) (hR : L < R)
    (probe : probeOK L R B K H y) (leak : 0 ≤ F)
    (charge : m (enter L U y) = m (leave R V W y))
    (thermal : q (enter L U y) - B * m (enter L U y) + K =
               q (leave R V W y) - B * m (leave R V W y) + H)
    (power : 0 < V * (m (direct L R V D) + m (enter L U y))) :
    elastic L R V (max (nL : ℝ) (nR : ℝ)) (m (direct L R V D) + m (enter L U y))
      (q (direct L R V D) + (q (enter L U y) + K) + F) := by
  obtain ⟨md,mu,mw,nd,nu,nw,left,right,mid⟩ := ports
  have hp : Probe.ProbeLaw L R B K H y := by
    rcases probe with h | ⟨⟨meas,unit,lo,hi⟩,hk,hh⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨meas,unit,lo,hi⟩,hk,hh⟩
  have ht : Probe.Ports D U W nL nR nM := ⟨md,mu,mw,nd,nu,nw,left,right,mid⟩
  obtain ⟨T,ok,reg,h⟩ := Probe.engine_ceiling (V := V) ht hL hR hp leak charge thermal power
  exact ⟨T,ok.meas,ok.bounds,reg.meas,reg.m0,reg.m1,h⟩

/-- info: 'Challenge.engine_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engine_ceiling

example : portsOK (fun _ => 1) (fun _ => 1) (fun _ => 0) 2 1 1 := by
  refine ⟨measurable_const, measurable_const, measurable_const, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro e <;> norm_num

example : ¬ portsOK (fun _ => 1) (fun _ => 1) (fun _ => 0) 1 1 1 := by
  intro h
  have := h.2.2.2.2.2.2.1 0
  norm_num at this

example (b : ℝ) : probeOK 1 2 b 0 0 (f 3 b) :=
  Or.inl ⟨3, by norm_num, rfl, by simp, by simp⟩

end Challenge
