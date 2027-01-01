import NBody.Lifetime
import NBody.Null
import NBody.Payment

/-!
# Reduction of almost everywhere global motion to the stopped sets

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

variable [Setting]

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {M A B C v : ℝ} {z : FullPhase ι}

structure Box (m : ι → ℝ) (M : ℝ) (z : FullPhase ι) : Prop where
  size : ‖z‖ ≤ M
  energy : |totalEnergy m z.1 z.2| ≤ M
  angular : ∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin m z.1 z.2 a b| ≤ M
  center : ‖moment m z.1‖ ≤ M
  momentum : ‖moment m z.2‖ ≤ M

def Failure (m : ι → ℝ) := {z : FullPhase ι | Function.Injective z.1 ∧ ¬Forward m z}

def BoundedApproach (m : ι → ℝ) (M : ℝ) :=
  {z : FullPhase ι | Function.Injective z.1 ∧ Box m M z ∧ Approaches m M z}

lemma spin_bound (hm : ∀ i, 0 < m i) (z : FullPhase ι) (a b : Space) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) : |totalSpin m z.1 z.2 a b| ≤ ∑ i, m i * (2 * (‖z.1 i‖ * ‖z.2 i‖)) := by
  unfold totalSpin
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (hm i)]
  exact mul_le_mul_of_nonneg_left (wedge_bound _ _ _ _ ha hb) (hm i).le

lemma exhaust (hm : ∀ i, 0 < m i) :
    Failure m ⊆ ⋃ n : ℕ, BoundedApproach m (n+1) := by
  intro z hz
  obtain ⟨n,hn⟩ := approaches_of_failure hm hz.1 hz.2
  obtain ⟨k,hk⟩ := exists_nat_gt (max (n:ℝ) (max ‖z‖ (max |totalEnergy m z.1 z.2|
    (max (∑ i, m i * (2 * (‖z.1 i‖ * ‖z.2 i‖))) (max ‖moment m z.1‖ ‖moment m z.2‖)))))
  simp only [max_lt_iff] at hk
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅⟩ := hk
  refine mem_iUnion.mpr ⟨k,hz.1,⟨by linarith,by linarith,fun a b ha hb => ?_,by linarith,
    by linarith⟩,?_⟩
  · linarith [spin_bound hm z a b ha hb]
  intro ε he
  obtain ⟨t,q,u,htt,hq⟩ := hn ε he
  exact ⟨t,q,u,⟨htt.1,by linarith [htt.2]⟩,hq⟩

/-- The constants for the states before a stop. -/
def spanLimit (M C : ℝ) : ℝ := M + 3 + 3*(M*C)
def sizeLimit (M : ℝ) : ℝ := M + M*M

variable [DecidableEq ι]

lemma Stopped.seen {T : ℝ} {q u : ℝ → Config ι} (h : Stopped hm A B v T q u)
    (hp : Parameters hm A B C) (hv : 1 ≤ v) (hM : 0 ≤ M) (hT : T ≤ M) (hb : Box m M (q 0,u 0)) :
    ∀ t ∈ Icc 0 T, Seen hm A (sizeLimit M) (spanLimit M C) v (q t) (u t) := by
  intro t ht
  have hv0 : 0 < v := by linarith
  have hMM : 0 ≤ M * M := by positivity
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc := hp.speed
  have hmom : ∀ s ∈ Icc 0 T, moment m (u s) = moment m (u 0) :=
    fun s hs => h.regular.conserve_momentum hs
  refine ⟨hv, h.safe t ht, ?_, fun a b ha hb' => ?_, ?_, ?_, ?_⟩
  · rw [h.regular.conserve_energy ht]
    unfold sizeLimit
    linarith [hb.energy]
  · rw [h.regular.conserve_spin ht]
    unfold sizeLimit
    linarith [hb.angular a b ha hb']
  · have he := change_le_const (f := fun s => moment m (q s)) ht.1 (C := M) fun s hs =>
      ⟨_, h.regular.center_deriv (hsub hs), by rw [hmom s (hsub hs)]; exact hb.momentum⟩
    have h₁ := norm_le_norm_sub_add (moment m (q t)) (moment m (q 0))
    have h₂ : (t-0)*M ≤ M*M := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hM
    unfold sizeLimit
    linarith [hb.center]
  · rw [hmom t ht]
    unfold sizeLimit
    linarith [hb.momentum]
  · refine (h.positions hp hv0 ht).trans ?_
    have hq : ‖q 0‖ ≤ M := (norm_prod_le_iff.mp hb.size).1
    have h₁ : t * (C*v) ≤ M * (C*v) := by gcongr; exact ht.2.trans hT
    have h₂ : M ≤ M * v := le_mul_of_one_le_right hM hv
    have h₃ := len_le_one hv
    unfold spanLimit
    nlinarith

def Paying (hm : ∀ i, 0 < m i) (A B C M v : ℝ) :=
  {z : FullPhase ι | Box m M z ∧ ∃ (T : ℝ) (q u : ℝ → Config ι), T ∈ Icc 0 M ∧ (q 0,u 0) = z ∧
    Stopped hm A B v T q u ∧ Payment hm A C v T q u}

def residualSet (hm : ∀ i, 0 < m i) (A C M v : ℝ) :=
  {z : FullPhase ι | Confined hm A (sizeLimit M) (spanLimit M C) v M z}

theorem pay_or_confined (hp : Parameters hm A B C) (hv : 1 ≤ v) (hM : 0 ≤ M)
    (hz : z ∈ BoundedApproach m M) (h₀ : Prepared hm A B v z.1 z.2) :
    z ∈ Paying hm A B C M v ∪ residualSet hm A C M v := by
  by_cases hh : z ∈ Paying hm A B C M v
  · exact Or.inl hh
  right
  intro ε hε
  obtain ⟨T,q,u,ht,he,hr,hu⟩ := hz.2.2 ε hε
  subst z
  have hv0 : 0 < v := by linarith
  have hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t) := by
    intro t htt p
    by_contra! h
    obtain ⟨b,hb,hst,hpay⟩ := hr.payment hp hv0 h₀ ⟨t,htt,p,h.le⟩
    exact hh ⟨hz.2.1,b,q,u,⟨hb.1.le,hb.2.trans ht.2⟩,rfl,hst,hpay⟩
  have hst : Stopped hm A B v T q u := ⟨ht.1,hr,h₀,hs⟩
  exact ⟨T,q,u,ht,rfl,hr,hst.seen hp hv hM ht.2 hz.2.1,hu⟩

theorem bounded_null (hN : 3 ≤ Fintype.card ι) (hp : Parameters hm A B C) (hM : 0 ≤ M)
    (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) (hl : Tendsto w atTop atTop)
    (h : Tendsto (fun n => volume (Paying hm A B C M (w n))) atTop (𝓝 0)) :
    volume (BoundedApproach m M) = 0 := by
  have hc := hp.speed
  apply null_by_tails (fun n z => z ∈ Paying hm A B C M (w n) ∪ residualSet hm A C M (w n))
    _ h
  · intro n
    refine (measure_union_le _ _).trans ?_
    have he : volume (residualSet hm A C M (w n)) = 0 :=
      confined_null hm hN (by linarith [hp.size]) (by unfold sizeLimit; positivity)
        (by unfold spanLimit; positivity) (hw n) M
    rw [he,add_zero]
  · intro z hz
    filter_upwards [hl.eventually (eventually_prepared hm hp.energy hz.1 z.2 A)] with n hn
    exact pay_or_confined hp (hw n) hM hz hn

/-- It remains to supply, for each box, a sequence of scales and measurable costs with integral
tending to zero, which are paid along every stopped motion. -/
theorem global_of_costs (hN : 3 ≤ Fintype.card ι) (hp : Parameters hm A B C)
    (h : ∀ M : ℝ, 1 ≤ M → ∃ (w : ℕ → ℝ) (G : ℕ → FullPhase ι → ℝ≥0∞),
      (∀ n, 1 ≤ w n) ∧ Tendsto w atTop atTop ∧ (∀ n, Measurable (G n)) ∧
      Tendsto (fun n => ∫⁻ z, G n z) atTop (𝓝 0) ∧
      ∀ n, ∀ T (q u : ℝ → Config ι), T ∈ Icc 0 M → Box m M (q 0,u 0) →
        Stopped hm A B (w n) T q u → Payment hm A C (w n) T q u →
          1 ≤ ∫⁻ t in Icc 0 T, G n (q t,u t)) :
    volume (Failure m) = 0 := by
  apply measure_mono_null (exhaust hm)
  apply measure_iUnion_null
  intro n
  have hM : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨w,G,hw,hl,hg,hvol,ht⟩ := h (n+1) hM
  refine bounded_null hN hp (by linarith) w hw hl ?_
  have he : Tendsto (fun k => ENNReal.ofReal (n+1) * ∫⁻ z, G k z) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (n+1)) hvol
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => bot_le)
  intro k
  dsimp only
  rw [mul_comm,← one_mul (volume _)]
  apply newton_occupation hm (hg k)
  rintro _ ⟨hz,T,q,u,hT,rfl,hs,hu⟩
  exact ⟨T,q,u,hT,rfl,hs.regular,ht k T q u hT hz hs hu⟩

end NBody
