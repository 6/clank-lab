import Flight.Jacobi
import Flight.Occupation

/-!
# Outgoing states and their rate

The supremum ranges over all ordered triples satisfying the closest-pair
test, hence also dominates any fixed label tie-break. It does not require a
measurable choice of a trajectory. Finiteness of the forward lifetime is a
condition on the orbit, not a test on this state window.
-/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal Topology

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  (c C v : ℝ)

def outerBounds (d : Triple n) (q u : Config (Fin n)) : Prop :=
  ‖d.cm hm q‖ ≤ C * v ∧ ‖d.cm hm u‖ ≤ C * v ∧
  ∀ i, d.Outside i → ‖q i‖ ≤ C * v ∧ ‖u i‖ ≤ C * v

def outgoing (d : Triple n) (z : FullPhase (Fin n)) : Prop :=
  d.Closest z.1 ∧
  0 < radial d hm z.1 z.2 ∧
  s n v ≤ d.S hm z.1 ∧ d.S hm z.1 ≤ 2 * s n v ∧
  d.Qge hm z.1 (qScale n v) ∧
  (∀ i j, |d.spin hm z.1 z.2 i j| ≤ C * lam n v) ∧
  outerBounds hm C v d z.1 z.2 ∧
  d.e hm z.1 z.2 ≤ -(c * v^2) ∧
  c * speedCut v ≤ ‖d.p hm z.2‖ ∧ ‖d.p hm z.2‖ ≤ C * v

def rate (z : FullPhase (Fin n)) : ℝ≥0∞ :=
  ⨆ d : Triple n, {x | outgoing hm c C v d x}.indicator
    (fun x => ENNReal.ofReal (weight (s n v) v ‖d.p hm x.2‖)) z

lemma le_rate {d : Triple n} {z : FullPhase (Fin n)} (h : outgoing hm c C v d z) :
    ENNReal.ofReal (weight (s n v) v ‖d.p hm z.2‖) ≤ rate hm c C v z := by
  unfold rate
  apply le_iSup_of_le d
  rw [indicator_of_mem (show z ∈ {x | outgoing hm c C v d x} from h)]

omit [Setting] in
private lemma meas_all {X : Type*} [MeasurableSpace X] {ι : Sort*} [Countable ι]
    {p : X → ι → Prop} (h : ∀ i, MeasurableSet {x | p x i}) :
    MeasurableSet {x | ∀ i, p x i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

omit [Setting] in
private lemma meas_and {X : Type*} [MeasurableSpace X] {p q : X → Prop}
    (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := hp.inter hq

lemma measurable_outgoing (d : Triple n) :
    MeasurableSet {z | outgoing hm c C v d z} := by
  unfold outgoing Triple.Closest Triple.Qge outerBounds
  simp only [Triple.S, Triple.Ssq, Triple.e, binding, PairMass.energy, newton, Triple.spin,
    radial, Triple.px, Triple.p, Triple.y, Triple.x, Triple.cm, Triple.g, PairMass.center]
  repeat' first
    | apply meas_and
    | (apply meas_all; intro i)
    | apply measurableSet_lt
    | apply measurableSet_le
  all_goals fun_prop

omit [Setting] in
private lemma triple_countable : Countable (Triple n) := by
  apply Function.Injective.countable (f := fun d : Triple n => (d.i, d.j, d.k))
  rintro ⟨i,j,k,_,_,_⟩ ⟨i',j',k',_,_,_⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem measurable_rate : Measurable (rate hm c C v) := by
  let : Countable (Triple n) := triple_countable
  unfold rate
  apply Measurable.iSup
  intro d
  apply Measurable.indicator _ (measurable_outgoing hm c C v d)
  simp only [weight, Triple.p, Triple.y, Triple.g, PairMass.center]
  fun_prop

lemma rate_le {z : FullPhase (Fin n)} {B : ℝ≥0∞}
    (h : ∀ d : Triple n, outgoing hm c C v d z →
      ENNReal.ofReal (weight (s n v) v ‖d.p hm z.2‖) ≤ B) : rate hm c C v z ≤ B := by
  apply iSup_le
  intro d
  by_cases hd : z ∈ {x | outgoing hm c C v d x}
  · rw [indicator_of_mem hd]
    exact h d hd
  rw [indicator_of_notMem hd]
  exact bot_le

lemma shell_payment {d : Triple n} {z : FullPhase (Fin n)} {w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (h : outgoing hm c C v d z)
    (hp : w / 2 ≤ ‖d.p hm z.2‖) :
    ENNReal.ofReal (weight (s n v) v (w/2)) ≤ rate hm c C v z :=
  (ENNReal.ofReal_le_ofReal (weight_mono (Real.rpow_pos_of_pos hv _) hv
    (by positivity) hp)).trans (le_rate hm c C v h)

/-- Apply on the *same* orbit at all dyadic scales. The spatial majorant
only has to dominate on the relevant orbit. This is where the finite-ending
condition can be used to exclude escaping states. -/
theorem departure_on_orbit {T τ r : ℝ} {G : ℝ → FullPhase (Fin n) → ℝ≥0∞}
    {q u : ℝ → Config (Fin n)} (hτ : τ ∈ Ioc 0 T)
    (hq : Regular m q u (Ico 0 τ)) (hz : (q 0, u 0) ∉ tailBad m T G r v)
    (hv : 0 < v) (hr : r < 0) (j : ℕ)
    (hg : ∀ t ∈ Ico 0 τ, ∀ d : Triple n, outgoing hm c C (scale v j) d (q t, u t) →
      ENNReal.ofReal (weight (s n (scale v j)) (scale v j) ‖d.p hm (u t)‖) ≤
      G (scale v j) (q t, u t)) :
    (∫⁻ t in Ico 0 τ, rate hm c C (scale v j) (q t, u t)) ≤
      ENNReal.ofReal (v ^ (r/3)) :=
  (setLIntegral_mono' measurableSet_Ico (fun t ht => rate_le _ _ _ _ (hg t ht))).trans
    (full_integral_le hτ hq hz hv hr j)

end SixSeven.Flight
