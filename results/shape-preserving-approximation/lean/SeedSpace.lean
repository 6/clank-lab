import Primitives

/- Building points and approaching open sets via the q-th derivative. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KLPS

variable {α : Type} {l : Filter α} {f g : α → Fn} {u v : Fn}

def Approaches (l : Filter α) (f : α → Fn) (u : Fn) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ I, |f i x - u x| ≤ ε

lemma Approaches.congr (h : Approaches l f u) (he : ∀ᶠ i in l, EqOn (f i) (g i) I)
    (hu : EqOn u v I) : Approaches l g v := by
  intro ε hε
  filter_upwards [h ε hε, he] with i hi ei x hx
  rw [← ei hx, ← hu hx]
  exact hi x hx

lemma Approaches.add (h : Approaches l f u) (hg : Approaches l g v) :
    Approaches l (fun i => f i + g i) (u+v) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), hg _ (half_pos hε)] with i hi hj x hx
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hi x hx) (hj x hx)).trans (by linarith))

lemma Approaches.prim (h : Approaches l f u) (hf : ∀ i, Continuous (f i))
    (hu : Continuous u) (b : ℕ) :
    Approaches l (fun i => KLPS.prim b (f i)) (KLPS.prim b u) := by
  intro ε hε
  filter_upwards [h (ε / 2^b) (by positivity)] with i hi x hx
  have e := prim_bound (f := f i - u) hi b x hx
  rw [prim_sub (hf i) hu, Pi.sub_apply, mul_div_cancel₀ _ (by positivity)] at e
  exact e

lemma Approaches.to_ci {a : α → CI} {c : CI} (h : Approaches l f u)
    (hf : ∀ i, EqOn (f i) (extI (a i)) I) (hu : EqOn u (extI c) I) :
    Tendsto a l (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with i hi
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr ?_) (half_lt_self hε)
  intro x
  have e := hi x x.property
  rw [hf i x.property, hu x.property, extI_apply, extI_apply] at e
  exact Real.dist_eq _ _ ▸ e

lemma extI_eq {a : CI} {u : Fn} (h : ∀ x : ↥I, u x = a x) : EqOn u (extI a) I :=
  fun x hx => (h ⟨x,hx⟩).trans (extI_apply a ⟨x,hx⟩).symm

def plot (q : ℕ) (u : Fn) (hu : Global u) : Tower :=
  fun j => ⟨fun x => iteratedDeriv j (prim q u) x,
    ((hu.prim q).jet j).continuous.comp continuous_subtype_val⟩

lemma plot_jet (q : ℕ) (hu : Global u) (j : ℕ) :
    EqOn (iteratedDeriv j (prim q u)) (extI (plot q u hu j)) I := extI_eq fun _ => rfl

lemma plot_top (q : ℕ) (hu : Global u) (j : ℕ) :
    EqOn (iteratedDeriv j u) (extI (plot q u hu (q+j))) I := by
  have h := plot_jet q hu (q+j)
  rw [prim_high hu.continuous (by omega), Nat.add_sub_cancel_left] at h
  exact h

lemma plot_mem (q : ℕ) (hu : Global u) (hn : ∀ x ∈ I, 0 ≤ u x)
    (hz : ∀ x ∈ I, |x| ≤ radius → u x = 0) : plot q u hu ∈ cone q := by
  have h₀ := plot_top q hu 0
  rw [Nat.add_zero, iteratedDeriv_zero] at h₀
  have he : (-1 : ℝ) ∈ I := ⟨le_rfl,ends⟩
  refine ⟨?_,?_,fun x => (h₀ x.property) ▸ hn x x.property,
    fun x hx => (h₀ x.property) ▸ hz x x.property hx⟩
  · intro j x
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (-1 : ℝ)) (b := (x : ℝ)) (fun t _ => (hu.prim q).step j t)
      (((hu.prim q).jet (j+1)).continuous.intervalIntegrable _ _)
    rw [← plot_jet q hu j x.property, ← plot_jet q hu j he, J,
      ← intervalIntegral.integral_congr (show EqOn (iteratedDeriv (j+1) (prim q u))
        (extI (plot q u hu (j+1))) (uIcc (-1) x) from
        (plot_jet q hu _).mono (interval_in_I x.property)), e]
    ring
  intro j hj
  rw [← plot_jet q hu j he, prim_low hu.continuous hj.le]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q-j ≠ 0)
  rw [hk, prim_succ, J, intervalIntegral.integral_same]

lemma cone_low {q : ℕ} {a : Tower} (ha : a ∈ cone q) {j : ℕ} (hj : j ≤ q) :
    EqOn (prim (q-j) (extI (a q))) (extI (a j)) I := by
  induction hj using Nat.decreasingInduction with
  | self => simp [Set.EqOn]
  | of_succ j hj ih =>
    intro x hx
    rw [show q-j = q-(j+1)+1 by omega, prim_succ, ha.1 j ⟨x,hx⟩, ha.2.1 j hj, zero_add]
    exact intervalIntegral.integral_congr (ih.mono (interval_in_I hx))

lemma plot_tendsto {q : ℕ} {a : Tower} (ha : a ∈ cone q) (hf : ∀ i, Global (f i))
    (h : ∀ j, Approaches l (fun i => iteratedDeriv j (f i)) (extI (a (q+j)))) :
    Tendsto (fun i => plot q (f i) (hf i)) l (𝓝 a) := by
  apply tendsto_pi_nhds.mpr
  intro j
  rcases le_total q j with hq | hj
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
    exact (h j).to_ci (fun i => plot_top q (hf i) _) (fun _ _ => rfl)
  have h₀ := h 0
  simp only [iteratedDeriv_zero, Nat.add_zero] at h₀
  refine (h₀.prim (fun i => (hf i).continuous) (extI_cont _) (q-j)).to_ci ?_ (cone_low ha hj)
  intro i
  rw [← prim_low (hf i).continuous hj]
  exact plot_jet q (hf i) j

end KLPS

#print axioms KLPS.plot_tendsto
