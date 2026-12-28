import Challenge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! From cumulative curves to rates. We choose representatives at exceptional
times too, since a positive interval of departure ranks may give a single
arrival time at the tail of an arc. -/
namespace Routing
open Traffic Set Filter MeasureTheory Topology
open scoped NNReal Interval
noncomputable section

/-- A nonnegative rate with the specified indefinite integral. -/
def integrates (r f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ r x) ∧ ∀ t, 0 ≤ t →
    IntervalIntegrable r volume 0 t ∧ (∫ x in (0:ℝ)..t, r x) = f t

def entrance (f : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < t then deriv f t else 0

def serve (A B a : ℝ → ℝ) (c d t : ℝ) : ℝ :=
  if B (t + d) < A t then c else min (a t) c

def release (A B a : ℝ → ℝ) (c d t : ℝ) : ℝ :=
  if t < d then 0 else serve A B a c d (t - d)

private theorem lip {f : ℝ → ℝ} (hf : cumulative f) :
    MonotoneOn f (Ici 0) ∧ ∃ C : ℝ≥0, LipschitzOnWith C f (Ici 0) := by
  obtain ⟨_, C, hC, h⟩ := hf
  refine ⟨fun x hx y _ hxy => sub_nonneg.mp (h x y hx hxy).1,
    ⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  simp only [Real.dist_eq]
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (h x y hx hxy).1,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (h x y hx hxy).2
  · rw [abs_of_nonneg (h y x hy hyx).1, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (h y x hy hyx).2


private theorem entrance_nn {f : ℝ → ℝ} (hf : cumulative f) (x : ℝ) :
    0 ≤ entrance f x := by
  unfold entrance
  split_ifs with hx
  · rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    exact (lip hf).1.derivWithin_nonneg
  · exact le_rfl

private def derivativeAE (f r : ℝ → ℝ) : Prop :=
  ∀ᵐ t : ℝ, 0 < t → HasDerivAt f (r t) t

private theorem entrance_ae {f : ℝ → ℝ} (hf : cumulative f) :
    derivativeAE f (entrance f) := by
  obtain ⟨C, hC⟩ := (lip hf).2
  unfold derivativeAE
  filter_upwards [hC.ae_differentiableWithinAt_of_mem_real] with t ht h
  rw [entrance, ite_eq_left h]
  exact ((ht h.le).differentiableAt (Ici_mem_nhds h)).hasDerivAt

private theorem recover {f r : ℝ → ℝ} (hf : cumulative f) (hn : ∀ t, 0 ≤ r t)
    (hr : derivativeAE f r) : integrates r f := by
  obtain ⟨C, hC⟩ := (lip hf).2
  refine ⟨hn, ?_⟩
  intro t ht
  have hc : AbsolutelyContinuousOnInterval f 0 t :=
    (hC.mono (show uIcc 0 t ⊆ Ici 0 by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
  have he : ∀ᵐ x : ℝ, x ∈ Ι (0:ℝ) t → deriv f x = r x := by
    rw [uIoc_of_le ht]
    filter_upwards [hr] with x hx hx'
    exact (hx hx'.1).deriv
  refine ⟨hc.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr he), ?_⟩
  rw [← intervalIntegral.integral_congr_ae he, hc.integral_deriv_eq_sub, hf.1, sub_zero]

private theorem flat {f : ℝ → ℝ} {t r : ℝ} (hr : r < t)
    (he : ∀ s, r ≤ s → s ≤ t → f s = f t) : entrance f t = 0 := by
  unfold entrance
  split_ifs
  · by_cases hd : DifferentiableAt ℝ f t
    · have hz : HasDerivWithinAt f 0 (Icc r t) t :=
        (hasDerivAt_const t (f t)).hasDerivWithinAt.congr_of_mem
          (fun x hx => he x hx.1 hx.2) ⟨hr.le, le_rfl⟩
      exact (uniqueDiffOn_Icc hr t ⟨hr.le, le_rfl⟩).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hz
    · exact deriv_zero_of_not_differentiableAt hd
  · rfl

variable {G : Network} {A B : G.Curves}


/-- The shifted exit derivative equals the service rate wherever both derivatives
exist. Only a local upper bound on the running minimum is needed in the busy case. -/
private theorem service_deriv (hq : queues G A B) (e : G.E)
    {r a b : ℝ} (hr : 0 < r) (ha : HasDerivAt (A e) a r)
    (hb : HasDerivAt (B e) b (r + G.delay e)) :
    b = if B e (r + G.delay e) < A e r then G.cap e else min a (G.cap e) := by
  let D := fun x => B e (x + G.delay e)
  have hd : HasDerivAt D b r := hb.comp_add_const r (G.delay e)
  have hdc : HasDerivAt (fun x => D x - G.cap e * x) (b - G.cap e) r :=
    hd.sub (by simpa using (hasDerivAt_id' r).const_mul (G.cap e))
  split_ifs with h
  · obtain ⟨s, hs, hsr, he⟩ := ((hq e).2.2.2 r hr.le).2
    have hlt : s < r := hsr.lt_of_ne (by rintro rfl; simp at he; exact h.ne he)
    have hm : IsLocalMax (fun x => D x - G.cap e * x) r := by
      filter_upwards [Ici_mem_nhds hlt] with x hx
      have hu := ((hq e).2.2.2 x (hs.trans hx)).1 s hs hx
      change B e (x + _) - _ ≤ B e (r + _) - _
      linarith only [hu, he]
    exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hdc)
  · have he := (Forever.causal hq e hr.le).antisymm (le_of_not_gt h)
    have hm : IsLocalMax (fun x => D x - A e x) r := by
      filter_upwards [Ici_mem_nhds hr] with x hx
      change B e (x + _) - _ ≤ B e (r + _) - _
      rw [he, sub_self]
      exact sub_nonpos.mpr (Forever.causal hq e hx)
    have hba := sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.sub ha))
    have hm' : AntitoneOn (fun x => D x - G.cap e * x) (Ici 0) := by
      intro x hx y _ hxy
      have hu := Forever.serviceCap hq e (add_nonneg hx (G.delayNN e))
        (add_le_add_left hxy (G.delay e))
      change B e (y + _) - _ ≤ B e (x + _) - _
      linarith only [hu]
    have hu := hm'.derivWithin_nonpos (x := r)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr), hdc.deriv] at hu
    rw [← hba, min_eq_left (sub_nonpos.mp hu)]

private theorem release_ae (hq : queues G A B) (e : G.E) :
    derivativeAE (B e) (release (A e) (B e) (entrance (A e)) (G.cap e) (G.delay e)) := by
  have ha := entrance_ae (hq e).1
  have hb := entrance_ae (hq e).2.1
  have hne : ∀ᵐ t : ℝ, t ≠ G.delay e := by simp [ae_iff]
  have ha' := (measurePreserving_sub_right volume (G.delay e)).quasiMeasurePreserving.ae ha
  unfold derivativeAE
  filter_upwards [ha', hb, hne] with t hat hbt hnt ht
  rw [release]
  split_ifs with htd
  · apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht htd] with x hx
    exact (hq e).2.2.1 x hx.1.le hx.2.le
  · have hp := sub_pos.mpr ((le_of_not_gt htd).lt_of_ne hnt.symm)
    have hd : HasDerivAt (B e) (entrance (B e) t) (t - G.delay e + G.delay e) := by
      rw [sub_add_cancel]; exact hbt ht
    have he := service_deriv hq e hp (hat hp) hd
    rw [serve, ← he]
    exact hbt ht


/-- Physical-time balance at a vertex. -/
def balance (G : Network) (A B : G.Curves) (v : G.V) (t : ℝ) : ℝ :=
  ∑ e, ((if G.tail e = v then A e t else 0) - (if G.head e = v then B e t else 0))

theorem balance_ae {a b : G.Curves}
    (ha : ∀ e, ∀ᵐ t : ℝ, 0 < t → HasDerivAt (A e) (a e t) t)
    (hb : ∀ e, ∀ᵐ t : ℝ, 0 < t → HasDerivAt (B e) (b e t) t)
    (v : G.V) :
    ∀ᵐ t : ℝ, 0 < t → HasDerivAt (balance G A B v) (balance G a b v t) t := by
  filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr hb] with t hA hB ht
  apply HasDerivAt.fun_sum (A := fun e x =>
    (if G.tail e = v then A e x else 0) - (if G.head e = v then B e x else 0))
  intro e _
  apply HasDerivAt.sub
  · by_cases he : G.tail e = v
    · simp only [he, ↓reduceIte]; exact hA e ht
    · simp only [he, ↓reduceIte]; exact hasDerivAt_const t 0
  · by_cases he : G.head e = v
    · simp only [he, ↓reduceIte]; exact hB e ht
    · simp only [he, ↓reduceIte]; exact hasDerivAt_const t 0

/-- Nonnegative entrance and exit rates recover both curves. Service is
specified pointwise, and the queue differential equation holds a.e. -/
def edgeRates (G : Network) (A B a b : G.Curves) : Prop :=
  ∀ e, integrates (a e) (A e) ∧ integrates (b e) (B e) ∧
    (∀ t, t < G.delay e → b e t = 0) ∧
    (∀ r, 0 ≤ r → b e (r + G.delay e) =
      serve (A e) (B e) (a e) (G.cap e) (G.delay e) r) ∧
    (∀ᵐ r : ℝ, 0 ≤ r → HasDerivAt (fun x => A e x - B e (x + G.delay e))
      (a e r - b e (r + G.delay e)) r)

theorem realize (hq : queues G A B) :
    ∃ a b : G.Curves, edgeRates G A B a b ∧
      (∀ e, a e = entrance (A e)) ∧
      (∀ v, ∀ᵐ t : ℝ, 0 < t → HasDerivAt (balance G A B v) (balance G a b v t) t) := by
  let a := fun e => entrance (A e)
  let b := fun e => release (A e) (B e) (a e) (G.cap e) (G.delay e)
  have ha : ∀ e, derivativeAE (A e) (a e) := fun e => entrance_ae (hq e).1
  have hb : ∀ e, derivativeAE (B e) (b e) := fun e => release_ae hq e
  refine ⟨a, b, ?_, fun _ => rfl, balance_ae ha hb⟩
  intro e
  have hn := entrance_nn (hq e).1
  refine ⟨recover (hq e).1 hn (ha e), recover (hq e).2.1 ?_ (hb e), ?_, ?_, ?_⟩
  · intro t
    dsimp [b, release, serve]
    split_ifs
    · exact le_rfl
    · exact (G.capPos e).le
    · exact le_min (hn _) (G.capPos e).le
  · intro t ht
    exact ite_eq_left ht
  · intro r hr
    simp [b, release, not_lt.mpr (le_add_of_nonneg_left hr : G.delay e ≤ r + G.delay e)]
  · have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have hd := (measurePreserving_add_right volume (G.delay e)).quasiMeasurePreserving.ae (hb e)
    filter_upwards [ha e, hd, hne] with r hA hB hnr hr
    have hp := hr.lt_of_ne hnr.symm
    exact (hA hp).sub ((hB (add_pos_of_pos_of_nonneg hp (G.delayNN e))).comp_add_const r _)


/-- Recover a source rate bounded pointwise by u from the increment bound.
Off the differentiability set the chosen value is zero. -/
theorem source_rate {S : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hz : S 0 = 0)
    (hs : ∀ x y, 0 ≤ x → x ≤ y → 0 ≤ S y - S x ∧ S y - S x ≤ u * (y-x)) :
    ∃ s, integrates s S ∧ (∀ t, s t ≤ u) ∧
      (∀ᵐ t : ℝ, 0 < t → HasDerivAt S (s t) t) := by
  have hc : cumulative S := ⟨hz, u, hu, hs⟩
  have hd := entrance_ae hc
  refine ⟨entrance S, recover hc (entrance_nn hc) hd, ?_, hd⟩
  intro t
  unfold entrance
  split_ifs with ht
  · by_cases h : DifferentiableAt ℝ S t
    · have hanti : AntitoneOn (fun x => S x - u * x) (Ici 0) := by
        intro x hx y _ hxy
        linarith only [(hs x y hx hxy).2]
      have hder : HasDerivAt (fun x => S x - u * x) (deriv S t - u) t :=
        h.hasDerivAt.sub (by simpa using (hasDerivAt_id' t).const_mul u)
      have ha := hanti.derivWithin_nonpos (x := t)
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), hder.deriv] at ha
      exact sub_nonpos.mp ha
    · rwa [deriv_zero_of_not_differentiableAt h]
  · exact hu

/-- Equilibrium rates on the specified curves and labels. The sink receives
its first unit at time one. The departure rule holds at every rank. -/
def equilibrium (G : Network) (A B : G.Curves) (L : G.V → ℝ → ℝ) (a b : G.Curves) : Prop :=
  queues G A B ∧ edgeRates G A B a b ∧
  (∀ v, v ≠ G.dst → ∀ᵐ t : ℝ, 0 ≤ t →
    balance G a b v t = if v = G.src then G.rate else 0) ∧
  (∀ t, 0 ≤ t → t ≤ 1 → (∑ e, if G.head e = G.dst then B e t else 0) = t) ∧
  (∀ v, ContinuousOn (L v) (Ici 0) ∧ MonotoneOn (L v) (Ici 0)) ∧
  ∀ z : ℝ, 0 ≤ z →
    L G.src z = z / G.rate ∧ (z ≤ 1 → L G.dst z = z) ∧
    (∀ v, G.Reaches A B (z / G.rate) v (L v z) ∧
      ∀ t, G.Reaches A B (z / G.rate) v t → L v z ≤ t) ∧
    (∀ v, v ≠ G.src → ∃ e, G.head e = v ∧
      L v z = exitTime G A B e (L (G.tail e) z)) ∧
    ∀ e, L (G.head e) z ≤ exitTime G A B e (L (G.tail e) z) ∧
      (0 < a e (L (G.tail e) z) → L (G.head e) z = exitTime G A B e (L (G.tail e) z))

private theorem last_arc {d : ℝ} {v : G.V} {x : ℝ}
    (h : G.Reaches A B d v x) (hv : v ≠ G.src) :
    ∃ e r, G.head e = v ∧ G.Reaches A B d (G.tail e) r ∧ x = exitTime G A B e r := by
  cases h with
  | start => exact (hv rfl).elim
  | @step e r h => exact ⟨e, r, rfl, h, rfl⟩

theorem rates (G : Network) {A B : G.Curves} {L : G.V → ℝ → ℝ}
    (h : continuingOn G A B L) : ∃ a b, equilibrium G A B L a b := by
  obtain ⟨hq, hc, ht, hL, hz⟩ := h
  obtain ⟨a, b, he, ha, hd⟩ := realize hq
  refine ⟨a, b, hq, he, ?_, ht, hL, ?_⟩
  · intro v hv
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hd v, hne] with t hD hnt h0
    have hp := h0.lt_of_ne hnt.symm
    apply (hD hp).unique
    split_ifs with hs
    · have hu : HasDerivAt (fun x => G.rate * x) G.rate t := by
        simpa using (hasDerivAt_id' t).const_mul G.rate
      apply hu.congr_of_eventuallyEq
      filter_upwards [Ici_mem_nhds hp] with x hx
      exact (hc x hx v hv).trans (ite_eq_left hs)
    · apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ici_mem_nhds hp] with x hx
      exact (hc x hx v hv).trans (ite_eq_right hs)
  · intro z h0
    obtain ⟨hs, hd', hreach, harc⟩ := hz z h0
    have hu (e : G.E) : L (G.head e) z ≤ exitTime G A B e (L (G.tail e) z) :=
      (hreach _).2 _ (.step (e := e) (hreach _).1)
    refine ⟨hs, hd', hreach, ?_, fun e => ⟨hu e, ?_⟩⟩
    · intro v hv
      obtain ⟨e, r, rfl, hr, heq⟩ := last_arc (hreach v).1 hv
      refine ⟨e, rfl, (hu e).antisymm ?_⟩
      rw [heq]
      exact Forever.fifo hq e
        ((div_nonneg h0 G.ratePos.le).trans (Forever.path_lb hq
          (div_nonneg h0 G.ratePos.le) (hreach _).1)) ((hreach _).2 r hr)
    · intro hp
      apply (hu e).eq_of_not_lt
      intro hlt
      obtain ⟨r, hr, heq⟩ := (harc e).2 hlt
      rw [ha e, flat hr heq] at hp
      exact lt_irrefl _ hp

/-- info: 'Routing.rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Routing.rates

end
end Routing
