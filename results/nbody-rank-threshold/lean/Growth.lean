import RankThreshold

/-!
# Bounding pair bindings at a finite endpoint

* `growth_of_binding_growth` fills `Inputs.growth` given `BindingGrowth` on each
  orbit satisfying the rank hypothesis.
* `capped_of_binding_growth` works on one orbit with within-interval derivatives.
  `capped_of_binding_hasDerivAt` takes ordinary derivatives instead.
* `bindingGrowth_of_maximizers` reduces the estimate to a single maximizing
  pair at each time, assuming uniqueness up to reversal above the threshold.
-/

open Set Filter
open scoped Topology

noncomputable section
namespace RankThreshold

variable {n d : ℕ} {m : Fin n → ℝ} {z : State n d} {x : ℝ → State n d} {T : ℝ}

/-- Maximum binding, floored at one. The empty system also has value one. -/
def B (m : Fin n → ℝ) (z : State n d) : ℝ :=
  if h : (Finset.univ : Finset (Fin n × Fin n)).Nonempty then
    max 1 (Finset.univ.sup' h fun p => binding m z p.1 p.2)
  else 1

theorem B_eq_sup' [NeZero n] (m : Fin n → ℝ) (z : State n d) :
    B m z = max 1 (Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin n × Fin n => binding m z p.1 p.2) :=
  dite_eq_left Finset.univ_nonempty

theorem one_le_B (m : Fin n → ℝ) (z : State n d) : 1 ≤ B m z := by
  unfold B
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem binding_le_B (m : Fin n → ℝ) (z : State n d) (i j : Fin n) :
    binding m z i j ≤ B m z := by
  have h : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  rw [B, dite_eq_left h]
  exact (Finset.le_sup' (f := fun p : Fin n × Fin n => binding m z p.1 p.2)
    (Finset.mem_univ (i, j))).trans (le_max_right _ _)

theorem B_le {b : ℝ} (hb : 1 ≤ b) (hp : ∀ i j, binding m z i j ≤ b) : B m z ≤ b := by
  unfold B
  split
  · exact max_le hb (Finset.sup'_le _ _ fun p _ => hp p.1 p.2)
  · exact hb

@[simp] theorem binding_self (m : Fin n → ℝ) (z : State n d) (i : Fin n) :
    binding m z i i = 0 := by simp [binding]

theorem binding_symm (m : Fin n → ℝ) (z : State n d) (i j : Fin n) :
    binding m z i j = binding m z j i := by
  unfold binding
  rw [norm_sub_rev (z.1 i), norm_sub_rev (z.2 i), mul_comm (m i) (m j), add_comm (m i)]

theorem Regular.continuousAt_binding (hz : Regular z) (m : Fin n → ℝ) (i j : Fin n) :
    ContinuousAt (fun w => binding m w i j) z := by
  by_cases h : i = j
  · subst j
    simp only [binding_self]
    exact continuousAt_const
  have hn : ‖z.1 i - z.1 j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne h))
  unfold binding
  have hq : ContinuousAt (fun w : State n d => ‖w.1 i - w.1 j‖) z := by fun_prop
  have hv : ContinuousAt (fun w : State n d => ‖w.2 i - w.2 j‖ ^ 2) z := by fun_prop
  exact (continuousAt_const.div hq hn).sub (continuousAt_const.mul hv)

theorem Regular.continuousAt_B (hz : Regular z) (m : Fin n → ℝ) :
    ContinuousAt (B m) z := by
  unfold B
  split_ifs with h
  · exact continuousAt_const.max (ContinuousAt.finset_sup'_apply
      (f := fun (p : Fin n × Fin n) w => binding m w p.1 p.2) h
      fun p _ => hz.continuousAt_binding m p.1 p.2)
  · exact continuousAt_const

/-- Above the floor, some off-diagonal ordered pair attains the maximum. -/
theorem exists_binding_eq_B (h : 1 < B m z) :
    ∃ i j, i ≠ j ∧ binding m z i j = B m z := by
  by_cases hn : (Finset.univ : Finset (Fin n × Fin n)).Nonempty
  · obtain ⟨⟨i, j⟩, _, he⟩ := Finset.exists_mem_eq_sup' hn
      (fun p : Fin n × Fin n => binding m z p.1 p.2)
    have heq : binding m z i j = B m z := by
      rw [B, dite_eq_left hn, he] at h ⊢
      exact (max_eq_right (lt_of_not_ge fun hle => h.not_ge (max_le le_rfl hle)).le).symm
    refine ⟨i, j, ?_, heq⟩
    rintro rfl
    rw [← heq, binding_self] at h
    exact one_pos.not_gt h
  · simp [B, hn] at h

/-- Both orientations of a strict maximizing edge give the same function.
The maximum thus agrees with one fixed binding on a neighbourhood. -/
theorem Regular.B_eventuallyEq_binding (hz : Regular z) {i j : Fin n}
    (hb : 1 < B m z) (hm : binding m z i j = B m z)
    (hu : ∀ k l, binding m z k l = B m z → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    B m =ᶠ[𝓝 z] (fun w => binding m w i j) := by
  have hi := hz.continuousAt_binding m i j
  have hfloor : ∀ᶠ w in 𝓝 z, 1 < binding m w i j :=
    continuousAt_const.eventually_lt hi (hb.trans_eq hm.symm)
  have hall : ∀ᶠ w in 𝓝 z, ∀ k l, binding m w k l ≤ binding m w i j := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
    rcases (binding_le_B m z k l).eq_or_lt with h | h
    · rcases hu k l h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Eventually.of_forall fun _ => le_rfl
      · exact Eventually.of_forall fun w => (binding_symm m w k l).le
    · exact ((hz.continuousAt_binding m k l).eventually_lt hi
        (h.trans_eq hm.symm)).mono fun _ hlt => hlt.le
  filter_upwards [hfloor, hall] with w hw hle
  exact le_antisymm (B_le hw.le hle) (binding_le_B _ _ _ _)

theorem Solves.B_eventuallyEq_binding {t : ℝ} (hs : Solves m x t) {i j : Fin n}
    (hb : 1 < B m (x t)) (hm : binding m (x t) i j = B m (x t))
    (hu : ∀ k l, binding m (x t) k l = B m (x t) → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    (fun s => B m (x s)) =ᶠ[𝓝 t] (fun s => binding m (x s) i j) :=
  (hs.1.B_eventuallyEq_binding hb hm hu).comp_tendsto hs.2.continuousAt

/-- The only dynamical estimate required here. Constants can depend on the orbit. -/
def BindingGrowth (m : Fin n → ℝ) (x : ℝ → State n d) (T : ℝ) : Prop :=
  ∃ B₀ C : ℝ, ∀ t ∈ uIcc 0 T \ {T}, B₀ < B m (x t) →
    ∃ v : ℝ, HasDerivWithinAt (fun s => B m (x s)) v (uIcc 0 T \ {T}) t ∧
      |v| ≤ C * B m (x t)

/-- It suffices to establish uniqueness up to reversal and control the derivative
of a maximizing pair. No differentiability of the maximum needs to be assumed. -/
theorem bindingGrowth_of_maximizers (he : FiniteEnd m z x T) {B₀ C : ℝ}
    (hp : ∀ t ∈ uIcc 0 T \ {T}, B₀ < B m (x t) →
      ∀ i j, i ≠ j → binding m (x t) i j = B m (x t) →
        (∀ k l, binding m (x t) k l = B m (x t) → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧
        ∃ v : ℝ, HasDerivAt (fun s => binding m (x s) i j) v t ∧ |v| ≤ C * B m (x t)) :
    BindingGrowth m x T := by
  refine ⟨max 1 B₀, C, ?_⟩
  intro t ht hb
  obtain ⟨h1, h0⟩ := max_lt_iff.mp hb
  obtain ⟨i, j, hij, hm⟩ := exists_binding_eq_B h1
  obtain ⟨hu, v, hv, hc⟩ := hp t ht h0 i j hij hm
  have hloc := (he.2.2.1 t ht).B_eventuallyEq_binding h1 hm hu
  exact ⟨v, (hv.congr_of_eventuallyEq hloc).hasDerivWithinAt, hc⟩

/-- Apply Grönwall after the last visit to level L. Choosing L strictly above A
ensures that the right derivative is available at that visit too. -/
theorem gronwall_above_level {f : ℝ → ℝ} {A K L : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hK : 0 ≤ K) (hL : 0 ≤ L) (hA : A < L)
    (h0 : f 0 ≤ L)
    (hd : ∀ s ∈ Ico (0 : ℝ) 1, A < f s →
      ∃ v, HasDerivWithinAt f v (Icc 0 1) s ∧ |v| ≤ K * f s) :
    f 1 ≤ L * Real.exp K := by
  by_cases h1 : f 1 ≤ L
  · exact h1.trans (le_mul_of_one_le_right hL (Real.one_le_exp_iff.mpr hK))
  have h1' := le_of_not_ge h1
  let S := Icc (0 : ℝ) 1 ∩ f ⁻¹' {L}
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc zero_le_one hf (show L ∈ Icc (f 0) (f 1) from
    ⟨h0, h1'⟩)
  obtain ⟨a, ⟨ha, hfa⟩, hlast⟩ := hc.exists_isGreatest ⟨r, hr, heq⟩
  change f a = L at hfa
  have hhigh : ∀ s ∈ Ico a 1, L ≤ f s := by
    intro s hs
    by_contra! h
    have hsub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (ha.1.trans hs.1) le_rfl
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hs.2.le (hf.mono hsub)
      (show L ∈ Icc (f s) (f 1) from ⟨h.le, h1'⟩)
    have hsa : s ≤ a := hu.1.trans (hlast (show u ∈ S from ⟨hsub hu, hue⟩))
    exact h.ne ((le_antisymm hsa hs.1) ▸ hfa)
  have hder : ∀ s ∈ Ico a 1, ∃ v, HasDerivWithinAt f v (Ici s) s ∧
      ‖v‖ ≤ K * ‖f s‖ + 0 := by
    intro s hs
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2⟩
    obtain ⟨v, hv, hb⟩ := hd s hs' (hA.trans_le (hhigh s hs))
    refine ⟨v, hv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs'), ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hL.trans (hhigh s hs)), add_zero] using hb
  choose! v hv hb using hder
  have hinit : ‖f a‖ ≤ L := by rw [hfa, Real.norm_eq_abs, abs_of_nonneg hL]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (hf.mono (Icc_subset_Icc ha.1 le_rfl)) hv hinit hb 1 (right_mem_Icc.mpr ha.2)
  have hm := gronwallBound_mono hL (le_refl (0 : ℝ)) hK (sub_le_self (1 : ℝ) ha.1)
  simpa only [gronwallBound_ε0, mul_one] using (le_abs_self (f 1)).trans (hg.trans hm)

private theorem scale_mem {s t T : ℝ} (ht : t ∈ uIcc 0 T \ {T}) (hs : s ∈ Icc (0 : ℝ) 1) :
    s * t ∈ uIcc 0 T \ {T} ∧ |t| ≤ |T| := by
  rcases le_total 0 T with hT | hT
  · rw [uIcc_of_le hT] at ht ⊢
    have hlt : s * t < T :=
      (mul_le_of_le_one_left ht.1.1 hs.2).trans_lt (lt_of_le_of_ne ht.1.2 ht.2)
    exact ⟨⟨⟨mul_nonneg hs.1 ht.1.1, hlt.le⟩, hlt.ne⟩,
      by rw [abs_of_nonneg ht.1.1, abs_of_nonneg hT]; exact ht.1.2⟩
  · rw [uIcc_of_ge hT] at ht ⊢
    have hle : t ≤ s * t := by simpa using mul_le_mul_of_nonpos_right hs.2 ht.1.2
    have hlt : T < s * t := (lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)).trans_le hle
    exact ⟨⟨⟨hlt.le, mul_nonpos_of_nonneg_of_nonpos hs.1 ht.1.2⟩, hlt.ne'⟩,
      by rw [abs_of_nonpos ht.1.2, abs_of_nonpos hT]; exact neg_le_neg ht.1.1⟩

/-- The same uniform estimate works for positive and negative endpoints. -/
theorem B_le_exp_of_growth (he : FiniteEnd m z x T) {B₀ C : ℝ}
    (hg : ∀ t ∈ uIcc 0 T \ {T}, B₀ < B m (x t) →
      ∃ v : ℝ, HasDerivWithinAt (fun s => B m (x s)) v (uIcc 0 T \ {T}) t ∧
        |v| ≤ C * B m (x t))
    {t : ℝ} (ht : t ∈ uIcc 0 T \ {T}) :
    B m (x t) ≤ max (B₀ + 1) (B m z) * Real.exp (|C| * |T|) := by
  let f := fun s : ℝ => B m (x (s * t))
  have hmap : MapsTo (fun s => s * t) (Icc (0 : ℝ) 1) (uIcc 0 T \ {T}) :=
    fun _ hs => (scale_mem ht hs).1
  have hf : ContinuousOn f (Icc 0 1) := by
    intro s hs
    obtain ⟨hr, hd⟩ := he.2.2.1 (s * t) (hmap hs)
    have hxs : ContinuousAt (fun r => x (r * t)) s :=
      hd.continuousAt.comp (f := fun r => r * t) (by fun_prop)
    exact ((hr.continuousAt_B m).comp (f := fun r => x (r * t)) hxs).continuousWithinAt
  have hinit := le_max_right (B₀ + 1) (B m z)
  have h0 : f 0 ≤ max (B₀ + 1) (B m z) := by simp [f, he.1]
  have hL := (zero_le_one.trans (one_le_B m z)).trans hinit
  have hA : B₀ < max (B₀ + 1) (B m z) :=
    lt_of_lt_of_le (lt_add_one B₀) (le_max_left _ _)
  have hc := mul_nonneg (abs_nonneg C) (abs_nonneg T)
  suffices f 1 ≤ max (B₀ + 1) (B m z) * Real.exp (|C| * |T|) by simpa [f] using this
  apply gronwall_above_level hf hc hL hA h0
  intro s hs hlarge
  have hs' := Ico_subset_Icc_self hs
  obtain ⟨v, hv, hb⟩ := hg (s * t) (hmap hs') hlarge
  have hd : HasDerivAt (fun r => r * t) t s := by simpa using (hasDerivAt_id' s).mul_const t
  refine ⟨v * t, hv.comp (h₂ := fun u => B m (x u)) (h := fun r => r * t) s
    hd.hasDerivWithinAt hmap, ?_⟩
  have hp : 0 ≤ f s := zero_le_one.trans (one_le_B _ _)
  rw [abs_mul, mul_right_comm |C|]
  exact mul_le_mul (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hp))
    (scale_mem ht hs').2 (abs_nonneg t) (mul_nonneg (abs_nonneg C) hp)

theorem capped_of_binding_growth (he : FiniteEnd m z x T) (hg : BindingGrowth m x T) :
    Capped m x T := by
  obtain ⟨B₀, C, h⟩ := hg
  exact ⟨_, fun _ ht i j _ => (binding_le_B _ _ i j).trans (B_le_exp_of_growth he h ht)⟩

theorem capped_of_binding_hasDerivAt (he : FiniteEnd m z x T) {B₀ C : ℝ}
    (hg : ∀ t ∈ uIcc 0 T \ {T}, B₀ < B m (x t) →
      ∃ v : ℝ, HasDerivAt (fun s => B m (x s)) v t ∧ |v| ≤ C * B m (x t)) :
    Capped m x T := by
  refine capped_of_binding_growth he ⟨B₀, C, ?_⟩
  intro t ht hb
  obtain ⟨v, hv, h⟩ := hg t ht hb
  exact ⟨v, hv.hasDerivWithinAt, h⟩

/-- Specialize directly to the type of the `growth` field of `Inputs`. -/
theorem growth_of_binding_growth
    (hg : ∀ (z : State n d) x T, FiniteEnd m z x T →
      2 * (n - 3) < (angular m z).rank → BindingGrowth m x T) :
    ∀ (z : State n d) x T, FiniteEnd m z x T →
      2 * (n - 3) < (angular m z).rank → Capped m x T :=
  fun z x T he hr => capped_of_binding_growth he (hg z x T he hr)

#print axioms bindingGrowth_of_maximizers
#print axioms growth_of_binding_growth
#print axioms capped_of_binding_hasDerivAt

end RankThreshold
