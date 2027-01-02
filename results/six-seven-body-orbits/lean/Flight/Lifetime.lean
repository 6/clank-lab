import Common.Ending

/-! # The common forward orbit until the supremum of regular times

The splice at zero follows NBody.Lifetime (adapted from Tanaka,
TruthMines/FiveBody). It gives genuine two-sided derivatives even there.
No regularity at the lifetime itself is used. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter
open scoped Topology

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T : ℝ} {z : FullPhase (Fin n)}

include hm

lemma reach_further {a : ℝ} (ha : 0 ≤ a) (h : Reaches m z a) :
    ∃ b > a, Reaches m z b := by
  obtain ⟨q,u,h₀,hr⟩ := h
  obtain ⟨r,hr',hs⟩ := initial_gap (hr.free a (right_mem_Icc.mpr ha))
  obtain ⟨δ,hδ,he⟩ := uniform_time hm hr' (norm_nonneg (u a))
  obtain ⟨x,y,hi,hxy⟩ := he a (q a,u a) hs le_rfl
  exact ⟨a+δ,by linarith,splice a q x,splice a u y,by simp [splice,ha,h₀],
    hr.append hxy hi.symm⟩

theorem lifetime (hM : 0 < M) (hz : z ∈ Ending m M T) :
    ∃ L ∈ Ioc 0 T, ¬ Reaches m z L ∧ ∃ q u : ℝ → Config (Fin n),
      (q 0,u 0) = z ∧ Regular m q u (Ico 0 L) := by
  let S := {t : ℝ | 0 ≤ t ∧ Reaches m z t}
  have bound : T ∈ upperBounds S := by
    rintro a ⟨_,q,u,h₀,hr⟩
    exact le_of_not_gt fun h => hz.2 ⟨q,u,h₀,hr.mono (Icc_subset_Icc_right h.le)⟩
  have hb : BddAbove S := ⟨T,bound⟩
  obtain ⟨a,ha,har⟩ := reach_further hm le_rfl
    (reaches_zero hm (Separated.free hz.1.2 (one_div_pos.mpr hM)))
  have ha' : a ∈ S := ⟨ha.le,har⟩
  have hp := ha.trans_le (le_csSup hb ha')
  refine ⟨sSup S,⟨hp,csSup_le ⟨a,ha'⟩ bound⟩,?_,?_⟩
  · intro h
    obtain ⟨b,hb',hbr⟩ := reach_further hm hp.le h
    exact hb'.not_ge (le_csSup hb (show b ∈ S from ⟨hp.le.trans hb'.le,hbr⟩))
  obtain ⟨q,u,h₀,hr⟩ := har
  let f := splice 0 (fun s => (q s,u s)) (path m z)
  have he (t : ℝ) (ht : t ∈ Ico 0 (sSup S)) :
      ∃ (x y : ℝ → Config (Fin n)), f =ᶠ[𝓝 t] (fun s => (x s,y s)) ∧ Regular m x y {t} := by
    rcases ht.1.eq_or_lt with h'|h'
    · subst t
      refine ⟨q,u,?_,hr.mono (singleton_subset_iff.mpr (left_mem_Icc.mpr ha.le))⟩
      filter_upwards [eventually_lt_nhds ha] with s hs
      unfold f splice
      split
      · rfl
      · rename_i hn
        exact hr.on_path hm h₀ ⟨le_of_not_ge hn,hs.le⟩
    obtain ⟨b,⟨_,x,y,h₁,h₂⟩,hb'⟩ := exists_lt_of_lt_csSup ⟨a,ha'⟩ ht.2
    refine ⟨x,y,?_,h₂.mono (singleton_subset_iff.mpr ⟨ht.1,hb'.le⟩)⟩
    filter_upwards [eventually_gt_nhds h',eventually_lt_nhds hb'] with s hs hs'
    rw [show f s = path m z s from ite_eq_right hs.not_ge]
    exact h₂.on_path hm h₁ ⟨hs.le,hs'.le⟩
  refine ⟨fun t => (f t).1,fun t => (f t).2,by simp [f,splice,h₀],?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact (hxy.position t rfl).congr_of_eventuallyEq (hf.mono fun _ h' => congrArg Prod.fst h')
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact (hxy.velocity t rfl).congr_of_eventuallyEq (hf.mono fun _ h' => congrArg Prod.snd h')
  · intro t ht
    obtain ⟨x,y,hf,hxy⟩ := he t ht
    rw [hf.eq_of_nhds]
    exact hxy.free t rfl

end SixSeven.Flight
