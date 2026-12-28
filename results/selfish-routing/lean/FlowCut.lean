import Reduction

/-! Reachability and circulation removal for a single unit flow.
The restriction depends only on the flow, so it works for all labels at once. -/

namespace Traffic.FlowCut
noncomputable section
open Finset
open scoped Classical

inductive Used (G : Network) (w : G.E → ℝ) : G.V → Prop
  | start : Used G w G.src
  | step {e : G.E} : Used G w (G.tail e) → 0 < w e → Used G w (G.head e)

def trimmed (G : Network) (w : G.E → ℝ) (e : G.E) : ℝ :=
  if Used G w (G.tail e) then w e else 0

variable {G : Network} {w : G.E → ℝ}

private theorem pairing (f : G.E → ℝ) (L : G.V → ℝ) :
    ∑ e, f e * (L (G.head e) - L (G.tail e)) =
      -(∑ v, G.div f v * L v) := by
  simp only [Network.div, sum_mul]
  rw [sum_comm (s := (univ : Finset G.V)), ← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  simp [sub_mul, ite_mul, sum_sub_distrib, mul_sub]

/-- The sink is reachable and the total inflow from outside is zero. -/
theorem cut (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v) :
    Used G w G.dst ∧
    (∑ e, if ¬ Used G w (G.tail e) ∧ Used G w (G.head e) then w e else 0) = 0 := by
  let I : G.V → ℝ := fun v => if Used G w v then 1 else 0
  have h : (∑ e, if ¬ Used G w (G.tail e) ∧ Used G w (G.head e) then w e else 0) =
      I G.dst - 1 := by
    calc
      _ = ∑ e, w e * (I (G.head e) - I (G.tail e)) := by
        apply sum_congr rfl
        intro e _
        rcases (hw e).eq_or_lt with he | he
        · simp [← he]
        by_cases ht : Used G w (G.tail e)
        · simp [I, ht, Used.step ht he]
        · by_cases hh : Used G w (G.head e) <;> simp [I, ht, hh]
      _ = I G.dst - 1 := by
        rw [pairing (G := G)]
        simp only [hd, Network.flux, sub_mul, ite_mul, sum_sub_distrib]
        simp [I, Used.start]
  have hn : 0 ≤ I G.dst - 1 := by
    rw [← h]
    exact sum_nonneg fun e _ => ite_nonneg (hw e) le_rfl
  have ht : Used G w G.dst := by
    by_contra hf
    simp [I, hf] at hn
    exact one_pos.not_ge hn
  exact ⟨ht, by simpa [I, ht] using h⟩

theorem used_dst (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v) :
    Used G w G.dst :=
  (cut hw hd).1

/-- A positive edge cannot cross the cut in either direction. -/
theorem used_iff (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v)
    {e : G.E} (he : 0 < w e) : Used G w (G.tail e) ↔ Used G w (G.head e) := by
  refine ⟨fun h => Used.step h he, fun hh => ?_⟩
  by_contra ht
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun i _ => ite_nonneg (hw i) le_rfl)).mp (cut hw hd).2 e (mem_univ e)
  rw [ite_eq_left ⟨ht, hh⟩] at hz
  exact he.ne' hz

theorem trimmed_eq {e : G.E} (ht : Used G w (G.tail e)) : trimmed G w e = w e :=
  ite_eq_left ht

theorem trimmed_nonneg (hw : ∀ e, 0 ≤ w e) (e : G.E) : 0 ≤ trimmed G w e :=
  ite_nonneg (hw e) le_rfl

theorem trimmed_le (hw : ∀ e, 0 ≤ w e) (e : G.E) : trimmed G w e ≤ w e := by
  unfold trimmed
  split
  · exact le_rfl
  · exact hw e

theorem trimmed_pos {e : G.E} (he : 0 < trimmed G w e) :
    Used G w (G.tail e) ∧ Used G w (G.head e) := by
  have ht : Used G w (G.tail e) := by
    by_contra h
    simp [trimmed, h] at he
  rw [trimmed_eq ht] at he
  exact ⟨ht, Used.step ht he⟩

theorem div_trimmed (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v)
    (v : G.V) : G.div (trimmed G w) v = G.div w v := by
  -- Either endpoint gives the same restriction on a nonzero edge.
  have hh (e : G.E) : trimmed G w e = if Used G w (G.head e) then w e else 0 := by
    rcases (hw e).eq_or_lt with he | he
    · simp [trimmed, ← he]
    · simp only [trimmed, used_iff hw hd he]
  have h : G.div (trimmed G w) v = if Used G w v then G.div w v else 0 := by
    unfold Network.div
    split <;> rename_i hv
    · apply sum_congr rfl
      intro e _
      congr 1
      · by_cases ht : G.tail e = v <;> simp [trimmed, ht, hv]
      · by_cases he : G.head e = v <;> simp [hh e, he, hv]
    · apply sum_eq_zero
      intro e _
      rw [show (if G.tail e = v then trimmed G w e else 0) = 0 by
        by_cases ht : G.tail e = v <;> simp [trimmed, ht, hv]]
      by_cases he : G.head e = v <;> simp [hh e, he, hv]
  rw [h]
  split
  · rfl
  · rename_i hv
    have hs : v ≠ G.src := fun h => hv (h.symm ▸ Used.start)
    have ht : v ≠ G.dst := fun h => hv (h.symm ▸ used_dst hw hd)
    simp [hd, Network.flux, hs, ht]

theorem trimmed_flux (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v)
    (v : G.V) : G.div (trimmed G w) v = G.flux 1 v :=
  (div_trimmed hw hd v).trans (hd v)

/-- Every monotone label is constant along each discarded positive edge. -/
theorem flat_of_not_used (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v)
    {L : G.V → ℝ} (hL : ∀ e, 0 < w e → L (G.tail e) ≤ L (G.head e))
    {e : G.E} (he : 0 < w e) (ht : ¬ Used G w (G.tail e)) :
    L (G.head e) = L (G.tail e) := by
  -- Equal divergences make the pairing with the removed flow vanish.
  have hz : ∑ i, (w i - trimmed G w i) * (L (G.head i) - L (G.tail i)) = 0 := by
    simp only [sub_mul, sum_sub_distrib, pairing (G := G), div_trimmed hw hd, sub_self]
  have hn (i : G.E) : 0 ≤ (w i - trimmed G w i) * (L (G.head i) - L (G.tail i)) := by
    rcases (hw i).eq_or_lt with hi | hi
    · simp [trimmed, ← hi]
    · exact mul_nonneg (sub_nonneg.mpr (trimmed_le hw i)) (sub_nonneg.mpr (hL i hi))
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz e (mem_univ e)
  rw [trimmed, ite_eq_right ht, sub_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left he.ne')

theorem used_of_strict (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v)
    {L : G.V → ℝ} (hL : ∀ e, 0 < w e → L (G.tail e) ≤ L (G.head e))
    {e : G.E} (he : 0 < w e) (hlt : L (G.tail e) < L (G.head e)) :
    Used G w (G.tail e) := by
  by_contra ht
  exact hlt.ne' (flat_of_not_used hw hd hL he ht)

theorem trimmed_of_strict (hw : ∀ e, 0 ≤ w e) (hd : ∀ v, G.div w v = G.flux 1 v)
    {L : G.V → ℝ} (hL : ∀ e, 0 < w e → L (G.tail e) ≤ L (G.head e))
    {e : G.E} (he : 0 < w e) (hlt : L (G.tail e) < L (G.head e)) :
    trimmed G w e = w e :=
  trimmed_eq (used_of_strict hw hd hL he hlt)

end
end Traffic.FlowCut

#print axioms Traffic.FlowCut.cut
#print axioms Traffic.FlowCut.used_dst
#print axioms Traffic.FlowCut.used_iff
#print axioms Traffic.FlowCut.trimmed_eq
#print axioms Traffic.FlowCut.trimmed_nonneg
#print axioms Traffic.FlowCut.trimmed_le
#print axioms Traffic.FlowCut.trimmed_pos
#print axioms Traffic.FlowCut.div_trimmed
#print axioms Traffic.FlowCut.trimmed_flux
#print axioms Traffic.FlowCut.flat_of_not_used
#print axioms Traffic.FlowCut.used_of_strict
#print axioms Traffic.FlowCut.trimmed_of_strict
