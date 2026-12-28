import RankExit

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

theorem Curve.continuous {U X f : ℝ → ℝ} {c : ℝ} (h : Curve U X f c) (hc : 0 ≤ c) :
    Continuous f := by
  have d (x y) (hxy : x ≤ y) : dist (f y) (f x) ≤ c * dist y x := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (h.cap x y hxy).1,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (h.cap x y hxy).2
  have lip : LipschitzWith ⟨c, hc⟩ f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rcases le_total y x with hxy | hxy
    · exact d y x hxy
    rw [dist_comm, dist_comm x y]
    exact d x y hxy
  exact lip.continuous

namespace World
variable {p : ℝ → Point G} {A B : G.Curves}
    (h : World p) (k : Physical p A B) (e : G.E)
include h k

theorem busy {s : ℝ} (hs : B e (s + G.delay e) < A e s) :
    ∃ x, 0 ≤ x ∧ x < s ∧
      B e (x + G.delay e) - G.cap e*x = B e (s + G.delay e) - G.cap e*s := by
  have h0 : (p 0).L (G.tail e) ≤ s := by
    by_contra! ht
    rw [h.before k e ht.le, (k.inArc e).early s ht.le] at hs
    exact lt_irrefl _ hs
  obtain ⟨a, ha, eq⟩ := h.inverse (G.head e) _
    ((h.init.free e).trans (add_le_add h0 (le_refl (G.delay e))))
  have hB : B e (s + G.delay e) = (p a).X e := by
    rw [← eq]; exact (k.outArc e).rank a ha
  have ht : (p a).L (G.tail e) < s := by
    by_contra! hm
    rw [hB, ← (k.inArc e).rank a ha] at hs
    exact (not_le_of_gt hs) ((k.inArc e).mono hm)
  have hf := h.lateHead k e ha ((add_lt_add_left ht (G.delay e)).trans_eq eq.symm)
  rw [eq] at hf
  exact ⟨_, h.nn ha (G.tail e), ht, by linarith only [hf, hB]⟩

theorem minimum (t : ℝ) (ht : 0 ≤ t) :
    ∃ a, 0 ≤ a ∧ a ≤ t ∧ B e (t+G.delay e) = A e a + G.cap e*(t-a) := by
  let f := fun s => B e (s + G.delay e) - G.cap e*s
  have hf : Continuous f := (((k.outArc e).continuous (G.capPos e).le).comp
    (continuous_id.add continuous_const)).sub (continuous_const.mul continuous_id)
  have hc : IsCompact (Icc 0 t ∩ {s | f s = f t}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨s, ⟨⟨hs, hst⟩, eq⟩, low⟩ := hc.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  have hz : B e (s + G.delay e) = A e s := by
    refine (h.order k e s).eq_or_lt.resolve_right fun hb => ?_
    obtain ⟨x, hx, hxs, hx'⟩ := h.busy k e hb
    exact (not_le_of_gt hxs) (low (show x ∈ _ from
      ⟨⟨hx, hxs.le.trans hst⟩, hx'.trans eq⟩))
  change B e (s+G.delay e) - G.cap e*s = B e (t+G.delay e) - G.cap e*t at eq
  exact ⟨s, hs, hst, by linarith only [eq, hz]⟩

theorem service : G.Service A B := by
  intro i
  refine ⟨(k.inArc i).cum, (k.outArc i).cum, ?_, fun t ht => ⟨?_, h.minimum k i t ht⟩⟩
  · intro t _ ht
    simpa only [sub_add_cancel] using h.before k i
      ((sub_nonpos.mpr ht).trans (h.nn le_rfl (G.tail i)))
  intro a _ hat
  have u := ((k.outArc i).cap _ _ (add_le_add hat (le_refl (G.delay i)))).2
  linarith only [u, h.order k i a]

end World

end
end Traffic.Forever

#print axioms Traffic.Forever.World.busy
#print axioms Traffic.Forever.World.minimum
#print axioms Traffic.Forever.World.service
