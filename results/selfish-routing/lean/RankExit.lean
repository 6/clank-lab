import TimeMap

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

theorem Curve.mono {U X f : ℝ → ℝ} {c : ℝ} (h : Curve U X f c) : Monotone f :=
  fun s t hst => sub_nonneg.mp (h.cap s t hst).1

namespace World
variable {p : ℝ → Point G} {A B : G.Curves}
    (h : World p) (k : Physical p A B) (e : G.E)
include h k

/-- If the head is early, no additional ranks can get out before
the free arrival of this rank. -/
theorem earlyHead {z : ℝ} (hz : 0 ≤ z)
    (hf : (p z).L (G.head e) ≤ (p z).L (G.tail e) + G.delay e) :
    B e ((p z).L (G.tail e) + G.delay e) = (p z).X e := by
  rcases hf.eq_or_lt with he | he
  · rw [← he]; exact (k.outArc e).rank z hz
  obtain ⟨b, hb, eq⟩ := h.inverse (G.head e) _
    (((h.mono le_rfl hz).mono _).trans hf)
  have hzb : z ≤ b := le_of_not_gt fun h' =>
    (not_lt_of_ge ((h.mono hb h'.le).mono (G.head e))) (he.trans_eq eq.symm)
  have u := (h.mono hz hzb).bound e
  have v := u.hi
  rw [max_eq_right hf, eq, sub_self, max_self, mul_zero] at v
  rw [← eq, (k.outArc e).rank b hb]
  exact sub_eq_zero.mp (le_antisymm v u.nn)

/-- A late label forces saturation all the way from the free
arrival to the head label, even when some labels have flat parts. -/
theorem lateHead {z : ℝ} (hz : 0 ≤ z)
    (hf : (p z).L (G.tail e) + G.delay e < (p z).L (G.head e)) :
    (p z).X e - B e ((p z).L (G.tail e) + G.delay e) =
      G.cap e * ((p z).L (G.head e) - ((p z).L (G.tail e) + G.delay e)) := by
  obtain ⟨a, ha, eq⟩ := h.inverse (G.head e) _
    ((h.init.free e).trans (add_le_add ((h.mono le_rfl hz).mono _) le_rfl))
  have haz : a ≤ z := le_of_not_gt fun h' =>
    (not_lt_of_ge ((h.mono hz h'.le).mono (G.head e))) (eq.trans_lt hf)
  have u := ((h.mono ha haz).bound e).lo
  have v := h.head ha haz e
  rw [eq, max_self] at u
  rw [eq] at v
  rw [← eq, (k.outArc e).rank a ha, eq]
  exact le_antisymm v u

theorem label {z : ℝ} (hz : 0 ≤ z) :
    G.exitAt A B e ((p z).L (G.tail e)) =
      max ((p z).L (G.head e)) ((p z).L (G.tail e) + G.delay e) := by
  unfold Network.exitAt
  rw [(k.inArc e).rank z hz]
  rcases le_or_gt ((p z).L (G.head e)) ((p z).L (G.tail e) + G.delay e) with hf | hf
  · rw [h.earlyHead k e hz hf, sub_self, zero_div, add_zero, max_eq_right hf]
  rw [h.lateHead k e hz hf, mul_div_cancel_left₀ _ (G.capPos e).ne', max_eq_left hf.le]
  ring

theorem before {t : ℝ} (ht : t ≤ (p 0).L (G.tail e)) : B e (t + G.delay e) = 0 := by
  have h0 := h.earlyHead k e le_rfl (h.init.free e)
  rw [h.init.zero] at h0
  refine le_antisymm (((k.outArc e).mono (add_le_add ht le_rfl)).trans h0.le) ?_
  rcases le_total (t + G.delay e) ((p 0).L (G.head e)) with h' | h'
  · exact ((k.outArc e).early _ h').ge
  exact (k.outArc e).cum.1.ge.trans ((k.outArc e).mono ((h.nn le_rfl _).trans h'))

theorem order (t : ℝ) : B e (t + G.delay e) ≤ A e t := by
  rcases le_total t ((p 0).L (G.tail e)) with ht | ht
  · rw [h.before k e ht, (k.inArc e).early t ht]
  obtain ⟨z, hz, rfl⟩ := h.inverse _ _ ht
  rw [(k.inArc e).rank z hz]
  rcases le_or_gt ((p z).L (G.head e)) ((p z).L (G.tail e) + G.delay e) with hf | hf
  · exact (h.earlyHead k e hz hf).le
  exact sub_nonneg.mp ((h.lateHead k e hz hf).symm ▸
    mul_nonneg (G.capPos e).le (sub_nonneg.mpr hf.le) :
      0 ≤ (p z).X e - B e ((p z).L (G.tail e) + G.delay e))

end World

end
end Traffic.Forever

#print axioms Traffic.Forever.World.label
#print axioms Traffic.Forever.World.order
