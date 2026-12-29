import OlerSum

/-! Count one contribution on either side of every vertex except the
rightmost. A finite minimization gives a face or a supporting edge.
No planar graph or Euler formula is assumed. -/
namespace TrianglePacking.Oler
noncomputable section
open scoped Classical

def num (a b c : Pt) := (b.1-a.1)*sq a c + (a.1-c.1)*sq a b

theorem num_id (a b c d : Pt) :
    (b.1-a.1)*inc a b c d =
      2*(num a b d*area a b c-num a b c*area a b d) := by
  unfold inc num area dot sq
  ring

theorem num_id' (a b c d : Pt) :
    (a.1-c.1)*inc a b c d =
      2*(num a d c*area a b c-num a b c*area a d c) := by
  unfold inc num area dot sq
  ring

variable {I : Type} [Fintype I] {p : I → Pt} {a : I}

theorem pivot (hg : Generic p) (hr : ∃ b, (p a).1 < (p b).1) :
    (∃ b, (p a).1 < (p b).1 ∧ Rim p b a) ∨
    ∃ b c, (p a).1 < (p b).1 ∧ (p c).1 < (p a).1 ∧ Face p a b c := by
  let S := Finset.univ.filter (fun z : I × I =>
    (p a).1 < (p z.1).1 ∧ (p z.2).1 < (p a).1 ∧ 0 < area (p a) (p z.1) (p z.2))
  by_cases hs : S.Nonempty
  · right
    obtain ⟨⟨b,c⟩,h,hm⟩ := S.exists_min_image
      (fun z => num (p a) (p z.1) (p z.2) / area (p a) (p z.1) (p z.2)) hs
    obtain ⟨hb,hc,hA⟩ := (Finset.mem_filter.mp h).2
    dsimp only at hb hc hA hm
    have hN : 0 ≤ num (p a) (p b) (p c) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) (sq_nn ..))
        (mul_nonneg (sub_nonneg.mpr hc.le) (sq_nn ..))
    have hmin (i j : I) (hi : (p a).1 < (p i).1) (hj : (p j).1 < (p a).1) :
        num (p a) (p b) (p c)*area (p a) (p i) (p j) ≤
          num (p a) (p i) (p j)*area (p a) (p b) (p c) := by
      rcases lt_or_ge 0 (area (p a) (p i) (p j)) with hh | hh
      · exact (div_le_div_iff₀ hA hh).mp
          (hm (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj,hh⟩))
      have hn : 0 ≤ num (p a) (p i) (p j) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hi.le) (sq_nn ..))
          (mul_nonneg (sub_nonneg.mpr hj.le) (sq_nn ..))
      exact (mul_nonpos_of_nonneg_of_nonpos hN hh).trans (mul_nonneg hn hA.le)
    refine ⟨b,c,hb,hc,hA,fun d => ?_⟩
    rcases lt_trichotomy (p d).1 (p a).1 with hd | hd | hd
    · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hb)
      rw [num_id]
      linarith only [hmin b d hb hd]
    · have : d = a := Classical.byContradiction fun hn => hg.xs d a hn hd
      subst d
      unfold inc dot area sq
      exact le_of_eq (by ring)
    · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hc)
      rw [num_id']
      linarith only [hmin d c hd hc]
  left
  let R := Finset.univ.filter fun b => (p a).1 < (p b).1
  have hR : R.Nonempty := by
    obtain ⟨b,hb⟩ := hr
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  obtain ⟨b,hb,hmax⟩ := R.exists_max_image
    (fun b => ((p b).2-(p a).2)/((p b).1-(p a).1)) hR
  have hb' := (Finset.mem_filter.mp hb).2
  refine ⟨b,hb',by rintro rfl; exact lt_irrefl _ hb',fun d => ?_⟩
  rw [area_flip,neg_nonneg]
  rcases lt_trichotomy (p d).1 (p a).1 with hd | hd | hd
  · exact le_of_not_gt fun hh => hs ⟨(b,d),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hb',hd,hh⟩⟩
  · have : d = a := Classical.byContradiction fun hn => hg.xs d a hn hd
    subst d
    simp [area]
  · have hh := (div_le_div_iff₀ (sub_pos.mpr hd) (sub_pos.mpr hb')).mp
      (hmax d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩))
    unfold area
    linarith

def reflect (p : I → Pt) (i : I) : Pt := ((p i).1,-(p i).1-(p i).2)

omit [Fintype I] in
theorem reflect_area (p : I → Pt) (a b c : I) :
    area (reflect p a) (reflect p b) (reflect p c) = -area (p a) (p b) (p c) := by
  unfold area reflect
  ring

omit [Fintype I] in
theorem reflect_inc (p : I → Pt) (a b c d : I) :
    inc (reflect p a) (reflect p b) (reflect p c) (reflect p d) = -inc (p a) (p b) (p c) (p d) := by
  have hh (a b : I) : sq (reflect p a) (reflect p b) = sq (p a) (p b) := by
    unfold reflect sq
    ring
  simp only [inc,dot,reflect_area,hh]
  ring

theorem pivot' (hg : Generic p) (hr : ∃ b, (p a).1 < (p b).1) :
    (∃ b, (p a).1 < (p b).1 ∧ Rim p a b) ∨
    ∃ b c, (p a).1 < (p b).1 ∧ (p c).1 < (p a).1 ∧ Face p a c b := by
  have hg' : Generic (reflect p) := by
    refine ⟨hg.xs,?_,?_⟩
    · intro i j k hi hj hk
      rw [reflect_area]
      exact neg_ne_zero.mpr (hg.line i j k hi hj hk)
    · intro i j k l hi hj hk hl hm hn
      rw [reflect_inc]
      exact neg_ne_zero.mpr (hg.circle i j k l hi hj hk hl hm hn)
  rcases pivot hg' (a := a) hr with ⟨b,hb,hn,hh⟩ | ⟨b,c,hb,hc,ha,hh⟩
  · exact Or.inl ⟨b,hb,hn.symm,fun d => by
      have := hh d
      rwa [reflect_area,area_flip,neg_neg] at this⟩
  · refine Or.inr ⟨b,c,hb,hc,?_,fun d => ?_⟩
    · rw [reflect_area,← area_flip,area_rot] at ha
      exact ha
    · have := hh d
      rw [reflect_inc,← inc_flip,inc_rot] at this
      exact this

end
end TrianglePacking.Oler
