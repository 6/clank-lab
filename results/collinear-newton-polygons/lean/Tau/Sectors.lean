import Tau.CandidateBase

namespace TauNewton

private def positiveOn (D : Finset Point) (w : Point) : Finset Point :=
  D.filter fun d => 0 < wt w d

private def avoids (D : Finset Point) (w : Point) : Prop :=
  ∀ d ∈ D, wt w d ≠ 0

open Classical in
private noncomputable def patterns (D : Finset Point) : Finset (Finset Point) :=
  D.powerset.filter fun t => ∃ w, avoids D w ∧ positiveOn D w = t

private theorem mem_patterns {t D : Finset Point} :
    t ∈ patterns D ↔ ∃ w, avoids D w ∧ positiveOn D w = t := by
  simp only [patterns, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Finset.filter_subset _ _, w, hw, rfl⟩

private theorem positiveOn_insert {D : Finset Point} {d w : Point} :
    positiveOn (insert d D) w = if 0 < wt w d then insert d (positiveOn D w) else positiveOn D w := by
  exact Finset.filter_insert (p := fun x : Point => 0 < wt w x) d D

private theorem wt_pos_aligned {n u : Point} (hpar : Parallel n u) (hpos : 0 < wt n u)
    (x : Point) : 0 < wt u x ↔ 0 < wt n x := by
  have hnn := wt_self_pos (show n ≠ 0 by
    rintro rfl
    rw [wt_comm_point, wt_zero_point] at hpos
    exact (lt_irrefl 0 hpos))
  have he : wt n n * wt u x = wt n u * wt n x := by
    unfold wt
    unfold Parallel at hpar
    linear_combination (n.1 * x.2 - n.2 * x.1) * hpar
  rw [← mul_pos_iff_of_pos_left hnn, he, mul_pos_iff_of_pos_left hpos]

private theorem perpendicular_patterns {D : Finset Point} {d u : Point} (hd : d ≠ 0)
    (hu : u ≠ 0) (horth : wt u d = 0) :
    positiveOn D u ∈ ({positiveOn D (-d.2, d.1), positiveOn D (-(-d.2, d.1))} :
      Finset (Finset Point)) := by
  let n : Point := (-d.2, d.1)
  have hn : n ≠ 0 := by
    intro he
    apply hd
    have hx : -d.2 = 0 := congrArg Prod.fst he
    have hy : d.1 = 0 := congrArg Prod.snd he
    exact Prod.ext hy (neg_eq_zero.mp hx)
  have hpar : Parallel n u := by
    change -d.2 * u.2 = d.1 * u.1
    unfold wt at horth
    linear_combination -horth
  have hne : wt n u ≠ 0 := wt_ne_zero_of_parallel (wt_self_pos hn).ne' hpar hu
  by_cases hp : 0 < wt n u
  · apply Finset.mem_insert.mpr
    left
    ext x
    simp only [positiveOn, Finset.mem_filter]
    exact and_congr_right fun _ => wt_pos_aligned hpar hp x
  · have hn' : 0 < wt (-n) u := by
      rw [wt_neg_weight]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hne)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_singleton.mpr
    ext x
    simp only [positiveOn, Finset.mem_filter]
    exact and_congr_right fun _ => wt_pos_aligned (parallel_neg_left.mpr hpar) hn' x

private theorem shared_pattern_perp {D t : Finset Point} {d u v : Point}
    (hD : D.Nonempty) (hu : avoids D u) (hv : avoids D v)
    (hup : wt u d < 0) (hvp : 0 < wt v d)
    (htu : positiveOn D u = t) (htv : positiveOn D v = t) :
    ∃ z : Point, z ≠ 0 ∧ wt z d = 0 ∧ positiveOn D z = t := by
  let z := wt v d • u + (-wt u d) • v
  have hz (x : Point) : wt z x = wt v d * wt u x + (-wt u d) * wt v x := by
    simp only [z, wt_add_weight, wt_smul_weight]
  have huv (x : Point) (hx : x ∈ D) :
      (0 < wt u x ↔ x ∈ t) ∧ (0 < wt v x ↔ x ∈ t) := by
    have hux : x ∈ positiveOn D u ↔ 0 < wt u x := by simp [positiveOn, hx]
    have hvx : x ∈ positiveOn D v ↔ 0 < wt v x := by simp [positiveOn, hx]
    rw [htu] at hux
    rw [htv] at hvx
    exact ⟨hux.symm, hvx.symm⟩
  have hzp (x : Point) (hx : x ∈ D) : (0 < wt z x ↔ x ∈ t) ∧ wt z x ≠ 0 := by
    obtain ⟨hux, hvx⟩ := huv x hx
    have hneg : 0 < -wt u d := neg_pos.mpr hup
    by_cases ht : x ∈ t
    · have hp : 0 < wt z x := by
        rw [hz]
        exact add_pos (mul_pos hvp (hux.mpr ht)) (mul_pos hneg (hvx.mpr ht))
      exact ⟨iff_of_true hp ht, hp.ne'⟩
    · have hun := lt_of_le_of_ne (le_of_not_gt (mt hux.mp ht)) (hu x hx)
      have hvn := lt_of_le_of_ne (le_of_not_gt (mt hvx.mp ht)) (hv x hx)
      have hn : wt z x < 0 := by
        rw [hz]
        exact add_neg (mul_neg_of_pos_of_neg hvp hun) (mul_neg_of_pos_of_neg hneg hvn)
      exact ⟨iff_of_false (not_lt_of_ge hn.le) ht, hn.ne⟩
  refine ⟨z, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD
    intro he
    exact (hzp x hx).2 (by simp [he, wt_comm_point 0 x, wt_zero_point])
  · rw [hz]
    ring
  · ext x
    have htD : t ⊆ D := by rw [← htu]; exact Finset.filter_subset _ _
    constructor
    · intro hx
      obtain ⟨hxD, hxw⟩ := Finset.mem_filter.mp hx
      exact (hzp x hxD).1.mp hxw
    · intro hx
      exact Finset.mem_filter.mpr ⟨htD hx, (hzp x (htD hx)).1.mpr hx⟩

private theorem card_patterns_insert {D : Finset Point} {d : Point} (hdD : d ∉ D)
    (hd : d ≠ 0) (hD : D.Nonempty) :
    (patterns (insert d D)).card ≤ (patterns D).card + 2 := by
  classical
  let N := patterns (insert d D)
  let A := N.filter fun t => d ∉ t
  let P := N.filter fun t => d ∈ t
  let B := P.image fun t => t.erase d
  have hcount : N.card = A.card + B.card := by
    have hinj : Set.InjOn (fun t : Finset Point => t.erase d) ↑P := by
      intro t ht v hv he
      have ht' := (Finset.mem_filter.mp (show t ∈ P from ht)).2
      have hv' := (Finset.mem_filter.mp (show v ∈ P from hv)).2
      change t.erase d = v.erase d at he
      rw [← Finset.insert_erase ht', ← Finset.insert_erase hv', he]
    rw [show B.card = P.card from Finset.card_image_of_injOn hinj, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := N) (fun t => d ∈ t)).symm
  have hA (t : Finset Point) (ht : t ∈ A) :
      ∃ u, avoids D u ∧ wt u d < 0 ∧ positiveOn D u = t := by
    obtain ⟨hN, hnot⟩ := Finset.mem_filter.mp ht
    obtain ⟨u, hu, htu⟩ := mem_patterns.mp hN
    have hneg : ¬ 0 < wt u d := by
      intro hp
      apply hnot
      rw [← htu, positiveOn_insert, ite_eq_left hp]
      exact Finset.mem_insert_self _ _
    exact ⟨u, fun x hx => hu x (Finset.mem_insert_of_mem hx),
      lt_of_le_of_ne (le_of_not_gt hneg) (hu d (Finset.mem_insert_self _ _)),
      (ite_eq_right hneg ▸ positiveOn_insert).symm.trans htu⟩
  have hB (t : Finset Point) (ht : t ∈ B) :
      ∃ v, avoids D v ∧ 0 < wt v d ∧ positiveOn D v = t := by
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hN, hmem⟩ := Finset.mem_filter.mp ht'
    obtain ⟨v, hv, htv⟩ := mem_patterns.mp hN
    have hpos : 0 < wt v d := (Finset.mem_filter.mp (htv ▸ hmem : d ∈ positiveOn (insert d D) v)).2
    have hdn : d ∉ positiveOn D v := fun hh => hdD (Finset.mem_filter.mp hh).1
    refine ⟨v, fun x hx => hv x (Finset.mem_insert_of_mem hx), hpos, ?_⟩
    rw [← htv, positiveOn_insert, ite_eq_left hpos, Finset.erase_insert hdn]
  have hsub : A ∪ B ⊆ patterns D := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨u, hu, _, he⟩ := hA t ht
      exact mem_patterns.mpr ⟨u, hu, he⟩
    · obtain ⟨v, hv, _, he⟩ := hB t ht
      exact mem_patterns.mpr ⟨v, hv, he⟩
  have hsplit : A ∩ B ⊆ {positiveOn D (-d.2, d.1), positiveOn D (-(-d.2, d.1))} := by
    intro t ht
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ht
    obtain ⟨u, hu, hnu, htu⟩ := hA t ha
    obtain ⟨v, hv, hpv, htv⟩ := hB t hb
    obtain ⟨z, hz, hz0, rfl⟩ := shared_pattern_perp hD hu hv hnu hpv htu htv
    exact perpendicular_patterns hd hz hz0
  change N.card ≤ _
  rw [hcount, ← Finset.card_union_add_card_inter]
  exact Nat.add_le_add (Finset.card_le_card hsub)
    ((Finset.card_le_card hsplit).trans (Finset.card_insert_le _ _ |>.trans (by simp)))

private theorem card_patterns (D : Finset Point) (hD : ∀ d ∈ D, d ≠ 0) :
    (patterns D).card ≤ max 1 (2 * D.card) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have hs : patterns ∅ ⊆ (∅ : Finset Point).powerset := Finset.filter_subset _ _
    simpa [Finset.card_powerset] using Finset.card_le_card hs
  | @insert d D hd ih =>
    have hprev := ih fun x hx => hD x (Finset.mem_insert_of_mem hx)
    have hd0 := hD d (Finset.mem_insert_self _ _)
    by_cases he : D.Nonempty
    · have hcard := Finset.card_pos.mpr he
      have hstep := card_patterns_insert hd hd0 he
      rw [Finset.card_insert_of_notMem hd]
      omega
    · have he' := Finset.not_nonempty_iff_eq_empty.mp he
      subst D
      have hsub : patterns {d} ⊆ ({d} : Finset Point).powerset := Finset.filter_subset _ _
      simpa [Finset.card_powerset] using Finset.card_le_card hsub

theorem sectors_input {ι : Type} [Fintype ι] (d : ι → Point) (hd : ∀ i, d i ≠ 0) :
    (signatures d).card ≤ max 1 (2 * Fintype.card ι) := by
  classical
  let D := Finset.univ.image d
  have hD (p : Point) (hp : p ∈ D) : p ≠ 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hd i
  let readPattern (t : Finset Point) (i : ι) : Bool := decide (d i ∈ t)
  have hsub : signatures d ⊆ (patterns D).image readPattern := by
    intro σ hσ
    simp only [signatures, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨w, hw, rfl⟩ := hσ
    apply Finset.mem_image.mpr
    refine ⟨positiveOn D w, mem_patterns.mpr ⟨w, ?_, rfl⟩, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hw i
    · funext i
      have hi : d i ∈ D := Finset.mem_image_of_mem d (Finset.mem_univ i)
      simp [readPattern, signature, positiveOn, hi]
  have hcard : D.card ≤ Fintype.card ι := Finset.card_image_le.trans_eq Finset.card_univ
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((card_patterns D hD).trans (by omega)))

end TauNewton
