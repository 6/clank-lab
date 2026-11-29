import Tau.Candidate

namespace TauNewton

variable {K : Type*} [Field K]

private theorem slope_exists {ι : Type*} [Fintype ι] {d : ι → Point} {s : Option ℚ}
    (hs : s ∈ slopeSet d) : ∃ i, slope (d i) = s := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  exact ⟨i, hi⟩

private noncomputable def representative {ι : Type*} [Fintype ι] (d : ι → Point)
    (s : slopeSet d) : ι :=
  (slope_exists s.property).choose

private theorem representative_slope {ι : Type*} [Fintype ι] (d : ι → Point)
    (s : slopeSet d) : slope (d (representative d s)) = s :=
  (slope_exists s.property).choose_spec

private abbrev Orientation {ι : Type*} [Fintype ι] (d : ι → Point) :=
  (slopeSet d) × Bool

private noncomputable def orientationBit {ι : Type*} [Fintype ι] (d : ι → Point)
    (s : slopeSet d) (w : Point) : Bool :=
  signature d w (representative d s)

private noncomputable abbrev slopeDiff {m : ℕ} (d : FactorIndex m → Point) (σ : FactorIndex m → Bool)
    (f g : Fin m → Laurent K) (s : Option ℚ) : Laurent K :=
  slopeProduct d σ (Sum.elim f g) Sum.inl s - slopeProduct d σ (Sum.elim f g) Sum.inr s

private noncomputable abbrev sectorMark {m : ℕ} (d : FactorIndex m → Point)
    (σ : FactorIndex m → Bool) (f g : Fin m → Laurent K) (s : Option ℚ) : Point :=
  minPoint (slopeDiff d σ f g s) (slopeWeight d σ s)

private theorem same_orientation {ι : Type*} [Fintype ι] {d : ι → Point}
    {w v : Point} (hw : Admissible d w) (hv : Admissible d v) (hd : ∀ i, d i ≠ 0)
    (s : slopeSet d) (h : orientationBit d s w = orientationBit d s v)
    (i : ι) (hi : slope (d i) = s) : signature d w i = signature d v i := by
  let j := representative d s
  let a := oriented d (signature d w) j
  have ha : a = oriented d (signature d v) j := by
    change signature d w j = signature d v j at h
    simp [a, oriented, h]
  have hp : Parallel a (d i) := by
    apply (oriented_parallel d _ j _).mpr
    exact (parallel_iff_slope (hd j) (hd i)).mpr ((representative_slope d s).trans hi.symm)
  have hwa : 0 < wt w a := wt_oriented_pos hw j
  have hva : 0 < wt v a := by rw [ha]; exact wt_oriented_pos hv j
  unfold signature
  exact decide_eq_decide.mpr
    ((wt_pos_iff_parallel hwa hp).symm.trans (wt_pos_iff_parallel hva hp))

private theorem same_slopeProduct {ι : Type*} [Fintype ι] {m : ℕ} {d : ι → Point}
    {w v : Point} (hw : Admissible d w) (hv : Admissible d v) (hd : ∀ i, d i ≠ 0)
    (s : slopeSet d) (h : orientationBit d s w = orientationBit d s v)
    (f : ι → Laurent K) (e : Fin m → ι) :
    slopeProduct d (signature d w) f e s = slopeProduct d (signature d v) f e s := by
  apply Finset.prod_congr rfl
  intro i hi
  simp [normalized, endpoint, oriented,
    same_orientation hw hv hd s h (e i) (Finset.mem_filter.mp hi).2]

private theorem same_slopeWeight {ι : Type*} [Fintype ι] {d : ι → Point}
    {w v : Point} (s : slopeSet d) (h : orientationBit d s w = orientationBit d s v) :
    slopeWeight d (signature d w) s = slopeWeight d (signature d v) s := by
  unfold slopeWeight
  rw [dite_eq_left (slope_exists s.property), dite_eq_left (slope_exists s.property)]
  change oriented d (signature d w) (representative d s) =
    oriented d (signature d v) (representative d s)
  change signature d w (representative d s) = signature d v (representative d s) at h
  simp [oriented, h]

private theorem mark_parallel_positive {m : ℕ} {d : FactorIndex m → Point}
    {w : Point} (hw : Admissible d w) (hd : ∀ i, d i ≠ 0)
    {f g : Fin m → Laurent K} (ha : ∀ i, Along (Sum.elim f g i) (d i))
    (hf : ∀ j, f j ≠ 0) (hg : ∀ j, g j ≠ 0)
    (s : slopeSet d) (hn : slopeDiff d (signature d w) f g s ≠ 0) :
    let p := sectorMark d (signature d w) f g s
    Parallel (d (representative d s)) p ∧ 0 < wt w p := by
  let p := sectorMark d (signature d w) f g s
  let h := Sum.elim f g
  obtain ⟨hm, hsp⟩ :=
    slope_mark_data (h := h) (e := Sum.inl) (f := Sum.inr) hw hd ha hf hg s.property hn
  have hL := slopeProduct_unit (h := h) (e := Sum.inl) hw ha hf (s : Option ℚ)
  have hR := slopeProduct_unit (h := h) (e := Sum.inr) hw ha hg (s : Option ℚ)
  change Initial w (slopeDiff d (signature d w) f g s) p at hm
  have hp0 : p ≠ 0 := by
    intro hp
    have hc := Finsupp.mem_support_iff.mp hm.mem
    rw [hp] at hc
    apply hc
    change (slopeProduct d (signature d w) h Sum.inl (s : Option ℚ) -
      slopeProduct d (signature d w) h Sum.inr (s : Option ℚ)).coeff 0 = 0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hL.constant, hR.constant, sub_self]
  refine ⟨(parallel_iff_slope (hd _) hp0).mpr ((representative_slope d s).trans hsp.symm), ?_⟩
  rcases mem_support_sub_either hm.mem with hm | hm
  · exact hL.positive p hm hp0
  · exact hR.positive p hm hp0

private def realizes {m : ℕ} (d : FactorIndex m → Point) (f g : Fin m → Laurent K)
    (o : Orientation d) (w : Point) : Prop :=
  Admissible d w ∧ orientationBit d o.1 w = o.2 ∧ slopeDiff d (signature d w) f g o.1 ≠ 0

open Classical in
private noncomputable def markedOrientations {m : ℕ} (d : FactorIndex m → Point)
    (f g : Fin m → Laurent K) : Finset (Orientation d) :=
  Finset.univ.filter fun o => ∃ w, realizes d f g o w

private theorem mem_markedOrientations {m : ℕ} {d : FactorIndex m → Point}
    {f g : Fin m → Laurent K} {o : Orientation d} :
    o ∈ markedOrientations d f g ↔ ∃ w, realizes d f g o w := by
  classical
  simp [markedOrientations]

private noncomputable def realizedMark {m : ℕ} {d : FactorIndex m → Point}
    {f g : Fin m → Laurent K} (o : markedOrientations d f g) : Point :=
  let w := (mem_markedOrientations.mp o.property).choose
  sectorMark d (signature d w) f g o.val.1

/-- Each slope and orientation with unequal normalized products contributes one mark. -/
noncomputable def globalMarks {m : ℕ} (d : FactorIndex m → Point)
    (f g : Fin m → Laurent K) : Finset Point :=
  (markedOrientations d f g).attach.image realizedMark

theorem card_globalMarks {m : ℕ} (d : FactorIndex m → Point) (f g : Fin m → Laurent K) :
    (globalMarks d f g).card ≤ 4 * m := by
  have hs : (slopeSet d).card ≤ 2 * m := by
    calc
      _ ≤ (Finset.univ : Finset (FactorIndex m)).card := Finset.card_image_le
      _ = 2 * m := by simp [FactorIndex, two_mul]
  calc
    _ ≤ (markedOrientations d f g).attach.card := Finset.card_image_le
    _ ≤ Fintype.card (Orientation d) := by simpa using Finset.card_le_univ (markedOrientations d f g)
    _ = (slopeSet d).card * 2 := by simp
    _ ≤ 4 * m := by omega

set_option maxHeartbeats 800000 in
private theorem resolve_realizedMark {m : ℕ} {d : FactorIndex m → Point}
    {f g : Fin m → Laurent K} {w : Point}
    (hw : Admissible d w) (hd : ∀ i, d i ≠ 0)
    (ha : ∀ i, Along (Sum.elim f g i) (d i)) (hf : ∀ j, f j ≠ 0) (hg : ∀ j, g j ≠ 0)
    (o : markedOrientations d f g) (hpos : 0 < wt w (realizedMark o)) :
    slopeDiff d (signature d w) f g o.val.1 ≠ 0 ∧
      realizedMark o = sectorMark d (signature d w) f g o.val.1 := by
  let v := (mem_markedOrientations.mp o.property).choose
  have ⟨hv, hb, hn⟩ := (mem_markedOrientations.mp o.property).choose_spec
  change Admissible d v at hv
  change orientationBit d o.val.1 v = o.val.2 at hb
  change slopeDiff d (signature d v) f g o.val.1 ≠ 0 at hn
  let j := representative d o.val.1
  let p := realizedMark o
  change 0 < wt w p at hpos
  have ⟨hpar, hpp⟩ := mark_parallel_positive hv hd ha hf hg o.val.1 hn
  change Parallel (d j) p at hpar
  change 0 < wt v p at hpp
  have horient : orientationBit d o.val.1 w = orientationBit d o.val.1 v := by
    change signature d w j = signature d v j
    unfold signature
    apply decide_eq_decide.mpr
    constructor
    · intro h
      by_contra! hn
      have hneg : 0 < wt (-v) (d j) := by
        rw [wt_neg_weight]
        exact neg_pos.mpr (lt_of_le_of_ne hn (hv j))
      have hdp := (wt_pos_iff_parallel h hpar).mpr hpos
      have hnp := (wt_pos_iff_parallel hneg hpar).mp hdp
      rw [wt_neg_weight] at hnp
      omega
    · intro h
      by_contra! hn
      have hneg : 0 < wt (-w) (d j) := by
        rw [wt_neg_weight]
        exact neg_pos.mpr (lt_of_le_of_ne hn (hw j))
      have hdp := (wt_pos_iff_parallel h hpar).mpr hpp
      have hnp := (wt_pos_iff_parallel hneg hpar).mp hdp
      rw [wt_neg_weight] at hnp
      omega
  have hdiff : slopeDiff d (signature d w) f g o.val.1 =
      slopeDiff d (signature d v) f g o.val.1 := by
    unfold slopeDiff
    rw [same_slopeProduct hw hv hd o.val.1 horient (Sum.elim f g) Sum.inl,
      same_slopeProduct hw hv hd o.val.1 horient (Sum.elim f g) Sum.inr]
  constructor
  · rw [hdiff]
    exact hn
  · change sectorMark d (signature d v) f g o.val.1 =
      sectorMark d (signature d w) f g o.val.1
    unfold sectorMark
    rw [hdiff, same_slopeWeight o.val.1 horient]

theorem candidate_global {m : ℕ} (d : FactorIndex m → Point) (f g : Fin m → Laurent K)
    (hd : ∀ i, d i ≠ 0) (ha : ∀ i, Along (Sum.elim f g i) (d i))
    (p w : Point) (hw : Admissible d w)
    (hp : p ∈ ((∏ j, f j) + ∏ j, g j).coeff.support)
    (hex : Exposes ((∏ j, f j) + ∏ j, g j).coeff.support p w) :
    let σ := signature d w
    let h := Sum.elim f g
    let a := endpointSum d σ h Sum.inl
    p = a ∨ p = endpointSum d σ h Sum.inr ∨
      ∃ q ∈ globalMarks d f g, p = a + q ∧ 0 < wt w q ∧
        ∀ r ∈ globalMarks d f g, 0 < wt w r → wt w q ≤ wt w r := by
  rcases candidate_minimum d f g hd ha p w hw hp hex with he | he | ⟨hf, hg, s, hs, hn, he, hmin⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · let t : slopeSet d := ⟨s, hs⟩
    let o : Orientation d := (t, orientationBit d t w)
    have ho : o ∈ markedOrientations d f g :=
      mem_markedOrientations.mpr ⟨w, hw, rfl, hn⟩
    let q := sectorMark d (signature d w) f g s
    let v := (mem_markedOrientations.mp ho).choose
    have ⟨hv, hb, _⟩ := (mem_markedOrientations.mp ho).choose_spec
    change Admissible d v at hv
    change orientationBit d t v = orientationBit d t w at hb
    have hq : realizedMark ⟨o, ho⟩ = q := by
      change sectorMark d (signature d v) f g (t : Option ℚ) =
        sectorMark d (signature d w) f g (t : Option ℚ)
      unfold sectorMark slopeDiff
      rw [same_slopeProduct hv hw hd t hb (Sum.elim f g) Sum.inl,
        same_slopeProduct hv hw hd t hb (Sum.elim f g) Sum.inr,
        same_slopeWeight t hb]
    refine Or.inr (Or.inr ⟨q, Finset.mem_image.mpr ⟨⟨o, ho⟩, Finset.mem_attach _ _, hq⟩, he,
      (mark_parallel_positive hw hd ha hf hg t hn).2, ?_⟩)
    intro r hr hpr
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hu, heq⟩ := resolve_realizedMark hw hd ha hf hg u hpr
    rw [heq]
    exact hmin _ u.val.1.property hu

end TauNewton
