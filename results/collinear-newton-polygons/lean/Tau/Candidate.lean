import Tau.CandidateAlgebra

namespace TauNewton

open AddMonoidAlgebra

variable {K : Type*} [Field K]

private theorem endpoint_initial {ι : Type*} {d : ι → Point} {w : Point}
    {h : ι → Laurent K} {i : ι} (hw : Admissible d w) (ha : Along (h i) (d i))
    (hn : h i ≠ 0) : Initial w (h i) (endpoint d (signature d w) h i) := by
  apply initial_minPoint_of_diffs hn (wt_oriented_pos hw i)
  intro p hp q hq
  exact (oriented_parallel d _ i _).mpr (along_parallel_sub ha hp hq)

private theorem normalized_data {ι : Type*} {d : ι → Point} {w : Point}
    {h : ι → Laurent K} {i : ι} (hw : Admissible d w) (ha : Along (h i) (d i))
    (hn : h i ≠ 0) :
    UnitInitial w (normalized d (signature d w) h i) ∧
    ∀ p ∈ (normalized d (signature d w) h i).coeff.support, Parallel (d i) p := by
  let e := endpoint d (signature d w) h i
  have he : Initial w (h i) e := endpoint_initial hw ha hn
  have hc := Finsupp.mem_support_iff.mp he.mem
  have hshift (p : Point) :
      (normalized d (signature d w) h i).coeff p = ((h i).coeff e)⁻¹ * (h i).coeff (e + p) := by
    simp [normalized, e]
  have hmem (p : Point) (hp : p ∈ (normalized d (signature d w) h i).coeff.support) :
      e + p ∈ (h i).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact Finsupp.mem_support_iff.mp hp (by rw [hshift, hz, mul_zero])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hshift, add_zero, inv_mul_cancel₀ hc]
  · intro p hp hp0
    have hne : e + p ≠ e := by simpa using hp0
    have hlt := he.exposes (e + p) (hmem p hp) hne
    rw [wt_add_point] at hlt
    omega
  · intro p hp
    have hpar := along_parallel_sub ha (hmem p hp) he.mem
    rwa [show e + p - e = p by abel] at hpar

private theorem normalized_factor {ι : Type*} (d : ι → Point) {w : Point}
    (h : ι → Laurent K) (i : ι) (hw : Admissible d w) (ha : Along (h i) (d i))
    (hn : h i ≠ 0) :
    h i = single (endpoint d (signature d w) h i)
        ((h i).coeff (endpoint d (signature d w) h i)) * normalized d (signature d w) h i := by
  have hc := Finsupp.mem_support_iff.mp (endpoint_initial hw ha hn).mem
  rw [normalized, ← mul_assoc, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc,
    ← one_def, one_mul]

private theorem prod_single_points {ι : Type*} (s : Finset ι) (e : ι → Point)
    (c : ι → K) :
    (∏ i ∈ s, single (e i) (c i)) = single (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_def]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, single_mul_single, Finset.sum_insert hi, Finset.prod_insert hi]

theorem slopeProduct_unit {ι : Type*} {m : ℕ} {d : ι → Point} {w : Point}
    {h : ι → Laurent K} {e : Fin m → ι} (hw : Admissible d w)
    (ha : ∀ i, Along (h i) (d i)) (hn : ∀ j, h (e j) ≠ 0) (s : Option ℚ) :
    UnitInitial w (slopeProduct d (signature d w) h e s) := by
  apply unitInitial_prod
  intro j _
  exact (normalized_data hw (ha (e j)) (hn j)).1

private theorem slopeProduct_parallel {ι : Type*} {m : ℕ} {d : ι → Point} {w : Point}
    {h : ι → Laurent K} {e : Fin m → ι} (hw : Admissible d w)
    (ha : ∀ i, Along (h i) (d i)) (hd : ∀ i, d i ≠ 0) (hn : ∀ j, h (e j) ≠ 0)
    (i : ι) :
    ∀ p ∈ (slopeProduct d (signature d w) h e (slope (d i))).coeff.support,
      Parallel (d i) p := by
  apply support_parallel_prod
  intro j hj p hp
  exact parallel_transfer (hd (e j)) (hd i) (Finset.mem_filter.mp hj).2
    ((normalized_data hw (ha (e j)) (hn j)).2 p hp)

private theorem grouped_factorization {ι : Type*} [Fintype ι] {m : ℕ}
    {d : ι → Point} {w : Point} {h : ι → Laurent K} (e : Fin m → ι)
    (hw : Admissible d w) (ha : ∀ i, Along (h i) (d i)) (hn : ∀ j, h (e j) ≠ 0) :
    let E := endpoint d (signature d w) h
    let c := ∏ j, (h (e j)).coeff (E (e j))
    (∏ j, h (e j)) = single (endpointSum d (signature d w) h e) c *
      (∏ s ∈ slopeSet d, slopeProduct d (signature d w) h e s) ∧ c ≠ 0 := by
  classical
  dsimp only
  constructor
  · conv_lhs =>
      congr
      · skip
      · ext j
        rw [normalized_factor d h (e j) hw (ha (e j)) (hn j)]
    rw [Finset.prod_mul_distrib, prod_single_points, endpointSum]
    simp only [slopeProduct]
    congr 1
    symm
    exact Finset.prod_fiberwise_of_maps_to
      (fun j _ => Finset.mem_image.mpr ⟨e j, Finset.mem_univ _, rfl⟩) _
  · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finsupp.mem_support_iff.mp (endpoint_initial hw (ha (e j)) (hn j)).mem

private theorem slopeWeight_spec {ι : Type*} [Fintype ι] {d : ι → Point} {w : Point}
    {s : Option ℚ} (hs : s ∈ slopeSet d) :
    ∃ i, slope (d i) = s ∧ slopeWeight d (signature d w) s = oriented d (signature d w) i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  have hex : ∃ j, slope (d j) = s := ⟨i, hi⟩
  exact ⟨hex.choose, hex.choose_spec, by rw [slopeWeight, dite_eq_left hex]⟩

private theorem initial_prod_sub_prod_mark {ι : Type*} (s : Finset ι) (w : Point)
    (L R : ι → Laurent K) (a : ι → Point)
    (hL : ∀ i ∈ s, UnitInitial w (L i)) (hR : ∀ i ∈ s, UnitInitial w (R i))
    (hinit : ∀ i ∈ s, L i - R i ≠ 0 → Initial w (L i - R i) (a i))
    (hinj : Set.InjOn a {i | i ∈ s ∧ L i - R i ≠ 0})
    {p : Point} (hp : Initial w ((∏ i ∈ s, L i) - ∏ i ∈ s, R i) p) :
    ∃ i ∈ s, L i - R i ≠ 0 ∧ p = a i ∧
      ∀ j ∈ s, L j - R j ≠ 0 → wt w (a i) ≤ wt w (a j) := by
  classical
  let T := s.filter fun i => L i - R i ≠ 0
  have hT : T.Nonempty := by
    by_contra he
    have heq : (∏ i ∈ s, L i) = ∏ i ∈ s, R i := by
      apply Finset.prod_congr rfl
      intro i hi
      apply sub_eq_zero.mp
      by_contra hn
      exact he ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
    have hm := hp.mem
    simp [heq] at hm
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image T (fun i => wt w (a i)) hT
  obtain ⟨his, hine⟩ := Finset.mem_filter.mp hi
  have hbound (j : ι) (hj : j ∈ s) (q : Point) (hq : q ∈ (L j - R j).coeff.support) :
      wt w (a i) ≤ wt w q := by
    have hjne : L j - R j ≠ 0 := by
      intro he
      simp [he] at hq
    have hle : wt w (a i) ≤ wt w (a j) := hmin j (Finset.mem_filter.mpr ⟨hj, hjne⟩)
    by_cases he : q = a j
    · simpa [he] using hle
    · exact hle.trans ((hinit j hj hjne).exposes q hq he).le
  have hcoeff (j : ι) (hj : j ∈ s) (hji : j ≠ i) : (L j - R j).coeff (a i) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hq
    have hjne : L j - R j ≠ 0 := by
      intro he
      simp [he] at hq
    have hne : a i ≠ a j := fun he => hji (hinj ⟨his, hine⟩ ⟨hj, hjne⟩ he).symm
    have hlt := (hinit j hj hjne).exposes (a i) hq hne
    exact hlt.not_ge (hmin j (Finset.mem_filter.mpr ⟨hj, hjne⟩))
  have ha : a i ∈ ((∏ j ∈ s, L j) - ∏ j ∈ s, R j).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [coeff_prod_sub_prod_low s w L R _ hL hR hbound le_rfl,
      Finset.sum_eq_single_of_mem i his hcoeff]
    exact Finsupp.mem_support_iff.mp (hinit i his hine).mem
  refine ⟨i, his, hine, ?_, fun j hj hn => hmin j (Finset.mem_filter.mpr ⟨hj, hn⟩)⟩
  by_contra hne
  have hlt := hp.exposes (a i) ha (Ne.symm hne)
  apply Finsupp.mem_support_iff.mp hp.mem
  rw [coeff_prod_sub_prod_low s w L R _ hL hR hbound hlt.le]
  apply Finset.sum_eq_zero
  intro j hj
  exact Finsupp.notMem_support_iff.mp fun hm => hlt.not_ge (hbound j hj p hm)

private theorem initial_add_or_cancel {w a b p : Point} {P Q : Laurent K}
    (hP : Initial w P a) (hQ : Initial w Q b) (hp : Initial w (P + Q) p) :
    p = a ∨ p = b ∨ a = b ∧ P.coeff a + Q.coeff b = 0 := by
  wlog hab : wt w a ≤ wt w b generalizing P Q a b
  · have h := this hQ hP (by simpa [add_comm] using hp) (le_of_not_ge hab)
    rcases h with rfl | rfl | ⟨h, hc⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨h.symm, by simpa [add_comm] using hc⟩)
  have hdiff (hne : a ≠ b) : Q.coeff a = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro ha
    exact (hQ.exposes a ha hne).not_ge hab
  by_cases hcancel : a = b ∧ P.coeff a + Q.coeff b = 0
  · exact Or.inr (Or.inr hcancel)
  have ha : a ∈ (P + Q).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [coeff_add, Finsupp.add_apply]
    by_cases he : a = b
    · intro hz
      exact hcancel ⟨he, by simpa [he] using hz⟩
    · rw [hdiff he, add_zero]
      exact Finsupp.mem_support_iff.mp hP.mem
  by_contra! hnot
  have hlt : wt w a < wt w p := by
    rcases mem_support_add_either hp.mem with h | h
    · exact hP.exposes p h hnot.1
    · exact hab.trans_lt (hQ.exposes p h hnot.2.1)
  exact hlt.not_gt (hp.exposes a ha (Ne.symm hnot.1))

private theorem product_zero_or_model {ι : Type*} [Fintype ι] {m : ℕ} {d : ι → Point}
    {w : Point} {h : ι → Laurent K} (e : Fin m → ι) (hw : Admissible d w)
    (ha : ∀ i, Along (h i) (d i)) :
    (∏ j, h (e j)) = 0 ∨
      ∃ c : K, c ≠ 0 ∧ (∀ j, h (e j) ≠ 0) ∧
        (∏ j, h (e j)) = single (endpointSum d (signature d w) h e) c *
          (∏ s ∈ slopeSet d, slopeProduct d (signature d w) h e s) := by
  classical
  by_cases hn : ∀ j, h (e j) ≠ 0
  · obtain ⟨he, hc⟩ := grouped_factorization e hw ha hn
    exact Or.inr ⟨_, hc, hn, he⟩
  · push Not at hn
    obtain ⟨j, hj⟩ := hn
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ j) hj)

theorem slope_mark_data {ι : Type*} [Fintype ι] {m : ℕ} {d : ι → Point}
    {w : Point} {h : ι → Laurent K} {e f : Fin m → ι}
    (hw : Admissible d w) (hd : ∀ i, d i ≠ 0) (ha : ∀ i, Along (h i) (d i))
    (he : ∀ j, h (e j) ≠ 0) (hf : ∀ j, h (f j) ≠ 0) {s : Option ℚ} (hs : s ∈ slopeSet d)
    (hn : slopeProduct d (signature d w) h e s - slopeProduct d (signature d w) h f s ≠ 0) :
    let D := slopeProduct d (signature d w) h e s - slopeProduct d (signature d w) h f s
    let p := minPoint D (slopeWeight d (signature d w) s)
    Initial w D p ∧ slope p = s := by
  obtain ⟨i, rfl, hi⟩ := slopeWeight_spec (w := w) hs
  dsimp only
  rw [hi]
  let L := slopeProduct d (signature d w) h e (slope (d i))
  let R := slopeProduct d (signature d w) h f (slope (d i))
  have hp (p : Point) (hp : p ∈ (L - R).coeff.support) : Parallel (d i) p := by
    rcases mem_support_sub_either hp with hp | hp
    · exact slopeProduct_parallel hw ha hd he i p hp
    · exact slopeProduct_parallel hw ha hd hf i p hp
  have hm : Initial w (L - R) (minPoint (L - R) (oriented d (signature d w) i)) := by
    apply initial_minPoint_of_diffs hn (wt_oriented_pos hw i)
    intro p hp' q hq
    exact (oriented_parallel d _ i _).mpr (parallel_sub (hp p hp') (hp q hq))
  refine ⟨hm, ((parallel_iff_slope (hd i) ?_).mp (hp _ hm.mem)).symm⟩
  intro hz
  have hm' := Finsupp.mem_support_iff.mp hm.mem
  rw [hz, coeff_sub, Finsupp.sub_apply, (slopeProduct_unit hw ha he _).constant,
    (slopeProduct_unit hw ha hf _).constant, sub_self] at hm'
  exact hm' rfl

theorem candidate_minimum {m : ℕ} (d : FactorIndex m → Point) (f g : Fin m → Laurent K)
    (hd : ∀ i, d i ≠ 0) (ha : ∀ i, Along (Sum.elim f g i) (d i))
    (p w : Point) (hw : Admissible d w)
    (hp : p ∈ ((∏ j, f j) + ∏ j, g j).coeff.support)
    (hex : Exposes ((∏ j, f j) + ∏ j, g j).coeff.support p w) :
    let σ := signature d w
    let h := Sum.elim f g
    let a := endpointSum d σ h Sum.inl
    let D := fun s => slopeProduct d σ h Sum.inl s - slopeProduct d σ h Sum.inr s
    let mark := fun s => minPoint (D s) (slopeWeight d σ s)
    p = a ∨ p = endpointSum d σ h Sum.inr ∨
      (∀ j, f j ≠ 0) ∧ (∀ j, g j ≠ 0) ∧
        ∃ s ∈ slopeSet d, D s ≠ 0 ∧ p = a + mark s ∧
          ∀ t ∈ slopeSet d, D t ≠ 0 → wt w (mark s) ≤ wt w (mark t) := by
  classical
  let h := Sum.elim f g
  let a := endpointSum d (signature d w) h Sum.inl
  let b := endpointSum d (signature d w) h Sum.inr
  let L := slopeProduct d (signature d w) h Sum.inl
  let R := slopeProduct d (signature d w) h Sum.inr
  let S := slopeSet d
  let P := ∏ j, f j
  let Q := ∏ j, g j
  let mark := fun s => minPoint (L s - R s) (slopeWeight d (signature d w) s)
  change p = a ∨ p = b ∨
    (∀ j, f j ≠ 0) ∧ (∀ j, g j ≠ 0) ∧
      ∃ s ∈ S, L s - R s ≠ 0 ∧ p = a + mark s ∧
        ∀ t ∈ S, L t - R t ≠ 0 → wt w (mark s) ≤ wt w (mark t)
  have hF : Initial w (P + Q) p := ⟨hp, hex⟩
  have hleft : P = 0 ∨ ∃ α : K, α ≠ 0 ∧ (∀ j, f j ≠ 0) ∧
      P = single a α * (∏ s ∈ S, L s) :=
    product_zero_or_model Sum.inl hw ha
  have hright : Q = 0 ∨ ∃ β : K, β ≠ 0 ∧ (∀ j, g j ≠ 0) ∧
      Q = single b β * (∏ s ∈ S, R s) :=
    product_zero_or_model Sum.inr hw ha
  rcases hleft with hP | ⟨α, hα, hf, hP⟩ <;>
    rcases hright with hQ | ⟨β, hβ, hg, hQ⟩
  · have hm := hF.mem
    simp [hP, hQ] at hm
  · have hRu : UnitInitial w (∏ s ∈ S, R s) :=
      unitInitial_prod S w R fun s _ => slopeProduct_unit (e := Sum.inr) hw ha hg s
    have hQb : Initial w Q b := by
      rw [hQ]
      simpa using hRu.initial.single_mul hβ (a := b)
    rw [hP, zero_add] at hF
    exact Or.inr (Or.inl (hF.unique hQb))
  · have hLu : UnitInitial w (∏ s ∈ S, L s) :=
      unitInitial_prod S w L fun s _ => slopeProduct_unit (e := Sum.inl) hw ha hf s
    have hPa : Initial w P a := by
      rw [hP]
      simpa using hLu.initial.single_mul hα (a := a)
    rw [hQ, add_zero] at hF
    exact Or.inl (hF.unique hPa)
  · have hL (s : Option ℚ) (_ : s ∈ S) : UnitInitial w (L s) :=
      slopeProduct_unit (e := Sum.inl) hw ha hf s
    have hR (s : Option ℚ) (_ : s ∈ S) : UnitInitial w (R s) :=
      slopeProduct_unit (e := Sum.inr) hw ha hg s
    have hLu := unitInitial_prod S w L hL
    have hRu := unitInitial_prod S w R hR
    have hPa : Initial w P a := by
      rw [hP]
      simpa using hLu.initial.single_mul hα (a := a)
    have hQb : Initial w Q b := by
      rw [hQ]
      simpa using hRu.initial.single_mul hβ (a := b)
    rcases initial_add_or_cancel hPa hQb hF with hpa | hpb | ⟨hab, hcancel⟩
    · exact Or.inl hpa
    · exact Or.inr (Or.inl hpb)
    · have hPc : P.coeff a = α := by
        rw [hP, coeff_single_mul_apply, neg_add_cancel, hLu.constant, mul_one]
      have hQc : Q.coeff b = β := by
        rw [hQ, coeff_single_mul_apply, neg_add_cancel, hRu.constant, mul_one]
      rw [hPc, hQc] at hcancel
      have hβneg : β = -α := eq_neg_of_add_eq_zero_right hcancel
      have hfactor : P + Q = single a α * ((∏ s ∈ S, L s) - ∏ s ∈ S, R s) := by
        rw [hP, hQ, ← hab, hβneg, single_neg, neg_mul, mul_sub, sub_eq_add_neg]
      have hshift : single (-a) α⁻¹ * (P + Q) = (∏ s ∈ S, L s) - ∏ s ∈ S, R s := by
        rw [hfactor, ← mul_assoc, single_mul_single, neg_add_cancel, inv_mul_cancel₀ hα,
          ← one_def, one_mul]
      have hF' := hF.single_mul (a := -a) (inv_ne_zero hα)
      rw [hshift] at hF'
      have hmark (s : Option ℚ) (hs : s ∈ S) (hn : L s - R s ≠ 0) :
          Initial w (L s - R s) (mark s) ∧ slope (mark s) = s :=
        slope_mark_data (e := Sum.inl) (f := Sum.inr) hw hd ha hf hg hs hn
      have hinj : Set.InjOn mark {s | s ∈ S ∧ L s - R s ≠ 0} := by
        intro s hs t ht he
        exact ((hmark s hs.1 hs.2).2).symm.trans ((congrArg slope he).trans (hmark t ht.1 ht.2).2)
      obtain ⟨s, hs, hn, he, hmin⟩ :=
        initial_prod_sub_prod_mark S w L R mark hL hR (fun s hs hn => (hmark s hs hn).1) hinj hF'
      exact Or.inr (Or.inr ⟨hf, hg, s, hs, hn, by rw [← he]; abel, hmin⟩)

theorem candidate_input {m : ℕ} (d : FactorIndex m → Point) (f g : Fin m → Laurent K)
    (hd : ∀ i, d i ≠ 0) (ha : ∀ i, Along (Sum.elim f g i) (d i))
    (p w : Point) (hw : Admissible d w)
    (hp : p ∈ ((∏ j, f j) + ∏ j, g j).coeff.support)
    (hex : Exposes ((∏ j, f j) + ∏ j, g j).coeff.support p w) :
    p ∈ candidates d (signature d w) f g := by
  classical
  rcases candidate_minimum d f g hd ha p w hw hp hex with he | he | ⟨_, _, s, hs, hn, he, _⟩
  · exact Finset.mem_insert.mpr (Or.inl he)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl he)))
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hn⟩, he.symm⟩

end TauNewton
