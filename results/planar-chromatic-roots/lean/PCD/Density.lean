import PCD.Paths
import PCD.Upper

/-! # From negative values to roots, and Thomassen's conjecture -/

namespace PCD

open Filter Topology Set

/-- The real chromatic roots of finite planar graphs. -/
def planarRoots : Set ℝ :=
  {r | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (P : Polynomial ℝ),
    IsPlanar G ∧ IsChromaticPolynomial G P ∧ P.eval r = 0}

/-! ### Choosing the paths -/

lemma tendsto_odd : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
  tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id

/-- With `m ≈ b^N` paths of odd length `N`, the ratio tends to 0 left of `b` and to 1 right of
it. -/
lemma choose_paths {b1 b b2 k1 k2 : ℝ} (h1 : 1 < b1) (h2 : b1 < b) (h3 : b < b2) (hk1 : 0 < k1)
    (hk2 : k2 < 1) : ∃ j m : ℕ, 0 < j ∧
      ((b1^(2 * j + 1) - b1) / (b1^(2 * j + 1) + 1))^m < k1 ∧
      k2 < ((b2^(2 * j + 1) - b2) / (b2^(2 * j + 1) + 1))^m := by
  have hb1 : 0 < b1 := by linarith
  have hb : 0 < b := by linarith
  have hb2 : 0 < b2 := by linarith
  have t1 : Tendsto (fun j : ℕ => Real.exp (-(b / b1)^(2 * j + 1))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb1).2 h2)).comp tendsto_odd
  have t2 : Tendsto (fun j : ℕ => 1 - 2 * (1 + b2) * (b / b2)^(2 * j + 1)) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hb2).2 h3)).comp tendsto_odd
    simpa using (this.const_mul (2 * (1 + b2))).const_sub 1
  obtain ⟨j, ⟨hj1, hj2⟩, hj⟩ := (((t1.eventually_lt_const hk1).and
    (t2.eventually_const_lt hk2)).and (eventually_gt_atTop 0)).exists
  set N := 2 * j + 1 with hN
  have hN0 : N ≠ 0 := by omega
  have hbN : 1 ≤ b^N := one_le_pow₀ (by linarith)
  have hb1N : 1 ≤ b1^N := one_le_pow₀ h1.le
  have hb2N : 1 ≤ b2^N := one_le_pow₀ (by linarith)
  refine ⟨j, ⌈b^N⌉₊, hj, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ hj1
    have hm : b^N ≤ (⌈b^N⌉₊ : ℝ) := Nat.le_ceil _
    have hr0 : 0 ≤ (b1^N - b1) / (b1^N + 1) := by
      refine div_nonneg (sub_nonneg.2 ?_) (by linarith)
      exact le_self_pow₀ h1.le hN0
    have hr : (b1^N - b1) / (b1^N + 1) ≤ Real.exp (-((1 + b1) / (b1^N + 1))) := by
      have e : (b1^N - b1) / (b1^N + 1) = -((1 + b1) / (b1^N + 1)) + 1 := by
        field_simp; ring
      rw [e]; exact Real.add_one_le_exp _
    calc ((b1^N - b1) / (b1^N + 1))^⌈b^N⌉₊
        ≤ Real.exp (-((1 + b1) / (b1^N + 1)))^⌈b^N⌉₊ := pow_le_pow_left₀ hr0 hr _
      _ = Real.exp (⌈b^N⌉₊ * -((1 + b1) / (b1^N + 1))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-(b / b1)^N) := by
          apply Real.exp_le_exp.2
          rw [mul_neg, neg_le_neg_iff, div_pow]
          have h4 : 1 / b1^N ≤ (1 + b1) / (b1^N + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          calc b^N / b1^N = b^N * (1 / b1^N) := by ring
            _ ≤ ⌈b^N⌉₊ * ((1 + b1) / (b1^N + 1)) := by gcongr
  · refine lt_of_lt_of_le hj2 ?_
    have hm : (⌈b^N⌉₊ : ℝ) ≤ 2 * b^N := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ b^N)).le
      linarith
    have e : (b2^N - b2) / (b2^N + 1) = 1 + -((1 + b2) / (b2^N + 1)) := by field_simp; ring
    have h5 : (1 + b2) / (b2^N + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : b2 ≤ b2^N := le_self_pow₀ (by linarith) hN0
      linarith
    have h6 := one_add_mul_le_pow (a := -((1 + b2) / (b2^N + 1))) (by linarith) ⌈b^N⌉₊
    rw [e]
    refine le_trans ?_ h6
    have h7 : (⌈b^N⌉₊ : ℝ) * ((1 + b2) / (b2^N + 1)) ≤ 2 * (1 + b2) * (b / b2)^N := by
      calc (⌈b^N⌉₊ : ℝ) * ((1 + b2) / (b2^N + 1)) ≤ (2 * b^N) * ((1 + b2) / b2^N) := by
            gcongr; linarith
        _ = 2 * (1 + b2) * (b / b2)^N := by rw [div_pow]; ring
    linarith

/-- Polynomials that agree at all natural numbers are equal. -/
lemma poly_eq_of_nat {P Q : Polynomial ℝ} (h : ∀ q : ℕ, P.eval (q : ℝ) = Q.eval (q : ℝ)) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))))
  rintro _ ⟨q, rfl⟩
  exact h q

lemma exists_chromatic {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ P : Polynomial ℝ, IsChromaticPolynomial G P := by
  obtain ⟨P, hP⟩ := exists_poly (fun s : Setoid V => ∀ a b, G.Adj a b → ¬ s a b)
  exact ⟨P, fun q => by rw [hP q, card_coloring]; rfl⟩

/-- **Negative values above 2 are limits of roots.** -/
theorem near_root {x : ℝ} (hx : 2 < x) (h : Neg x) : x ∈ closure planarRoots := by
  classical
  obtain ⟨V, hV, G, p, P0, hG, hP0, hneg⟩ := h
  choose PP hPP using fun H : SimpleGraph V => exists_chromatic H
  -- a minimal subgraph that is negative at `x`
  have hfin : Finite (SimpleGraph V) :=
    Finite.of_injective (fun G : SimpleGraph V => G.Adj) fun G G' h => SimpleGraph.ext h
  obtain ⟨H, ⟨hHG, hHx⟩, hmin⟩ := (wellFounded_lt (α := SimpleGraph V)).has_min
    {H | H ≤ G ∧ (PP H).eval x < 0} ⟨G, le_refl G, by rwa [(hPP G).unique hP0]⟩
  have hH := hG.mono hHG
  -- it has an edge
  have hedge : ∃ u v, H.Adj u v := by
    by_contra hno
    push Not at hno
    have e : PP H = Polynomial.X ^ Nat.card V := by
      refine poly_eq_of_nat fun q => ?_
      rw [hPP H q, card_coloring, Polynomial.eval_pow, Polynomial.eval_X]
      have : Nat.card {c : V → Fin q // Proper H c} = Nat.card (V → Fin q) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun c a b hab => absurd hab (hno a b))
      rw [this, Nat.card_fun, Nat.card_fin]; push_cast; rfl
    rw [e, Polynomial.eval_pow, Polynomial.eval_X] at hHx
    exact absurd hHx (not_lt.2 (by positivity))
  obtain ⟨u, v, huv⟩ := hedge
  -- without that edge
  set H0 := H.deleteEdges {s(u, v)} with hH0
  have hle : H0 ≤ H := SimpleGraph.deleteEdges_le _
  have hlt : H0 < H := by
    refine lt_of_le_of_ne hle fun e => ?_
    have : H0.Adj u v := by rw [e]; exact huv
    rw [hH0, SimpleGraph.deleteEdges_adj] at this
    exact this.2 rfl
  have h0 : 0 ≤ (PP H0).eval x := by
    by_contra hh
    exact hmin H0 ⟨hle.trans hHG, not_le.1 hh⟩ hlt
  rcases h0.eq_or_lt with h0 | h0
  · exact subset_closure ⟨V, hV, H0, PP H0, (hH.mono hle).isPlanar, hPP H0, h0.symm⟩
  -- the two parts of the count
  have hD : ∀ (q : ℕ) (c : V → Fin q), Proper H0 c ∧ c u ≠ c v ↔ Proper H c := by
    intro q c
    constructor
    · rintro ⟨h1, h2⟩ a b hab
      by_cases hs : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · exact h2.symm
      · exact h1 a b (by rw [hH0, SimpleGraph.deleteEdges_adj]; exact ⟨hab, hs⟩)
    · intro h1
      exact ⟨fun a b hab => h1 a b (hle hab), h1 u v huv⟩
  set D := PP H with hDd
  set E := PP H0 - PP H with hEd
  have hDc : ∀ q : ℕ, (Nat.card {c : V → Fin q // Proper H0 c ∧ c u ≠ c v} : ℝ) = D.eval (q : ℝ) := by
    intro q
    rw [card_congr_prop (hD q), ← card_coloring, hPP H q]
  have hEc : ∀ q : ℕ, (Nat.card {c : V → Fin q // Proper H0 c ∧ c u = c v} : ℝ) = E.eval (q : ℝ) := by
    intro q
    have e : Nat.card {c : V → Fin q // Proper H0 c}
        = Nat.card {c : V → Fin q // Proper H0 c ∧ c u = c v}
          + Nat.card {c : V → Fin q // Proper H0 c ∧ c u ≠ c v} := by
      have := Fintype.ofFinite V
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      · rw [Finset.disjoint_filter]; intro c _ h1 h2; exact h2.2 h1.2
    have e1 := hPP H0 q
    rw [card_coloring, e] at e1
    push_cast at e1
    rw [hEd, Polynomial.eval_sub, e1, hDc q]; ring
  have hDx : D.eval x < 0 := hHx
  have hEx : -D.eval x < E.eval x := by rw [hEd, Polynomial.eval_sub]; linarith
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- both conditions persist near `x`
  have hev : ∀ᶠ y in 𝓝 x, D.eval y < 0 ∧ -D.eval y < E.eval y ∧ 2 < y := by
    have c1 : ContinuousAt (fun y => D.eval y) x := D.continuous.continuousAt
    have c2 : ContinuousAt (fun y => E.eval y) x := E.continuous.continuousAt
    exact (c1.eventually_lt_const hDx).and ((c1.neg.eventually_lt c2 hEx).and
      (eventually_gt_nhds hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min δ ε / 2 with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηδ : η < δ := by have := min_le_left δ ε; rw [hη]; linarith [lt_min hδ hε]
  have hηε : η < ε := by have := min_le_right δ ε; rw [hη]; linarith [lt_min hδ hε]
  obtain ⟨d1, d2, d3⟩ := hball (y := x - η) (by rw [Real.dist_eq]; rw [abs_of_neg] <;> linarith)
  obtain ⟨f1, f2, f3⟩ := hball (y := x + η) (by rw [Real.dist_eq]; rw [abs_of_pos] <;> linarith)
  have hE1 : 0 < E.eval (x - η) := by linarith
  have hE2 : 0 < E.eval (x + η) := by linarith
  obtain ⟨j, m, hj, hm1, hm2⟩ := choose_paths (b1 := x - η - 1) (b := x - 1) (b2 := x + η - 1)
    (k1 := -D.eval (x - η) / E.eval (x - η)) (k2 := -D.eval (x + η) / E.eval (x + η))
    (by linarith) (by linarith) (by linarith) (div_pos (by linarith) hE1)
    ((div_lt_one hE2).2 f2)
  -- the graph
  obtain ⟨V', hV', G', p', hG', hc'⟩ := ext_total (ext_paths (2 * j) m hH hle huv)
  set F : Polynomial ℝ := (sd Polynomial.X (2 * j)).1 ^ m * E + (sd Polynomial.X (2 * j)).2 ^ m * D
    with hF
  have hsd : ∀ y : ℝ, sd y (2 * j) = ((sd (Polynomial.X : Polynomial ℝ) (2 * j)).1.eval y,
      (sd (Polynomial.X : Polynomial ℝ) (2 * j)).2.eval y) := by
    intro y
    have := sd_map (Polynomial.evalRingHom y) Polynomial.X (2 * j)
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_X] using this
  have hFy : ∀ y : ℝ, F.eval y = (sd y (2 * j)).1 ^ m * E.eval y + (sd y (2 * j)).2 ^ m * D.eval y := by
    intro y
    rw [hF, hsd y]; simp
  have hFc : IsChromaticPolynomial G' F := by
    intro q
    rw [hFy, card_coloring]
    have h1 := congrArg (Int.cast : ℤ → ℝ) (hc' q)
    have h2 := sd_map (Int.castRingHom ℝ) (q : ℤ) (2 * j)
    simp only [eq_intCast, Int.cast_natCast] at h2
    push_cast at h1
    rw [h1, hDc, hEc, h2]
  -- the sign at a point `y > 2`
  have key : ∀ y : ℝ, 2 < y → ∃ s : ℝ, 0 < s ∧ F.eval y
      = s * (E.eval y * (((y - 1)^(2 * j + 1) - (y - 1)) / ((y - 1)^(2 * j + 1) + 1))^m + D.eval y) := by
    intro y hy
    obtain ⟨g1, g2⟩ := sd_closed y (2 * j)
    have ho : (-1 : ℝ)^(2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
    rw [ho] at g1 g2
    have hp : 0 < (y - 1)^(2 * j + 1) := pow_pos (by linarith) _
    have hy0 : y ≠ 0 := by linarith
    have g3 : 0 < (sd y (2 * j)).2 := by
      have : 0 < y * (sd y (2 * j)).2 := by rw [g2]; linarith
      exact pos_of_mul_pos_right this (by linarith)
    have g4 : ((y - 1)^(2 * j + 1) - (y - 1)) / ((y - 1)^(2 * j + 1) + 1)
        = (sd y (2 * j)).1 / (sd y (2 * j)).2 := by
      have e1 : (y - 1)^(2 * j + 1) - (y - 1) = y * (sd y (2 * j)).1 := by rw [g1]; ring
      have e2 : (y - 1)^(2 * j + 1) + 1 = y * (sd y (2 * j)).2 := by rw [g2]; ring
      rw [e1, e2, mul_div_mul_left _ _ hy0]
    refine ⟨(sd y (2 * j)).2 ^ m, pow_pos g3 m, ?_⟩
    rw [hFy, g4, div_pow]
    have := (pow_pos g3 m).ne'
    field_simp
  have hF1 : F.eval (x - η) < 0 := by
    obtain ⟨s, hs, e⟩ := key (x - η) d3
    rw [e]
    refine mul_neg_of_pos_of_neg hs ?_
    rw [lt_div_iff₀ hE1] at hm1
    linarith
  have hF2 : 0 < F.eval (x + η) := by
    obtain ⟨s, hs, e⟩ := key (x + η) f3
    rw [e]
    refine mul_pos hs ?_
    rw [div_lt_iff₀ hE2] at hm2
    linarith
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := intermediate_value_Icc (by linarith : x - η ≤ x + η)
    F.continuous.continuousOn ⟨hF1.le, hF2.le⟩
  refine ⟨y, ⟨V', hV', G', F, hG'.isPlanar, hFc, hy⟩, ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.2 ⟨by linarith, by linarith⟩) hηε

/-- **Thomassen's 1997 conjecture** (Conjecture 1.1 in Perrett and Thomassen): the real chromatic
roots of planar graphs are dense in `[3, 4]`. -/
theorem thomassen_conjecture : Icc (3 : ℝ) 4 ⊆ closure planarRoots := by
  have h1 : Ioo (3 : ℝ) 4 ∩ {(5 + √5) / 2}ᶜ ⊆ closure planarRoots := fun x hx =>
    near_root (by linarith [hx.1.1]) (neg_of_ne hx.1.1 hx.1.2 hx.2)
  have h2 : Ioo (3 : ℝ) 4 ⊆ closure (Ioo (3 : ℝ) 4 ∩ {(5 + √5) / 2}ᶜ) :=
    (dense_compl_singleton _).open_subset_closure_inter isOpen_Ioo
  rw [← closure_Ioo (by norm_num : (3 : ℝ) ≠ 4)]
  exact closure_minimal (h2.trans (closure_minimal h1 isClosed_closure)) isClosed_closure

/-! ### Down to 2, and the full interval -/

/-- Points for the complete graph on four vertices. -/
def k4pos : Fin 4 → ℤ × ℤ := ![(0, 0), (6, 0), (0, 6), (2, 1)]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
lemma k4_straight : Straight (⊤ : SimpleGraph (Fin 4)) (fun i => toP (k4pos i)) := by
  have h1 : ∀ i j, k4pos i = k4pos j → i = j := by decide +kernel
  have h2 : ∀ i j k : Fin 4, i ≠ j → k ≠ i → k ≠ j → Off (k4pos i) (k4pos j) (k4pos k) := by
    decide +kernel
  have h3 : ∀ i j k l : Fin 4, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      Apart (k4pos i) (k4pos j) (k4pos k) (k4pos l) := by decide +kernel
  refine ⟨fun i j e => h1 i j (toP_inj e), ?_, ?_⟩
  · intro i j k hij hk
    by_contra hne
    push Not at hne
    exact not_mem_of_off (h2 i j k hij hne.1 hne.2) hk
  · intro i j k l hij hkl g1 g2 g3 g4
    exact disjoint_of_apart (h3 i j k l hij hkl g1 g2 g3 g4)

/-- `K₄` is negative on `(2, 3)`. -/
theorem neg_two_three {x : ℝ} (h0 : 2 < x) (h1 : x < 3) : Neg x := by
  refine ⟨Fin 4, inferInstance, ⊤, _, descPochhammer ℝ 4, k4_straight, ?_, ?_⟩
  · intro q
    rw [descPochhammer_eval_eq_descFactorial, card_coloring]
    have e : {c : Fin 4 → Fin q // Proper ⊤ c} ≃ (Fin 4 ↪ Fin q) :=
      { toFun := fun c => ⟨c.1, fun a b hab => by
          by_contra hne; exact c.2 a b hne hab⟩
        invFun := fun f => ⟨f, fun a b hab h => hab (f.injective h)⟩
        left_inv := fun c => rfl
        right_inv := fun f => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
    simp
  · have e : (descPochhammer ℝ 4).eval x = x * (x - 1) * (x - 2) * (x - 3) := by
      simp [descPochhammer_succ_eval]
    rw [e]
    have : 0 < x * (x - 1) * (x - 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact mul_neg_of_pos_of_neg this (by linarith)

/-- The real chromatic roots of planar graphs are dense in `[2, 4]`. -/
theorem dense_two_four : Icc (2 : ℝ) 4 ⊆ closure planarRoots := by
  have h1 : Icc (2 : ℝ) 3 ⊆ closure planarRoots := by
    rw [← closure_Ioo (by norm_num : (2 : ℝ) ≠ 3)]
    exact closure_minimal (fun x hx => near_root hx.1 (neg_two_three hx.1 hx.2)) isClosed_closure
  intro x hx
  rcases le_total x 3 with h | h
  · exact h1 ⟨hx.1, h⟩
  · exact thomassen_conjecture ⟨h, hx.2⟩

/-- Density in the whole interval `[32/27, 4]`, given the theorem of Thomassen (1997), quoted by
Perrett and Thomassen as: "the chromatic roots of planar graphs are dense in the interval from
32/27 to 3". Only the part `[32/27, 2]` is needed. -/
theorem dense_full (thomassen1997 : Icc (32 / 27 : ℝ) 2 ⊆ closure planarRoots) :
    Icc (32 / 27 : ℝ) 4 ⊆ closure planarRoots := by
  intro x hx
  rcases le_total x 2 with h | h
  · exact thomassen1997 ⟨hx.1, h⟩
  · exact dense_two_four ⟨h, hx.2⟩

end PCD
