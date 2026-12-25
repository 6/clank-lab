import GridGonality.Defs

/-! Edge isoperimetry for grids, by induction on the dimension. -/

open Finset
open scoped Classical

namespace GridGonality

/-- `φ(s) = min(4s, 1, 4 - 4s)`. -/
def phi (s : ℚ) : ℚ := min (4 * s) (min 1 (4 - 4 * s))

theorem phi_le1 (s : ℚ) : phi s ≤ 4 * s := min_le_left _ _
theorem phi_le2 (s : ℚ) : phi s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
theorem phi_le3 (s : ℚ) : phi s ≤ 4 - 4 * s := (min_le_right _ _).trans (min_le_right _ _)
theorem phi_symm (s : ℚ) : phi (1 - s) = phi s := by
  unfold phi
  rw [show 4 * (1 - s) = 4 - 4 * s by ring, show 4 - (4 - 4 * s) = 4 * s by ring,
    min_left_comm, min_comm (4 - 4 * s), min_left_comm]
theorem phi_lo {s : ℚ} (h : s ≤ 1 / 4) : phi s = 4 * s := by
  unfold phi; rw [min_eq_left]; exact le_min (by linarith) (by linarith)
theorem phi_mid {s : ℚ} (h : 1 / 4 ≤ s) (h' : s ≤ 3 / 4) : phi s = 1 := by
  unfold phi; rw [min_eq_left (by linarith : (1 : ℚ) ≤ 4 - 4 * s), min_eq_right (by linarith)]
theorem phi_hi {s : ℚ} (h : 3 / 4 ≤ s) : phi s = 4 - 4 * s := by
  rw [← phi_symm, phi_lo (by linarith)]; ring

/-- Concavity of `φ`. -/
theorem phi_chord {p a M : ℚ} (h1 : p ≤ a) (h2 : a ≤ M) :
    phi p * (M - a) + phi M * (a - p) ≤ phi a * (M - p) := by
  have ha : 0 ≤ a - p := by linarith
  have hb : 0 ≤ M - a := by linarith
  have key : ∀ α β : ℚ, phi p ≤ α * p + β → phi M ≤ α * M + β →
      phi p * (M - a) + phi M * (a - p) ≤ (α * a + β) * (M - p) := by
    intro α β hp hM
    nlinarith [mul_le_mul_of_nonneg_right hp hb, mul_le_mul_of_nonneg_right hM ha]
  have k1 := key 4 0 (by linarith [phi_le1 p]) (by linarith [phi_le1 M])
  have k2 := key 0 1 (by linarith [phi_le2 p]) (by linarith [phi_le2 M])
  have k3 := key (-4) 4 (by linarith [phi_le3 p]) (by linarith [phi_le3 M])
  rcases min_choice (4 * a) (min 1 (4 - 4 * a)) with h | h
  · have : phi a = 4 * a := h
    rw [this]; linarith
  · rcases min_choice 1 (4 - 4 * a) with h' | h'
    · have : phi a = 1 := h.trans h'
      rw [this]; linarith
    · have : phi a = 4 - 4 * a := h.trans h'
      rw [this]; linarith

/-- Case A. -/
theorem two_point_A {p s M : ℚ} (h1 : p ≤ s) (h2 : s ≤ M) (hp : p ≤ 1 / 4)
    (hM : 1 / 4 ≤ M) (hM' : M ≤ 3 / 4) :
    phi s * (M - p) ≤ phi p * (M - s) + phi M * (s - p) + (M - p) ^ 2 := by
  rw [phi_lo hp, phi_mid hM hM']
  set x := M - s with hx
  set y := s - p with hy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hT : M - p = x + y := by rw [hx, hy]; ring
  by_contra hcon
  push Not at hcon
  have hT0 : 0 ≤ M - p := by linarith
  have c1 := mul_le_mul_of_nonneg_right (phi_le1 s) hT0
  have c2 := mul_le_mul_of_nonneg_right (phi_le2 s) hT0
  have e1 : 4 * s * (M - p) = 4 * p * x + 4 * M * y := by rw [hx, hy]; ring
  have a1 : (M - p) ^ 2 < (1 - 4 * p) * x := by nlinarith
  have a2 : (M - p) ^ 2 < (4 * M - 1) * y := by nlinarith
  have m1 : (M - p) ^ 2 * (M - p) ^ 2 < ((1 - 4 * p) * x) * ((4 * M - 1) * y) :=
    mul_lt_mul'' a1 a2 (by positivity) (by positivity)
  have u1 : (1 - 4 * p) * (4 * M - 1) ≤ 4 * (M - p) ^ 2 := by
    nlinarith [sq_nonneg ((1 - 4 * p) - (4 * M - 1))]
  have u2 : 4 * (x * y) ≤ (M - p) ^ 2 := by rw [hT]; nlinarith [sq_nonneg (x - y)]
  have u3 : 0 ≤ (1 - 4 * p) * (4 * M - 1) := mul_nonneg (by linarith) (by linarith)
  have u4 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have := mul_le_mul u1 u2 (by linarith) (by positivity)
  nlinarith

theorem two_point {p s M : ℚ} (h1 : p ≤ s) (h2 : s ≤ M) (h0 : 0 ≤ p) (h3 : M ≤ 1) :
    phi s * (M - p) ≤ phi p * (M - s) + phi M * (s - p) + (M - p) ^ 2 := by
  have hT0 : 0 ≤ M - p := by linarith
  have hx0 : 0 ≤ M - s := by linarith
  have hy0 : 0 ≤ s - p := by linarith
  have c1 := mul_le_mul_of_nonneg_right (phi_le1 s) hT0
  have c2 := mul_le_mul_of_nonneg_right (phi_le2 s) hT0
  have c3 := mul_le_mul_of_nonneg_right (phi_le3 s) hT0
  rcases le_total M (1 / 4) with hM | hM
  · rw [phi_lo (hM.trans' (h1.trans h2)), phi_lo hM]; nlinarith [sq_nonneg (M - p)]
  rcases le_total (3 / 4) p with hp | hp
  · rw [phi_hi hp, phi_hi (hp.trans (h1.trans h2))]; nlinarith [sq_nonneg (M - p)]
  rcases le_total p (1 / 4) with hp' | hp'
  · rcases le_total M (3 / 4) with hM' | hM'
    · exact two_point_A h1 h2 hp' hM hM'
    · rw [phi_lo hp', phi_hi hM']
      rcases le_total p (1 - M) with hpq | hpq
      · rcases le_total (M - p) (4 * (s - p)) with hl | hl
        · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - M - p) (by linarith : 0 ≤ 4 * (s - p) - (M - p)),
            mul_nonneg h0 hT0]
        · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * M - 1) (by linarith : 0 ≤ (M - p) - 4 * (s - p)),
            mul_nonneg hT0 (by linarith : 0 ≤ 1 - M - p)]
      · rcases le_total (M - p) (4 * (M - s)) with hl | hl
        · nlinarith [mul_nonneg (by linarith : 0 ≤ p - (1 - M)) (by linarith : 0 ≤ 4 * (M - s) - (M - p)),
            mul_nonneg (by linarith : 0 ≤ 1 - M) hT0]
        · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * p) (by linarith : 0 ≤ (M - p) - 4 * (M - s)),
            mul_nonneg hT0 (by linarith : 0 ≤ p - (1 - M))]
  · rcases le_total M (3 / 4) with hM' | hM'
    · rw [phi_mid hp' hp, phi_mid hM hM']; nlinarith [sq_nonneg (M - p)]
    · have := two_point_A (p := 1 - M) (s := 1 - s) (M := 1 - p) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      rw [phi_symm, phi_symm, phi_symm] at this
      nlinarith

/-- The scalar inequality in the proof of Lemma 2, multiplied by the number `m` of terms. -/
theorem scalar {m : ℕ} (hm : 0 < m) (a : Fin m → ℚ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1)
    {j k : Fin m} (hj : ∀ i, a i ≤ a j) (hk : ∀ i, a k ≤ a i) :
    m * phi ((∑ i, a i) / m) ≤ ∑ i, phi (a i) + m * (a j - a k) := by
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  set s := (∑ i, a i) / m with hs
  have hsum : ∑ i, a i = m * s := by rw [hs]; field_simp
  rcases (hk j).eq_or_lt with he | hlt
  · have hc : ∀ i, a i = a j := fun i => le_antisymm (hj i) (he ▸ hk i)
    have : s = a j := by
      have : (m : ℚ) * s = m * a j := by rw [← hsum]; simp [hc]
      exact mul_left_cancel₀ hmQ.ne' this
    simp [this, hc]
  · have hsk : a k ≤ s := by
      have : ∑ _i : Fin m, a k ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hk i
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact le_of_mul_le_mul_left this hmQ
    have hsj : s ≤ a j := by
      have : ∑ i, a i ≤ ∑ _i : Fin m, a j := Finset.sum_le_sum fun i _ => hj i
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact le_of_mul_le_mul_left this hmQ
    have t := two_point hsk hsj (h0 k) (h1 j)
    have c : ∑ i, (phi (a k) * (a j - a i) + phi (a j) * (a i - a k)) ≤
        ∑ i, phi (a i) * (a j - a k) := Finset.sum_le_sum fun i _ => phi_chord (hk i) (hj i)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum] at c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at c
    have hT : 0 < a j - a k := by linarith
    refine le_of_mul_le_mul_right ?_ hT
    nlinarith [mul_le_mul_of_nonneg_left t hmQ.le]

/-- The normalized isoperimetric inequality with parameter `L`. -/
def IsoP {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ S : Finset V, (Fintype.card V : ℚ) * phi (S.card / Fintype.card V) ≤ L * bd G S

theorem IsoP.of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {L : ℕ} (e : G ≃g H) (h : IsoP H L) : IsoP G L := by
  intro S
  have h1 := h (S.map e.toEquiv.toEmbedding)
  have h2 : bd H (S.map e.toEquiv.toEmbedding) = bd G S := by
    unfold bd
    symm
    refine Finset.card_equiv (e.toEquiv.prodCongr e.toEquiv) fun p => ?_
    have hm : ∀ x, e.toEquiv x ∈ S.map e.toEquiv.toEmbedding ↔ x ∈ S := fun x =>
      Finset.mem_map' e.toEquiv.toEmbedding
    simp only [mem_filter, mem_univ, true_and]
    change _ ↔ e.toEquiv p.1 ∈ _ ∧ e.toEquiv p.2 ∉ _ ∧ H.Adj (e p.1) (e p.2)
    rw [hm, hm, e.map_adj_iff]
  rwa [h2, Finset.card_map, ← Fintype.card_congr e.toEquiv] at h1

/-- Layer of `S` over `i`. -/
noncomputable def layer {m : ℕ} {W : Type*} [Fintype W] (S : Finset (Fin m × W)) (i : Fin m) :
    Finset W := univ.filter fun y => (i, y) ∈ S

theorem card_eq_sum_layer {m : ℕ} {W : Type*} [Fintype W] (S : Finset (Fin m × W)) :
    S.card = ∑ i, (layer S i).card := by
  rw [← Finset.card_sigma]
  exact Finset.card_equiv (Equiv.sigmaEquivProd (Fin m) W).symm fun p => by simp [layer]

theorem bd_ge {m : ℕ} {W : Type*} [Fintype W] (H : SimpleGraph W) (S : Finset (Fin m × W))
    (j k : Fin m) :
    ∑ i, bd H (layer S i) + (layer S j \ layer S k).card ≤ bd (SimpleGraph.pathGraph m □ H) S := by
  have hconn : (SimpleGraph.pathGraph m).Preconnected := SimpleGraph.pathGraph_preconnected m
  have cross : ∀ y : W, ∃ r : Fin m × Fin m, y ∈ layer S j \ layer S k →
      (SimpleGraph.pathGraph m).Adj r.1 r.2 ∧ (r.1, y) ∈ S ∧ (r.2, y) ∉ S := by
    intro y
    by_cases hy : y ∈ layer S j \ layer S k
    · simp only [layer, mem_sdiff, mem_filter, mem_univ, true_and] at hy
      obtain ⟨w⟩ := hconn j k
      obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart {i | (i, y) ∈ S} hy.1 hy.2
      exact ⟨(d.fst, d.snd), fun _ => ⟨d.adj, h1, h2⟩⟩
    · exact ⟨(j, j), fun h => absurd h hy⟩
  choose r hr using cross
  let A : Finset ((Fin m × W) × (Fin m × W)) :=
    ((univ : Finset (Fin m)).sigma fun i => (univ : Finset (W × W)).filter fun p =>
      p.1 ∈ layer S i ∧ p.2 ∉ layer S i ∧ H.Adj p.1 p.2).image
        fun x => ((x.1, x.2.1), (x.1, x.2.2))
  let B : Finset ((Fin m × W) × (Fin m × W)) :=
    (layer S j \ layer S k).image fun y => (((r y).1, y), ((r y).2, y))
  have hA : A.card = ∑ i, bd H (layer S i) := by
    rw [Finset.card_image_of_injOn, Finset.card_sigma]; · rfl
    rintro ⟨i, a, b⟩ _ ⟨i', a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h; rfl
  have hB : B.card = (layer S j \ layer S k).card :=
    Finset.card_image_of_injOn fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact h.1.2
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, mem_image] at hxA hxB
    obtain ⟨a, -, rfl⟩ := hxA
    obtain ⟨y, hy, h⟩ := hxB
    simp only [Prod.mk.injEq] at h
    have := (hr y hy).1
    rw [h.1.1, h.2.1] at this
    exact this.ne rfl
  rw [← hA, ← hB, ← Finset.card_union_of_disjoint hdis, bd]
  refine Finset.card_le_card (Finset.union_subset ?_ ?_)
  · intro x hx
    simp only [A, mem_image, mem_sigma, mem_univ, true_and, mem_filter, layer] at hx
    obtain ⟨a, ⟨h1, h2, h3⟩, rfl⟩ := hx
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.boxProd_adj]
    exact ⟨h1, h2, by simp [h3]⟩
  · intro x hx
    simp only [B, mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := hr y hy
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.boxProd_adj]
    exact ⟨h2, h3, by simp [h1]⟩

/-- Induction step of Lemma 2. -/
theorem IsoP.step {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W} {L m : ℕ}
    (hm : 0 < m) (hmL : m ≤ L) (h : IsoP H L) : IsoP (SimpleGraph.pathGraph m □ H) L := by
  intro S
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hn : (0 : ℚ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  set n : ℚ := ((Fintype.card W : ℕ) : ℚ) with hndef
  let a : Fin m → ℚ := fun i => (layer S i).card / n
  obtain ⟨j, hj⟩ := Finite.exists_max a
  obtain ⟨k, hk⟩ := Finite.exists_min a
  have h1 := scalar hm a (fun i => by positivity)
    (fun i => by
      rw [div_le_one hn, hndef]; exact_mod_cast Finset.card_le_univ _) hj hk
  have hb : (∑ i, (bd H (layer S i) : ℚ)) + ((layer S j).card - (layer S k).card : ℚ)
      ≤ bd (SimpleGraph.pathGraph m □ H) S := by
    have h2 := bd_ge H S j k
    have h3 := Finset.le_card_sdiff (layer S k) (layer S j)
    have h4 : (layer S j).card ≤ (layer S j \ layer S k).card + (layer S k).card := by omega
    have h2' : (∑ i, (bd H (layer S i) : ℚ)) + ((layer S j \ layer S k).card : ℚ)
      ≤ bd (SimpleGraph.pathGraph m □ H) S := by exact_mod_cast h2
    have h4' : ((layer S j).card : ℚ) ≤ (layer S j \ layer S k).card + (layer S k).card := by
      exact_mod_cast h4
    linarith
  have hs : (∑ i, a i) / m = S.card / (Fintype.card (Fin m × W) : ℚ) := by
    rw [← Finset.sum_div, card_eq_sum_layer S, Fintype.card_prod, Fintype.card_fin]
    push_cast; rw [div_div, mul_comm]
  have hl : ∑ i, n * phi (a i) ≤ ∑ i, (L : ℚ) * bd H (layer S i) :=
    Finset.sum_le_sum fun i _ => h (layer S i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hl
  have ha : n * (a j - a k) = (layer S j).card - (layer S k).card := by
    simp only [a]; field_simp
  have hd : 0 ≤ a j - a k := by linarith [hk j]
  have hLm : (m : ℚ) ≤ L := by exact_mod_cast hmL
  rw [← hs, Fintype.card_prod, Fintype.card_fin]
  push_cast
  calc (m : ℚ) * n * phi ((∑ i, a i) / m) = n * (m * phi ((∑ i, a i) / m)) := by ring
    _ ≤ n * (∑ i, phi (a i) + m * (a j - a k)) := mul_le_mul_of_nonneg_left h1 hn.le
    _ = n * ∑ i, phi (a i) + m * (n * (a j - a k)) := by ring
    _ ≤ L * ∑ i, (bd H (layer S i) : ℚ) + L * (n * (a j - a k)) :=
        add_le_add hl (mul_le_mul_of_nonneg_right hLm (mul_nonneg hn.le hd))
    _ = L * (∑ i, (bd H (layer S i) : ℚ) + ((layer S j).card - (layer S k).card)) := by
        rw [ha]; ring
    _ ≤ L * bd (SimpleGraph.pathGraph m □ H) S := mul_le_mul_of_nonneg_left hb (by positivity)

/-- Splitting off the first side of a grid. -/
def gridIso {d : ℕ} (m : Fin (d + 1) → ℕ) :
    grid m ≃g (SimpleGraph.pathGraph (m 0) □ grid fun i => m i.succ) where
  toEquiv := (Fin.consEquiv fun i => Fin (m i)).symm
  map_rel_iff' := by
    intro x y
    simp only [Fin.consEquiv, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Equiv.coe_fn_symm_mk]
    constructor
    · rintro (⟨h, h'⟩ | ⟨⟨i, h, h'⟩, h''⟩)
      · refine ⟨0, fun j hj => ?_, h⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
        exact congrFun h' j
      · refine ⟨i.succ, fun j hj => ?_, h'⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact h''
        · exact h j fun e => hj (e ▸ rfl)
    · rintro ⟨i, h, h'⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact Or.inl ⟨h', funext fun j => h j.succ (Fin.succ_ne_zero j)⟩
      · exact Or.inr ⟨⟨i, fun j hj => h j.succ fun e => hj (Fin.succ_injective _ e), h'⟩,
          h 0 (Fin.succ_ne_zero i).symm⟩

/-- Lemma 2 in normalized form. -/
theorem grid_isoP {L : ℕ} : ∀ {d : ℕ} (m : Fin d → ℕ), (∀ i, 0 < m i) → (∀ i, m i ≤ L) →
    IsoP (grid m) L
  | 0, m, _, _ => by
    intro S
    have hc : Fintype.card (∀ i : Fin 0, Fin (m i)) = 1 := by simp
    have : S.card = 0 ∨ S.card = 1 := by have := Finset.card_le_univ S; omega
    have hz : phi ((S.card : ℚ) / (1 : ℕ)) = 0 := by
      rcases this with h | h <;> rw [h] <;> norm_num [phi]
    rw [hc, hz, mul_zero]; positivity
  | d + 1, m, h0, h1 => by
    have : Nonempty (∀ i : Fin d, Fin (m i.succ)) := ⟨fun i => ⟨0, h0 _⟩⟩
    exact IsoP.of_iso (gridIso m)
      ((grid_isoP (fun i => m i.succ) (fun i => h0 _) fun i => h1 _).step (h0 0) (h1 0))

/-- Lemma 2: `L |∂S| ≥ min(4|S|, N, 4(N - |S|))`. -/
theorem edge_isoperimetry {d L : ℕ} (m : Fin d → ℕ) (h0 : ∀ i, 0 < m i) (h1 : ∀ i, m i ≤ L)
    (S : Finset (∀ i, Fin (m i))) :
    min (4 * S.card) (min (∏ i, m i) (4 * (∏ i, m i - S.card))) ≤ L * bd (grid m) S := by
  have h := grid_isoP m h0 h1 S
  have hc : Fintype.card (∀ i, Fin (m i)) = ∏ i, m i := by simp
  have hle := Finset.card_le_univ S
  rw [hc] at h hle
  have hN : (0 : ℚ) < ((∏ i, m i : ℕ) : ℚ) := by exact_mod_cast Finset.prod_pos fun i _ => h0 i
  set N := ∏ i, m i
  have e : (N : ℚ) * phi (S.card / N) = min (4 * (S.card : ℚ)) (min (N : ℚ) (4 * (N - S.card))) := by
    unfold phi
    rw [mul_min_of_nonneg _ _ hN.le, mul_min_of_nonneg _ _ hN.le]
    congr 1
    · field_simp
    · congr 1
      · ring
      · field_simp
  rw [e] at h
  have : ((min (4 * S.card) (min N (4 * (N - S.card))) : ℕ) : ℚ) ≤ ((L * bd (grid m) S : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hle]; exact h
  exact_mod_cast this

theorem cut_dichotomy {d L : ℕ} (m : Fin d → ℕ) (h0 : ∀ i, 0 < m i) (h1 : ∀ i, m i ≤ L)
    (S : Finset (∀ i, Fin (m i))) (hS : L * bd (grid m) S < ∏ i, m i) :
    4 * S.card < ∏ i, m i ∨ 3 * ∏ i, m i < 4 * S.card := by
  have h := edge_isoperimetry m h0 h1 S
  omega

theorem grid_connected {d : ℕ} (m : Fin d → ℕ) (h0 : ∀ i, 0 < m i) : (grid m).Connected := by
  have : Nonempty (∀ i, Fin (m i)) := ⟨fun i => ⟨0, h0 i⟩⟩
  refine ⟨fun q v => ?_⟩
  by_contra hv
  let U : Finset (∀ i, Fin (m i)) := univ.filter fun x => (grid m).Reachable q x
  have hb : bd (grid m) U = 0 := by
    unfold bd
    refine Finset.card_eq_zero.mpr ?_
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨h1, h2, h3⟩
    simp only [U, mem_filter, mem_univ, true_and] at h1 h2
    exact h2 (h1.trans h3.reachable)
  have h := edge_isoperimetry (L := ∑ i, m i) m h0
    (fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) U
  have hN : 0 < ∏ i, m i := Finset.prod_pos fun i _ => h0 i
  have h1 : 0 < U.card := Finset.card_pos.mpr ⟨q, by simp [U]⟩
  have h2 : U.card < ∏ i, m i := by
    have : U.card < Fintype.card (∀ i, Fin (m i)) :=
      Finset.card_lt_univ_of_notMem (x := v) (by simpa [U] using hv)
    simpa using this
  rw [hb] at h
  omega

end GridGonality
