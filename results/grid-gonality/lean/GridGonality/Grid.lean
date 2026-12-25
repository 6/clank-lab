import GridGonality.Lower
import GridGonality.Iso

/-! Burning in grids, the upper bound, and the main theorem. -/

open Finset
open scoped Classical

namespace GridGonality

/-- Translation of a smaller grid into a larger one. -/
def emb {d : ℕ} {m m' : Fin d → ℕ} (o : Fin d → ℕ) (h : ∀ j, o j + m' j ≤ m j)
    (x : ∀ i, Fin (m' i)) : ∀ i, Fin (m i) :=
  fun j => ⟨o j + (x j).val, by have := (x j).isLt; have := h j; omega⟩

theorem emb_inj {d : ℕ} {m m' : Fin d → ℕ} (o : Fin d → ℕ) (h : ∀ j, o j + m' j ≤ m j) :
    Function.Injective (emb o h) := by
  intro x y hxy
  funext j
  have := congrArg Fin.val (congrFun hxy j)
  simp only [emb] at this
  exact Fin.ext (by omega)

theorem emb_adj {d : ℕ} {m m' : Fin d → ℕ} (o : Fin d → ℕ) (h : ∀ j, o j + m' j ≤ m j)
    {x y : ∀ i, Fin (m' i)} (hxy : (grid m').Adj x y) : (grid m).Adj (emb o h x) (emb o h y) := by
  obtain ⟨i, h1, h2⟩ := hxy
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp only [emb, h1 j hj]
  · simp only [emb]; omega

/-- Burnt sets only grow when passing to a larger graph. -/
theorem closed_preimage {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : W → V) (he : Function.Injective e)
    (hadj : ∀ x y, H.Adj x y → G.Adj (e x) (e y)) {c : V → ℕ} {U : Finset V} (hU : Closed G c U) :
    Closed H (c ∘ e) (univ.filter fun x => e x ∈ U) := by
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv
  refine le_trans ?_ (hU (e v) hv)
  refine Finset.card_le_card_of_injOn e (fun w hw => ?_) he.injOn
  simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
  exact ⟨hw.1, hadj _ _ hw.2⟩

/-- Lemma 3. -/
theorem burning {d L : ℕ} (i₀ : Fin d) : ∀ (n : ℕ) (m : Fin d → ℕ), ∏ i, m i = n →
    (∀ i, 0 < m i) → (∀ i, m i ≤ L) → m i₀ = L →
    ∀ c : (∀ i, Fin (m i)) → ℕ, L * ∑ v, c v < ∏ i, m i →
    ∃ q, c q = 0 ∧ ∀ U : Finset (∀ i, Fin (m i)), q ∈ U → Closed (grid m) c U →
      3 * ∏ i, m i < 4 * U.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hn h0 h1 hi₀ c hc
  have hN : 0 < ∏ i, m i := Finset.prod_pos fun i _ => h0 i
  by_cases hex : ∃ i, i ≠ i₀ ∧ 2 ≤ m i
  · obtain ⟨i, hii, hi2⟩ := hex
    set R := ∏ j ∈ univ.erase i, m j with hR
    have hRpos : 0 < R := Finset.prod_pos fun j _ => h0 j
    have hprod : ∏ j, m j = m i * R := (Finset.mul_prod_erase _ _ (mem_univ i)).symm
    have hupd : ∀ a, ∏ j, Function.update m i a j = a * R := by
      intro a
      rw [← Finset.mul_prod_erase _ _ (mem_univ i), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    -- one part, at offset `o`, of side `a ≥ m i / 3`
    have fits : ∀ (o a : ℕ), o + a ≤ m i →
        ∀ j, (Function.update (0 : Fin d → ℕ) i o) j + Function.update m i a j ≤ m j := by
      intro o a hoa j
      by_cases hj : j = i
      · subst hj; simpa using hoa
      · simp [hj]
    have part : ∀ (o a : ℕ), 0 < a → a < m i → m i ≤ 3 * a → ∀ hoa : o + a ≤ m i,
        L * ∑ x, c (emb (Function.update 0 i o) (fits o a hoa) x) < a * R →
        ∃ q, c q = 0 ∧ ∀ U : Finset (∀ i, Fin (m i)), q ∈ U → Closed (grid m) c U →
          3 * ∏ i, m i < 4 * U.card := by
      intro o a ha0 ha1 ha3 hoa hsum
      have hh := fits o a hoa
      obtain ⟨q, hq0, hq⟩ := ih (a * R)
        (by rw [← hn, hprod]; exact Nat.mul_lt_mul_of_pos_right ha1 hRpos)
        (Function.update m i a) (hupd a)
        (fun j => by
          by_cases hj : j = i
          · subst hj; simpa using ha0
          · simpa [hj] using h0 j)
        (fun j => by
          by_cases hj : j = i
          · subst hj; simpa using ha1.le.trans (h1 _)
          · simpa [hj] using h1 j)
        (by rw [Function.update_of_ne (Ne.symm hii)]; exact hi₀)
        (c ∘ emb (Function.update 0 i o) hh) (by rw [hupd]; exact hsum)
      refine ⟨emb (Function.update 0 i o) hh q, hq0, fun U hqU hU => ?_⟩
      have h2 := (hq _ (by simpa using hqU) (closed_preimage (H := grid (Function.update m i a))
        _ (emb_inj _ hh) (fun x y => emb_adj _ hh) hU)).trans_le (Nat.mul_le_mul_left 4
          (Finset.card_le_card_of_injOn (t := U) (emb (Function.update 0 i o) hh)
            (fun w hw => by simpa using hw) (emb_inj _ hh).injOn))
      have h4 := bd_le_of_closed (grid m) hU
      have h5 := cut_dichotomy m h0 h1 U ((Nat.mul_le_mul_left L h4).trans_lt hc)
      rw [hupd] at h2
      have h6 : m i * R ≤ 3 * a * R := Nat.mul_le_mul_right R ha3
      rw [hprod] at h5 ⊢
      rw [Nat.mul_assoc] at h6
      rcases h5 with h5 | h5
      · exfalso; omega
      · exact h5
    by_contra hcon
    have b1 : 0 + m i / 2 ≤ m i := by omega
    have b2 : m i / 2 + (m i - m i / 2) ≤ m i := by omega
    have p1 := mt (part 0 (m i / 2) (by omega) (by omega) (by omega) b1) hcon
    have p2 := mt (part (m i / 2) (m i - m i / 2) (by omega) (by omega) (by omega) b2) hcon
    push Not at p1 p2
    have hadd : (m i / 2) * R + (m i - m i / 2) * R = m i * R := by
      rw [← Nat.add_mul]; congr 1; omega
    have key : ∀ (e₁ : (∀ j, Fin (Function.update m i (m i / 2) j)) → ∀ j, Fin (m j))
        (e₂ : (∀ j, Fin (Function.update m i (m i - m i / 2) j)) → ∀ j, Fin (m j)),
        Function.Injective e₁ → Function.Injective e₂ → (∀ x y, e₁ x ≠ e₂ y) →
        ∑ x, c (e₁ x) + ∑ x, c (e₂ x) ≤ ∑ v, c v := by
      intro e₁ e₂ i1 i2 hne
      rw [← Finset.sum_image (f := c) (s := univ) (g := e₁) i1.injOn,
        ← Finset.sum_image (f := c) (s := univ) (g := e₂) i2.injOn, ← Finset.sum_union]
      · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      · rw [Finset.disjoint_left]
        intro v hv hv'
        simp only [mem_image, mem_univ, true_and] at hv hv'
        obtain ⟨x, rfl⟩ := hv
        obtain ⟨y, hy⟩ := hv'
        exact hne x y hy.symm
    have k := key _ _ (emb_inj _ (fits _ _ b1)) (emb_inj _ (fits _ _ b2)) (fun x y hxy => by
      have h2 := congrArg Fin.val (congrFun hxy i)
      have h3 := (x i).isLt
      simp only [emb, Function.update_self] at h2 h3
      omega) |> Nat.mul_le_mul_left L
    rw [hprod] at hc
    rw [Nat.mul_add] at k
    exact absurd (lt_of_le_of_lt ((Nat.add_le_add p1 p2).trans k) hc) (by omega)
  · -- the grid is a path with no chips
    push Not at hex
    have hL : ∏ i, m i = L := by
      rw [← hi₀]
      exact Finset.prod_eq_single i₀ (fun j _ hj => by have := hex j hj; have := h0 j; omega)
        (fun h => absurd (mem_univ _) h)
    have hz : ∑ v, c v = 0 := by
      rw [hL] at hc
      by_contra hne
      have : L * 1 ≤ L * ∑ v, c v := Nat.mul_le_mul_left L (Nat.one_le_iff_ne_zero.mpr hne)
      omega
    have hz' : ∀ v, c v = 0 := fun v => (Finset.sum_eq_zero_iff.mp hz) v (mem_univ v)
    refine ⟨fun i => ⟨0, h0 i⟩, hz' _, fun U hq hU => ?_⟩
    have hb : bd (grid m) U = 0 := Nat.le_zero.mp (hz ▸ bd_le_of_closed (grid m) hU)
    have h := cut_dichotomy m h0 h1 U (by rw [hb]; simpa using hN)
    have h' := edge_isoperimetry m h0 h1 U
    have : 0 < U.card := Finset.card_pos.mpr ⟨_, hq⟩
    rw [hb] at h'
    omega

/-- Lower bound, multiplied out. -/
theorem grid_lower {d L : ℕ} (m : Fin d → ℕ) (h0 : ∀ i, 0 < m i) (h1 : ∀ i, m i ≤ L) (i₀ : Fin d)
    (hi₀ : m i₀ = L) (D : (∀ i, Fin (m i)) → ℤ) (hD : PosRank (grid m) D) :
    (((∏ i, m i) / L : ℕ) : ℤ) ≤ ∑ v, D v := by
  have hL : 0 < L := hi₀ ▸ h0 i₀
  have hdvd : L ∣ ∏ i, m i := hi₀ ▸ Finset.dvd_prod_of_mem m (mem_univ i₀)
  have hc : Fintype.card (∀ i, Fin (m i)) = ∏ i, m i := by simp
  have conv : ∀ x, x < (∏ i, m i) / L → L * x < ∏ i, m i := fun x hx => by
    rw [mul_comm]; exact (Nat.lt_div_iff_mul_lt_of_dvd hL.ne' hdvd).mp hx
  refine lower_bound (grid_connected m h0) _ (fun S hS => ?_) (fun c hcs => ?_) D hD
  · rw [hc]; exact cut_dichotomy m h0 h1 S (conv _ hS)
  · rw [hc]; exact burning i₀ _ m rfl h0 h1 hi₀ c (conv _ hcs)

/-- One chip on each vertex of an end layer. -/
def endLayer {d : ℕ} (m : Fin d → ℕ) (i₀ : Fin d) (x : ∀ i, Fin (m i)) : ℤ :=
  if (x i₀).val = 0 then 1 else 0

theorem endLayer_posRank {d : ℕ} (m : Fin d → ℕ) (i₀ : Fin d) :
    PosRank (grid m) (endLayer m i₀) := by
  intro q
  set t : ℤ := ((q i₀).val : ℤ) with ht
  let f : (∀ i, Fin (m i)) → ℤ := fun x => max (t - (x i₀).val) 0
  -- a step changes the height by at most one, and only along direction `i₀`
  have adj : ∀ x w, (grid m).Adj x w → (x i₀ = w i₀) ∨
      ((∀ j, j ≠ i₀ → x j = w j) ∧
        ((x i₀).val + 1 = (w i₀).val ∨ (w i₀).val + 1 = (x i₀).val)) := by
    rintro x w ⟨i, h, h'⟩
    by_cases hi : i = i₀
    · subst hi; exact Or.inr ⟨h, h'⟩
    · exact Or.inl (h i₀ (Ne.symm hi))
  have single : ∀ (w₀ : ∀ i, Fin (m i)) (a : ℤ), ∑ w, (if w = w₀ then a else 0) = a := by
    intro w₀ a; simp
  have eqof : ∀ (x w : ∀ i, Fin (m i)) (b : Fin (m i₀)), (∀ j, j ≠ i₀ → x j = w j) →
      (w i₀).val = b.val → w = Function.update x i₀ b := by
    intro x w b h h'
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [Fin.ext_iff, h']
    · simp [hj, h j hj]
  have updadj : ∀ (x : ∀ i, Fin (m i)) (b : Fin (m i₀)), b.val + 1 = (x i₀).val →
      (grid m).Adj x (Function.update x i₀ b) := by
    intro x b hb
    exact ⟨i₀, fun j hj => by simp [hj], Or.inr (by simpa using hb)⟩
  -- case `x` at or beyond level `t`
  have far : ∀ x, t ≤ (x i₀).val → lap (grid m) f x ≤ 0 := by
    intro x hx
    refine Finset.sum_nonpos fun w _ => ?_
    split_ifs
    · simp only [f]; omega
    · exact le_rfl
  have down : ∀ x, 0 < (x i₀).val → (x i₀).val ≤ t → lap (grid m) f x ≤
      if (x i₀).val = t then -1 else 0 := by
    intro x hx0 hxt
    have hb : (x i₀).val - 1 < m i₀ := by have := (x i₀).isLt; omega
    set dn := Function.update x i₀ ⟨(x i₀).val - 1, hb⟩ with hdn
    have hdnv : (dn i₀).val = (x i₀).val - 1 := by simp [hdn]
    have hdna : (grid m).Adj x dn := updadj x _ (by simp; omega)
    by_cases hxt' : ((x i₀).val : ℤ) = t
    · rw [ite_eq_left hxt', ← single dn (-1)]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : w = dn
      · subst hw; simp only [hdna, ite_true, f]; omega
      · simp only [hw, ite_false]; split_ifs
        · simp only [f]; omega
        · exact le_rfl
    · rw [ite_eq_right hxt']
      have hq := (q i₀).isLt
      have hu : (x i₀).val + 1 < m i₀ := by omega
      set up := Function.update x i₀ ⟨(x i₀).val + 1, hu⟩ with hup
      have hupv : (up i₀).val = (x i₀).val + 1 := by simp [hup]
      have hne : up ≠ dn := fun e => by rw [e] at hupv; omega
      have : (0 : ℤ) = ∑ w, ((if w = up then 1 else 0) + (if w = dn then (-1) else 0)) := by
        rw [Finset.sum_add_distrib, single, single]; norm_num
      rw [this]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : w = dn
      · subst hw; simp only [hdna, ite_true, f, Ne.symm hne, ite_false]; omega
      · by_cases hw' : w = up
        · subst hw'; simp only [hw, ite_true, ite_false]; split_ifs
          · simp only [f]; omega
          · norm_num
        · simp only [hw, hw', ite_false]; split_ifs with ha
          · rcases adj x w ha with h | ⟨h, h' | h'⟩
            · simp only [f, h]; omega
            · exact absurd (eqof x w ⟨_, hu⟩ h h'.symm) hw'
            · exact absurd (eqof x w ⟨_, hb⟩ h (by simp; omega)) hw
          · norm_num
  have zero : ∀ x, (x i₀).val = 0 → lap (grid m) f x ≤ if t = 0 then 0 else 1 := by
    intro x hx
    by_cases ht0 : t = 0
    · rw [ite_eq_left ht0]; exact far x (by omega)
    · rw [ite_eq_right ht0]
      have hq := (q i₀).isLt
      have hu : 1 < m i₀ := by omega
      rw [← single (Function.update x i₀ ⟨1, hu⟩) 1]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : w = Function.update x i₀ ⟨1, hu⟩
      · rw [ite_eq_left hw]
        have : (w i₀).val = 1 := by rw [hw]; simp
        split_ifs
        · simp only [f]; omega
        · norm_num
      · rw [ite_eq_right hw]; split_ifs with ha
        · rcases adj x w ha with h | ⟨h, h' | h'⟩
          · simp only [f, h]; omega
          · exact absurd (eqof x w ⟨1, hu⟩ h (by simp; omega)) hw
          · omega
        · exact le_rfl
  refine ⟨fun v => endLayer m i₀ v - lap (grid m) f v, ⟨f, fun v => rfl⟩, fun v => ?_, ?_⟩
  · simp only [endLayer]
    by_cases hv : (v i₀).val = 0
    · have := zero v hv; rw [ite_eq_left hv]; split_ifs at this <;> omega
    · rw [ite_eq_right hv]
      rcases le_total t (v i₀).val with h | h
      · have := far v h; omega
      · have := down v (by omega) h; split_ifs at this <;> omega
  · simp only [endLayer]
    by_cases hv : (q i₀).val = 0
    · have := zero q hv; rw [ite_eq_left hv]; rw [ite_eq_left (by omega)] at this; omega
    · have := down q (by omega) le_rfl; rw [ite_eq_right hv]; rw [ite_eq_left rfl] at this; omega

theorem endLayer_deg {d : ℕ} (m : Fin d → ℕ) (h0 : ∀ i, 0 < m i) (i₀ : Fin d) :
    ∑ v, endLayer m i₀ v = (((∏ i, m i) / m i₀ : ℕ) : ℤ) := by
  have h1 : ∑ v, endLayer m i₀ v
      = ((univ.filter fun x : ∀ i, Fin (m i) => (x i₀).val = 0).card : ℤ) := by
    simp [endLayer, Finset.sum_boole]
  have h2 : (univ.filter fun x : ∀ i, Fin (m i) => (x i₀).val = 0)
      = Fintype.piFinset fun i => univ.filter fun a : Fin (m i) => i = i₀ → a.val = 0 := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i hi => by subst hi; exact h, fun h => h i₀ rfl⟩
  rw [h1, h2, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (mem_univ i₀),
    ← Finset.mul_prod_erase _ m (mem_univ i₀), Nat.mul_div_cancel_left _ (h0 i₀)]
  have h3 : (univ.filter fun a : Fin (m i₀) => i₀ = i₀ → a.val = 0).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨⟨0, h0 i₀⟩, by ext a; simp [Fin.ext_iff]⟩
  rw [h3, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have : j ≠ i₀ := Finset.ne_of_mem_erase hj
  simp [this]

/-- **Theorem.** Every grid with side lengths `m₁, …, m_d ≥ 1` (`d ≥ 1`) has divisorial gonality
`(m₁ ⋯ m_d) / max mᵢ`. -/
theorem grid_gonality {d : ℕ} (hd : 0 < d) (m : Fin d → ℕ) (h0 : ∀ i, 0 < m i) :
    gonality (grid m) = (∏ i, m i) / Finset.univ.sup m := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin d)) univ_nonempty m
  have hmem : (∏ i, m i) / univ.sup m ∈
      {k : ℕ | ∃ D : (∀ i, Fin (m i)) → ℤ, PosRank (grid m) D ∧ ∑ v, D v = k} :=
    ⟨endLayer m i₀, endLayer_posRank m i₀, by rw [hi₀]; exact endLayer_deg m h0 i₀⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro k ⟨D, hD, hk⟩
  have := grid_lower m h0 (fun i => Finset.le_sup (mem_univ i)) i₀ hi₀.symm D hD
  rw [hk] at this
  exact_mod_cast this

end GridGonality
