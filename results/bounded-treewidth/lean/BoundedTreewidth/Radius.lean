import BoundedTreewidth.Burnside
import BoundedTreewidth.Powers
import BoundedTreewidth.Beyond

/-!
# Conditions (i), (ii) and (iii) of Definition 10
-/

namespace BTW

open Published
open scoped ENNReal
open Filter Topology

variable {t : ℕ}

/-! ### The two forms of the generating function of rooted graphs -/

theorem f_eq (z : ℝ≥0∞) : f (widthG t) z = Rgf (widthClass t) z := by
  classical
  let Q := Σ n, Quotient (rootedSetoid (widthG t) n)
  have h1 : f (widthG t) z = ∑' x : Q, z ^ x.1 := by
    rw [ENNReal.tsum_sigma', f]
    refine tsum_congr fun n => ?_
    have : Fintype (Quotient (rootedSetoid (widthG t) n)) := Fintype.ofFinite _
    change _ = ∑' _x : Quotient (rootedSetoid (widthG t) n), z ^ n
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, unlRooted,
      Nat.card_eq_fintype_card]
  rw [h1]
  refine le_antisymm ?_ ?_
  · -- a rooted graph gives a colour
    have hy := fun x : Q => exists_mrg (𝒢 := widthClass t) x.2.out.2.1 x.2.out.2.2
      x.2.out.1.2 x.2.out.1.2
    choose y hyn Φ hΦ hΦ' using hy
    let H : Q → Col (widthClass t) := fun x => Quotient.mk _ (y x).toRG
    have hn : ∀ x, (H x).size = x.1 := fun x => (hyn x).trans (by simp)
    have hH : Function.Injective H := by
      intro x x' h
      have hnn : x.1 = x'.1 := by rw [← hn, ← hn, h]
      obtain ⟨ψ, hψ⟩ : (y x).toRG ≈ (y x').toRG := Quotient.exact h
      let Ψ : x.2.out.1.1 ≃g x'.2.out.1.1 := (Φ x).trans (ψ.trans (Φ x').symm)
      have hΨ : Ψ x.2.out.1.2 = x'.2.out.1.2 := by
        change (Φ x').symm (ψ (Φ x _)) = _
        rw [hΦ, hψ, ← hΦ x']; exact (Φ x').symm_apply_apply _
      clear_value Ψ
      clear hΦ hΦ' hψ ψ hn hyn Φ
      obtain ⟨n, x⟩ := x
      obtain ⟨n', x'⟩ := x'
      obtain rfl : n = n' := hnn
      congr 1
      exact Quotient.out_equiv_out.1 ⟨Ψ, hΨ⟩
    calc ∑' x : Q, z ^ x.1 = ∑' x : Q, (fun c : Col (widthClass t) => z ^ c.size) (H x) :=
          tsum_congr fun x => by rw [← hn x]
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hH fun c : Col (widthClass t) => z ^ c.size
  · let F : Col (widthClass t) → Q := fun c =>
      ⟨c.out.n + 1, Quotient.mk _ ⟨(c.out.G, 0), c.out.mem, c.out.conn⟩⟩
    have hF : Function.Injective F := by
      intro c c' h
      have key : ∀ (n : ℕ) (p : Rooted (widthG t) n), F c = ⟨n, Quotient.mk _ p⟩ →
          ∃ φ : c.out.G ≃g p.1.1, φ 0 = p.1.2 := by
        rintro n p h
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
        exact Quotient.exact (eq_of_heq h2)
      exact Quotient.out_equiv_out.1 (key _ ⟨(c'.out.G, 0), c'.out.mem, c'.out.conn⟩ h)
    calc Rgf (widthClass t) z = ∑' c, (fun x : Q => z ^ x.1) (F c) :=
          tsum_congr fun c => by rw [← Col.size_out]
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hF fun x : Q => z ^ x.1

theorem radius_f : radius (f (widthG t)) = crit (widthClass t) := by
  rw [radius, crit]
  simp only [f_eq]

/-! ### A point beyond the radius of convergence -/

theorem le_Rgf (ht : 1 ≤ t) (x : ℝ≥0∞) : x ≤ Rgf (widthClass t) x := by
  have := ENNReal.le_tsum (f := fun c : Col (widthClass t) => x ^ c.size)
    (Col.single (stars ht).single)
  simpa [Col.size_single, Rgf] using this

theorem Col.one_le (c : Col (widthClass t)) : 1 ≤ c.size := by
  rw [← Col.size_out]; omega

theorem exists_beyond (ht : 1 ≤ t) {r w : ℝ≥0∞} (h0 : r ≠ 0) (h1 : r < 1)
    (hR : Rgf (widthClass t) r ≠ ⊤) (hw : 1 < w) :
    ∃ z, r < z ∧ z < 1 ∧ z ^ 2 < r ∧
      ∀ j, 2 ≤ j → Rgf (widthClass t) (z ^ j) ≤ w ^ j * Rgf (widthClass t) (r ^ j) := by
  classical
  have hrt : r ≠ ⊤ := h1.ne_top
  have hne : (𝓝[>] r).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h1⟩
  -- the point `T`
  have ev : ∀ᶠ x in 𝓝[>] r, r < x ∧ x < 1 ∧ x ^ 2 < r := by
    refine (eventually_mem_nhdsWithin).and (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    refine (eventually_lt_nhds h1).and ?_
    refine ((ENNReal.continuous_pow 2).tendsto r).eventually_lt_const ?_
    rw [pow_two]
    calc r * r < 1 * r := (ENNReal.mul_lt_mul_iff_left h0 hrt).2 h1
      _ = r := one_mul r
  obtain ⟨T, hT, hT1, hT2⟩ := ev.exists
  -- the constants
  obtain ⟨w₁, hw1, hw2⟩ := exists_between hw
  have hw1t : w₁ ≠ ⊤ := hw2.ne_top
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ w₁ + δ ≤ w :=
    ⟨w - w₁, (tsub_pos_of_lt hw2).ne', (add_tsub_cancel_of_le hw2.le).le⟩
  -- the tail
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ ∑' c : Col (widthClass t),
      (if c.size ≤ N then 0 else (T ^ 2) ^ c.size) ≤ δ * r ^ 2 := by
    have hfin : ∑' c : Col (widthClass t), (T ^ 2) ^ c.size ≠ ⊤ :=
      ne_top_of_le_ne_top hR (Rgf_mono hT2.le)
    have h2 := ENNReal.tendsto_tsum_compl_atTop_zero hfin
    have hpos : 0 < δ * r ^ 2 := pos_iff_ne_zero.2 (mul_ne_zero hδ0 (pow_ne_zero _ h0))
    obtain ⟨F, hF⟩ := (h2.eventually_lt_const hpos).exists
    refine ⟨F.sup Col.size + 1, by omega, le_trans ?_ hF.le⟩
    rw [← tsum_subtype_eq_of_support_subset (s := {c | c ∉ F})]
    · refine ENNReal.tsum_le_tsum fun c => ?_
      split
      · exact zero_le
      · exact le_rfl
    · intro c hc hcF
      refine hc ?_
      have : c.size ≤ F.sup Col.size := Finset.le_sup (by simpa using hcF)
      simp only [ite_eq_left_iff]
      intro h; omega
  -- the point `z`
  have ev2 : ∀ᶠ x in 𝓝[>] r, x ^ N < w₁ * r ^ N := by
    refine Eventually.filter_mono nhdsWithin_le_nhds
      (((ENNReal.continuous_pow N).tendsto r).eventually_lt_const ?_)
    calc r ^ N = 1 * r ^ N := (one_mul _).symm
      _ < w₁ * r ^ N := (ENNReal.mul_lt_mul_iff_left (pow_ne_zero _ h0)
        (ENNReal.pow_ne_top hrt)).2 hw1
  have ev3 : ∀ᶠ x in 𝓝[>] r, x < T :=
    Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hT)
  obtain ⟨z, ⟨hz, hz1, hz2⟩, hzN, hzT⟩ := (ev.and (ev2.and ev3)).exists
  refine ⟨z, hz, hz1, hz2, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have hterm : ∀ c : Col (widthClass t), (z ^ (i + 2)) ^ c.size ≤
      w₁ ^ (i + 2) * (r ^ (i + 2)) ^ c.size +
        r ^ i * (if c.size ≤ N then 0 else (T ^ 2) ^ c.size) := by
    intro c
    split
    · rename_i hc
      refine le_add_right ?_
      have h3 : z ^ c.size ≤ w₁ * r ^ c.size := by
        have h4 : r ^ (N - c.size) ≠ 0 := pow_ne_zero _ h0
        have h5 : r ^ (N - c.size) ≠ ⊤ := ENNReal.pow_ne_top hrt
        refine (ENNReal.mul_le_mul_iff_left h4 h5).1 ?_
        calc z ^ c.size * r ^ (N - c.size) ≤ z ^ c.size * z ^ (N - c.size) :=
              mul_le_mul' le_rfl (pow_le_pow_left' hz.le _)
          _ = z ^ N := by rw [← pow_add]; congr 1; omega
          _ ≤ w₁ * r ^ N := hzN.le
          _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
      calc (z ^ (i + 2)) ^ c.size = (z ^ c.size) ^ (i + 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (w₁ * r ^ c.size) ^ (i + 2) := pow_le_pow_left' h3 _
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c.size]
    · rename_i hc
      refine le_add_left ?_
      have h3 : T ^ c.size ≤ r := (pow_le_pow_right_of_le_one' hT1.le (by omega)).trans hT2.le
      calc (z ^ (i + 2)) ^ c.size ≤ (T ^ (i + 2)) ^ c.size :=
            pow_le_pow_left' (pow_le_pow_left' hzT.le _) _
        _ = (T ^ c.size) ^ i * (T ^ 2) ^ c.size := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ _ := mul_le_mul' (pow_le_pow_left' h3 _) le_rfl
  calc Rgf (widthClass t) (z ^ (i + 2)) ≤ w₁ ^ (i + 2) * Rgf (widthClass t) (r ^ (i + 2)) +
        r ^ i * (δ * r ^ 2) := by
        refine (ENNReal.tsum_le_tsum hterm).trans ?_
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        exact add_le_add le_rfl (mul_le_mul' le_rfl hN)
    _ ≤ w₁ ^ (i + 2) * Rgf (widthClass t) (r ^ (i + 2)) +
        δ * Rgf (widthClass t) (r ^ (i + 2)) := by
        refine add_le_add le_rfl ?_
        calc r ^ i * (δ * r ^ 2) = δ * r ^ (i + 2) := by ring
          _ ≤ _ := mul_le_mul' le_rfl (le_Rgf ht _)
    _ = (w₁ ^ (i + 2) + δ) * Rgf (widthClass t) (r ^ (i + 2)) := (add_mul _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul' ?_ le_rfl
        calc w₁ ^ (i + 2) + δ ≤ w₁ ^ (i + 1) * w₁ + w₁ ^ (i + 1) * δ := by
              rw [← pow_succ]
              exact add_le_add le_rfl (le_mul_of_one_le_left zero_le (one_le_pow₀ hw1.le))
          _ = w₁ ^ (i + 1) * (w₁ + δ) := (mul_add _ _ _).symm
          _ ≤ w ^ (i + 1) * w := mul_le_mul' (pow_le_pow_left' hw2.le _) hδ
          _ = _ := (pow_succ _ _).symm

/-! ### The conditions -/

/-- The cycle index sum of the blocks at a point slightly beyond the critical one. -/
theorem blocks_finite {r z w : ℝ≥0∞} (hz : ∑' k, blkWeight (widthClass t) r k * z ^ k ≠ ⊤)
    (hwz : w < z) {s : ℕ → ℝ≥0∞} (hs : ∀ j, 1 ≤ j → s j ≤ w ^ j * Rgf (widthClass t) (r ^ j)) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ * ZBk t k s) ≠ ⊤ := by
  obtain ⟨D, hD, hDn⟩ := linear_pow hwz
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hz) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have f0 : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have ft : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ *
        (w ^ k * (k.factorial * blkWeight (widthClass t) r k))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl ((ZBk_mono w hs).trans
          (mul_le_mul' le_rfl (ZBk_le k r))))
    _ = ((k.factorial : ℝ≥0∞)⁻¹ * k.factorial) * (((k + 1 : ℕ) : ℝ≥0∞) * w ^ k) *
        blkWeight (widthClass t) r k := by ring
    _ ≤ 1 * (D * z ^ k) * blkWeight (widthClass t) r k := by
        rw [ENNReal.inv_mul_cancel f0 ft]
        exact mul_le_mul' (mul_le_mul' le_rfl (hDn k)) le_rfl
    _ = _ := by ring

theorem ZB'_finite {r z w : ℝ≥0∞} (hz : ∑' k, blkWeight (widthClass t) r k * z ^ k ≠ ⊤)
    (hwz : w < z) {s : ℕ → ℝ≥0∞} (hs : ∀ j, 1 ≤ j → s j ≤ w ^ j * Rgf (widthClass t) (r ^ j))
    (h1 : s 1 ≠ 0) : ZB' (widthG t) s ≠ ⊤ := by
  intro h
  have h2 := ZB'_le (t := t) s
  rw [h, ENNReal.mul_top h1, top_le_iff] at h2
  refine blocks_finite hz hwz hs (top_le_iff.1 (h2.symm.le.trans ?_))
  exact ENNReal.tsum_le_tsum fun k => mul_le_mul' (by exact_mod_cast k.le_succ) le_rfl

/-- Condition (iii). -/
theorem radius_A (ht : 1 ≤ t) {r T : ℝ≥0∞} (h0 : r ≠ 0) (hr : r ≠ ⊤) (hT0 : T ≠ 0) (hT1 : T < 1)
    (hT2 : T ^ 2 < r)
    (hM : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ *
      ZBk t k fun j => Rgf (widthClass t) (r ^ j)) ≠ ⊤) : A (widthG t) T ≠ ⊤ := by
  classical
  set M := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ *
      ZBk t k fun j => Rgf (widthClass t) (r ^ j)) with hMdef
  have small : ∀ k < 2, ∀ s, ZBk t k s = 0 := by
    intro k hk s
    have : IsEmpty (AB t k) := ⟨fun p => by
      obtain ⟨a, b, h⟩ := p.2.2.1.1
      exact h (Fin.ext (by omega))⟩
    rw [ZBk]; exact tsum_empty
  -- the linear bound
  have hP : ∀ v, v ≠ 0 → v ≤ r → ZB' (widthG t) (fun j => f (widthG t) (v ^ j)) ≤
      v * (M * (r ^ 2)⁻¹) := by
    intro v hv0 hv
    let s := v / r
    have hs1 : s ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
    have hsv : v = s * r := (ENNReal.div_mul_cancel h0 hr).symm
    have h3 := ZB'_le (t := t) fun j => f (widthG t) (v ^ j)
    have h4 : ∀ k, ZBk t k (fun j => f (widthG t) (v ^ j)) ≤
        s ^ k * ZBk t k fun j => Rgf (widthClass t) (r ^ j) := by
      intro k
      refine ZBk_mono s fun j _ => ?_
      rw [f_eq, Rgf, Rgf, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun c => ?_
      rw [hsv, mul_pow, mul_pow]
      refine mul_le_mul' ?_ le_rfl
      calc (s ^ j) ^ c.size ≤ (s ^ j) ^ 1 :=
            pow_le_pow_right_of_le_one' (pow_le_one₀ zero_le hs1) c.one_le
        _ = _ := pow_one _
    have h5 : v * ZB' (widthG t) (fun j => f (widthG t) (v ^ j)) ≤ s ^ 2 * M := by
      calc _ ≤ f (widthG t) (v ^ 1) * ZB' (widthG t) (fun j => f (widthG t) (v ^ j)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [f_eq, pow_one]; exact le_Rgf ht v
        _ ≤ _ := h3
        _ ≤ s ^ 2 * M := by
            rw [hMdef, ← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun k => ?_
            rcases lt_or_ge k 2 with hk | hk
            · rw [small k hk]; simp
            calc _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ * (s ^ 2 *
                  ZBk t k fun j => Rgf (widthClass t) (r ^ j))) := by
                  refine mul_le_mul' (by exact_mod_cast k.le_succ) (mul_le_mul' le_rfl
                    ((h4 k).trans (mul_le_mul' ?_ le_rfl)))
                  exact pow_le_pow_right_of_le_one' hs1 hk
              _ = _ := by ring
    have hvt : v ≠ ⊤ := ne_top_of_le_ne_top hr hv
    refine (ENNReal.mul_le_mul_iff_right hv0 hvt).1 (h5.trans (le_of_eq ?_))
    change (v / r) ^ 2 * M = _
    rw [ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]
    ring
  have hK : M * (r ^ 2)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hM (ENNReal.inv_ne_top.2 (pow_ne_zero _ h0))
  have hgeo : ∑' i : ℕ, T ^ i ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hT1).ne'
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hgeo hK) ?_
  rw [A, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun i => ?_
  split
  · rename_i hi
    have h6 := hP (T ^ i) (pow_ne_zero _ hT0) ((pow_le_pow_right_of_le_one' hT1.le hi).trans hT2.le)
    simp only [← pow_mul] at h6
    refine (mul_le_mul' ?_ h6).trans_eq (one_mul _)
    rw [ENNReal.inv_le_one]
    exact_mod_cast (by omega : 1 ≤ i)
  · exact zero_le

end BTW
