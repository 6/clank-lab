import BoundedTreewidth.Small

/-!
# Bound (4): pieces with few terminals have subexponential weight
-/

namespace BTW

open scoped ENNReal
open Filter Topology

variable {𝒢 : GClass}

/-- The colour with one vertex. -/
def Col.single (h : 𝒢.mem (⊥ : SimpleGraph (Fin 1))) : Col 𝒢 :=
  Quotient.mk _ ⟨0, ⊥, ⟨fun a b => by rw [Subsingleton.elim (α := Fin 1) a b]⟩, h⟩

theorem Col.size_single (h : 𝒢.mem (⊥ : SimpleGraph (Fin 1))) : (Col.single h).size = 1 := rfl

/-- The weight of the colours with more than `L` vertices. -/
noncomputable def tail (𝒢 : GClass) (r : ℝ≥0∞) (L : ℕ) : ℝ≥0∞ :=
  ∑' c : Col 𝒢, if L < c.size then r ^ c.size else 0

theorem tail_tendsto {r : ℝ≥0∞} (hR : ∑' c : Col 𝒢, r ^ c.size ≠ ⊤) :
    Tendsto (tail 𝒢 r) atTop (𝓝 0) := by
  let a : ℕ → ℝ≥0∞ := fun n => ∑' c : {c : Col 𝒢 // c.size = n}, r ^ c.1.size
  have hsum : ∀ f : Col 𝒢 → ℝ≥0∞, ∑' c, f c = ∑' n, ∑' c : {c : Col 𝒢 // c.size = n}, f c.1 := by
    intro f
    rw [← ENNReal.tsum_sigma' (β := fun n => {c : Col 𝒢 // c.size = n}) (fun x => f x.2.1)]
    exact ((Equiv.sigmaFiberEquiv (Col.size (𝒢 := 𝒢))).tsum_eq f).symm
  have ha : ∑' n, a n ≠ ⊤ := by rw [← hsum (fun c => r ^ c.size)]; exact hR
  have h0 := ENNReal.tendsto_sum_nat_add a ha
  have h1 := h0.comp (tendsto_add_atTop_nat 1)
  refine h1.congr fun L => ?_
  change ∑' k, a (k + (L + 1)) = tail 𝒢 r L
  have hb : tail 𝒢 r L = ∑' n, if L < n then a n else 0 := by
    unfold tail
    rw [hsum]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · exact tsum_congr fun c => by rw [ite_eq_left (by rw [c.2]; exact hn)]
    · exact ENNReal.tsum_eq_zero.2 fun c => by rw [ite_eq_right (by rw [c.2]; exact hn)]
  rw [hb, ← Summable.sum_add_tsum_nat_add' (f := fun n => if L < n then a n else 0) (k := L + 1)
    ENNReal.summable]
  rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega)),
    zero_add]
  exact tsum_congr fun k => (ite_eq_left (by omega)).symm

theorem tsum_prod_pow {α : Type} (g : α → ℝ≥0∞) (N : ℕ) :
    ∑' f : Fin N → α, ∏ u, g (f u) = (∑' a, g a) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The factor contributed by one position: nothing changes, or a colour with more than `L`
vertices replaces a single vertex. -/
noncomputable def bigFactor (r : ℝ≥0∞) (L : ℕ) : Option (Col 𝒢) → ℝ≥0∞
  | none => 1
  | some c => if L < c.size then r⁻¹ * r ^ c.size else 0

theorem tsum_bigFactor (r : ℝ≥0∞) (L : ℕ) :
    ∑' o : Option (Col 𝒢), bigFactor r L o = 1 + r⁻¹ * tail 𝒢 r L := by
  rw [← (Equiv.optionEquivSumPUnit.{0} (Col 𝒢)).symm.tsum_eq,
    ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  congr 1
  · simp [bigFactor]
  · unfold tail
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    simp only [Equiv.optionEquivSumPUnit_symm_inl, bigFactor]
    split_ifs <;> simp

namespace Piece
variable {U τ : Type}

/-- Replace every colour with more than `L` vertices by a single vertex. -/
noncomputable def trunc (h : 𝒢.mem (⊥ : SimpleGraph (Fin 1))) (L : ℕ)
    (p : Piece (Col 𝒢) U τ) : Piece (Col 𝒢) U τ :=
  { p with col := fun u => if (p.col u).size ≤ L then p.col u else Col.single h }

/-- Replace colours at chosen positions. -/
def paste (p : Piece (Col 𝒢) U τ) (f : U → Option (Col 𝒢)) : Piece (Col 𝒢) U τ :=
  { p with col := fun u => (f u).getD (p.col u) }

end Piece

theorem real_weight (h1 : 𝒢.mem (⊥ : SimpleGraph (Fin 1))) {r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hr : r ≠ ⊤) (N q L : ℕ) (hL : 1 ≤ L) :
    ∑' c : {c : PCl 𝒢 N q // c.Real}, c.1.wt r
      ≤ (∑' c : {c : PCl 𝒢 N q // c.Small L}, c.1.wt r) * (1 + r⁻¹ * tail 𝒢 r L) ^ N := by
  classical
  choose p hp hreal using fun c : {c : PCl 𝒢 N q // c.Real} => c.2
  let c0 : {c : PCl 𝒢 N q // c.Real} → {c : PCl 𝒢 N q // c.Small L} := fun c =>
    ⟨Quotient.mk _ ((p c).trunc h1 L), (p c).trunc h1 L, rfl, hreal c, fun u => by
      change (if _ then _ else _ : Col 𝒢).size ≤ L
      split_ifs with h
      · exact h
      · exact hL⟩
  have hi : ∀ c, Nonempty (Piece.Iso ((p c).trunc h1 L) (Quotient.out (c0 c).1)) := fun c =>
    ⟨(Quotient.exact (Quotient.out_eq (c0 c).1)).some.symm⟩
  let i := fun c => (hi c).some
  let f : {c : PCl 𝒢 N q // c.Real} → Fin N → Option (Col 𝒢) := fun c v =>
    if ((p c).col ((i c).e.symm v)).size ≤ L then none else some ((p c).col ((i c).e.symm v))
  have hback : ∀ c, c.1 = Quotient.mk _ ((Quotient.out (c0 c).1).paste (f c)) := by
    intro c
    conv_lhs => rw [← hp c]
    refine Quotient.sound ⟨⟨(i c).e, (i c).adj, (i c).att, fun u => ?_⟩⟩
    have hcol : (if ((p c).col u).size ≤ L then (p c).col u else Col.single h1)
      = (Quotient.out (c0 c).1).col ((i c).e u) := (i c).col u
    change (p c).col u = (f c ((i c).e u)).getD ((Quotient.out (c0 c).1).col ((i c).e u))
    rw [← hcol]
    simp only [f, Equiv.symm_apply_apply]
    split_ifs <;> rfl
  have hinj : Function.Injective fun c => (c0 c, f c) := by
    intro c c' h
    have h2 : c0 c = c0 c' := congrArg Prod.fst h
    have h3 : f c = f c' := congrArg Prod.snd h
    exact Subtype.ext (by rw [hback c, hback c', h2, h3])
  have hwt : ∀ c, c.1.wt r = (c0 c).1.wt r * ∏ v, bigFactor r L (f c v) := by
    intro c
    rw [← hp c]
    change ∏ u, r ^ ((p c).col u).size
      = (∏ u, r ^ (if ((p c).col u).size ≤ L then (p c).col u else Col.single h1).size) * _
    rw [← Equiv.prod_comp (i c).e (fun v => bigFactor r L (f c v)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [f, Equiv.symm_apply_apply]
    split_ifs with h
    · simp [bigFactor]
    · simp only [bigFactor, ite_eq_left (not_le.1 h), Col.size_single, pow_one]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hr, one_mul]
  let g : {c : PCl 𝒢 N q // c.Small L} × (Fin N → Option (Col 𝒢)) → ℝ≥0∞ :=
    fun x => x.1.1.wt r * ∏ v, bigFactor r L (x.2 v)
  calc ∑' c : {c : PCl 𝒢 N q // c.Real}, c.1.wt r
      = ∑' c, g (c0 c, f c) := tsum_congr hwt
    _ ≤ ∑' x, g x := ENNReal.tsum_comp_le_tsum_of_injective hinj g
    _ = _ := by
        rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
        refine tsum_congr fun c => ?_
        change ∑' b : Fin N → Option (Col 𝒢), c.1.wt r * ∏ v, bigFactor r L (b v) = _
        rw [ENNReal.tsum_mul_left, tsum_prod_pow, tsum_bigFactor]

theorem subexp (K : ℝ≥0∞) (hK : K ≠ ⊤) (b d : ℕ) (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hδt : ∀ N, δ N ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ, 1 ≤ N →
      K * ((b + N * N : ℕ) : ℝ≥0∞) ^ d * (1 + δ N) ^ N
        ≤ C * ENNReal.ofReal (Real.exp (ε * N)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hδ.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε))))
  let M : ℝ := (b + 1) ^ d * ((2 * d).factorial * (2 / ε) ^ (2 * d))
  let a : ℕ → ℝ≥0∞ := fun N => K * ((b + N * N : ℕ) : ℝ≥0∞) ^ d * (1 + δ N) ^ N
  have ha : ∀ N, a N ≠ ⊤ := fun N =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hδt N⟩))
  refine ⟨K * ENNReal.ofReal M + ∑ N ∈ Finset.range N₀, a N, ?_, fun N hN => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top,
      (ENNReal.sum_lt_top.2 fun N _ => (ha N).lt_top).ne⟩
  · have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (ε * N)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    rcases lt_or_ge N N₀ with h | h
    · calc a N ≤ ∑ N ∈ Finset.range N₀, a N :=
            Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 h)
        _ ≤ K * ENNReal.ofReal M + ∑ N ∈ Finset.range N₀, a N := le_add_self
        _ ≤ _ := le_mul_of_one_le_right zero_le hexp
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hpoly : (((b + N * N : ℕ) : ℝ)) ^ d ≤ M * Real.exp (ε / 2 * N) := by
        have h1 : ((b + N * N : ℕ) : ℝ) ≤ (b + 1) * (N : ℝ) ^ 2 := by
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (by nlinarith : (0:ℝ) ≤ (N:ℝ)^2 - 1)]
        have h2 := Real.pow_div_factorial_le_exp (ε / 2 * N) (by positivity) (2 * d)
        rw [div_le_iff₀ (by positivity), mul_pow] at h2
        have h3 : (N : ℝ) ^ (2 * d) ≤
            ((2 * d).factorial * (2 / ε) ^ (2 * d)) * Real.exp (ε / 2 * N) := by
          have h4 : (2 / ε) ^ (2 * d) * (ε / 2) ^ (2 * d) = 1 := by
            rw [← mul_pow]
            have : 2 / ε * (ε / 2) = 1 := by field_simp
            rw [this, one_pow]
          calc (N : ℝ) ^ (2 * d) = (2 / ε) ^ (2 * d) * ((ε / 2) ^ (2 * d) * (N : ℝ) ^ (2 * d)) := by
                rw [← mul_assoc, h4, one_mul]
            _ ≤ (2 / ε) ^ (2 * d) * (Real.exp (ε / 2 * N) * (2 * d).factorial) := by gcongr
            _ = _ := by ring
        calc (((b + N * N : ℕ) : ℝ)) ^ d ≤ ((b + 1) * (N : ℝ) ^ 2) ^ d := by gcongr
          _ = (b + 1) ^ d * (N : ℝ) ^ (2 * d) := by rw [mul_pow, ← pow_mul]
          _ ≤ (b + 1) ^ d * (((2 * d).factorial * (2 / ε) ^ (2 * d)) * Real.exp (ε / 2 * N)) := by
              gcongr
          _ = _ := by simp only [M]; ring
      have hM : 0 ≤ M := by positivity
      have hpoly' : ((b + N * N : ℕ) : ℝ≥0∞) ^ d
          ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.exp (ε / 2 * N)) := by
        rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
        exact ENNReal.ofReal_le_ofReal hpoly
      have hdel : (1 + δ N) ^ N ≤ ENNReal.ofReal (Real.exp (ε / 2 * N)) := by
        calc (1 + δ N) ^ N ≤ (1 + ENNReal.ofReal (ε / 2)) ^ N := by gcongr; exact hN₀ N h
          _ = ENNReal.ofReal ((1 + ε / 2) ^ N) := by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
                ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (Real.exp (ε / 2) ^ N) := by
              apply ENNReal.ofReal_le_ofReal
              gcongr
              rw [add_comm]
              exact Real.add_one_le_exp _
          _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring
      calc a N ≤ K * (ENNReal.ofReal M * ENNReal.ofReal (Real.exp (ε / 2 * N)))
              * ENNReal.ofReal (Real.exp (ε / 2 * N)) := by
            simp only [a]; gcongr
        _ = K * ENNReal.ofReal M * ENNReal.ofReal (Real.exp (ε * N)) := by
            have : Real.exp (ε * N) = Real.exp (ε / 2 * N) * Real.exp (ε / 2 * N) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this, ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
        _ ≤ _ := by gcongr; exact le_self_add

/-- **Bound (4).** Let `0 < r ≤ 1` be such that the rooted connected graphs of the class and all
graphs of the class, each up to isomorphism, have finite total weight at `r`. For every number `b`
of terminals and every `ε > 0` there is a constant `C` such that, for all `N ≥ 1` and `q ≤ b`, the
isomorphism classes of pieces of blocks with `N` interior vertices and `q` terminals have total
weight at most `C e^{ε N}`. -/
theorem pieces_weight (𝒢 : GClass) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr1 : r ≤ 1)
    (hR : ∑' c : Col 𝒢, r ^ c.size ≠ ⊤) (hG : 𝒢.total r ≠ ⊤) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N q : ℕ, 1 ≤ N → q ≤ b →
      ∑' c : {c : PCl 𝒢 N q // c.Real}, c.1.wt r ≤ C * ENNReal.ofReal (Real.exp (ε * N)) := by
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hri : r⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hr0
  have htail : ∀ L, tail 𝒢 r L ≠ ⊤ := fun L => ne_top_of_le_ne_top hR
    (ENNReal.tsum_le_tsum fun c => by split_ifs <;> simp)
  have hδ : Tendsto (fun N => r⁻¹ * tail 𝒢 r N) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := r⁻¹) (tail_tendsto hR) (.inr hri)
    simpa using this
  obtain ⟨C, hC, hbd⟩ := subexp (r⁻¹ ^ b * 𝒢.total r)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hri) hG) b (b + 2) _ hδ
    (fun N => ENNReal.mul_ne_top hri (htail N)) ε hε
  refine ⟨C, hC, fun N q hN hq => ?_⟩
  have : NeZero N := ⟨by omega⟩
  by_cases h1 : 𝒢.mem (⊥ : SimpleGraph (Fin 1))
  · refine le_trans (real_weight h1 hr0 hr N q N hN) (le_trans ?_ (hbd N hN))
    gcongr
    have hs := small_weight (𝒢 := 𝒢) r N q N
    have hone : (1 : ℝ≥0∞) ≤ ((b + N * N : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by nlinarith : 1 ≤ b + N * N)
    calc ∑' c : {c : PCl 𝒢 N q // c.Small N}, c.1.wt r
        = r⁻¹ ^ q * (r ^ q * ∑' c : {c : PCl 𝒢 N q // c.Small N}, c.1.wt r) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hr0 hr, one_pow, one_mul]
      _ ≤ r⁻¹ ^ b * (((b + N * N : ℕ) : ℝ≥0∞) ^ (b + 2) * 𝒢.total r) := by
          refine mul_le_mul' (pow_le_pow_right₀ (ENNReal.one_le_inv.2 hr1) hq) (hs.trans ?_)
          gcongr
      _ = _ := by ring
  · have : IsEmpty {c : PCl 𝒢 N q // c.Real} := by
      refine ⟨fun ⟨c, p, _, hp⟩ => h1 (𝒢.of_embed ⟨fun _ => .inl ⟨0, hN⟩,
        fun a b _ => Subsingleton.elim a b⟩ (fun _ _ h => h.elim) hp.graph_mem)⟩
    simp

end BTW
