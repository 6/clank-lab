import Hurwitz.Prim

/-! Removing the constants: a holomorphic function on the plane whose values on the two sides of
the `l`th interval differ by `G l`. -/

open MeasureTheory Metric Set Filter Complex Topology
open scoped ContDiff ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The linear algebra behind the removal of the constants. -/
lemma elim_const {n : ℕ} (hn : Module.finrank ℂ V = n) (G : ℕ → V →ₗ[ℂ] V)
    (hrk : ∀ l < n, ∃ e : V, LinearMap.range (G (l + 1) - G l) ≤ Submodule.span ℂ {e})
    (hsurj : Function.Surjective (G n - G 0)) (k : ℕ → V) (h0 : k 0 = 0) (hkn : k n = 0)
    (hk : ∀ l < n, k (l + 1) - k l ∈ LinearMap.range (G (l + 1) - G l)) : ∀ l ≤ n, k l = 0 := by
  choose! e he using hrk
  have hli : LinearIndependent ℂ (fun i : Fin n => e i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) (by simp [hn])
    obtain ⟨u, rfl⟩ := hsurj x
    rw [← Finset.sum_range_sub G n, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    refine Submodule.span_mono ?_ (he l hl' ⟨u, rfl⟩)
    rintro _ rfl; exact ⟨⟨l, hl'⟩, rfl⟩
  have h1 : ∀ l : Fin n, ∃ a : ℂ, a • e l = k (l + 1) - k l := fun l =>
    Submodule.mem_span_singleton.1 (he l l.2 (hk l l.2))
  choose a ha using h1
  have h2 : ∑ l : Fin n, a l • e l = 0 := by
    simp_rw [ha]
    rw [Fin.sum_univ_eq_sum_range (fun l => k (l + 1) - k l) n, Finset.sum_range_sub, h0, hkn,
      sub_zero]
  have h3 := Fintype.linearIndependent_iff.1 hli a h2
  intro l
  induction l with
  | zero => intro _; exact h0
  | succ l ih =>
    intro hl
    have := ha ⟨l, hl⟩
    rw [h3, zero_smul] at this
    simpa [ih (by omega)] using this.symm

/-- The data of a factorization: partial products `G 0 = 1, …, G n = c`, points `0, …, n - 1`. -/
structure Partial (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  n : ℕ
  G : ℕ → V ≃ₗᵢ[ℂ] V
  zero : G 0 = 1
  const : ∀ l, n ≤ l → G l = G n
  K : ℝ
  hK : 0 ≤ K
  gap : ∀ x, ‖x‖ ≤ K * ‖G n x - x‖

lemma ceil_loc {x : ℝ} (hx : ∀ k : ℕ, x ≠ k) : ∀ᶠ y in 𝓝 x, ⌈y⌉₊ = ⌈x⌉₊ := by
  rcases lt_or_ge x 0 with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    rw [Nat.ceil_eq_zero.2 (le_of_lt hy), Nat.ceil_eq_zero.2 h.le]
  · have hpos : 0 < x := lt_of_le_of_ne h (by simpa using (hx 0).symm)
    have h1 : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hpos
    have h2 : x < ⌈x⌉₊ := lt_of_le_of_ne (Nat.le_ceil x) (hx _)
    have h3 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 (by omega)
    filter_upwards [Ioo_mem_nhds h3 h2] with y hy
    refine (Nat.ceil_eq_iff h1.ne').2 ⟨hy.1, le_of_lt hy.2⟩

/-- The jump data of a sequence of partial products. -/
noncomputable def Partial.jd (Q : Partial V) : JumpData V where
  P := (Finset.range Q.n).image fun k : ℕ => (k : ℝ)
  J := fun x => Q.G ⌈x⌉₊
  c := Q.G Q.n
  M := Q.n + 1
  hM := by positivity
  hP := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    have : (k : ℝ) < Q.n := by exact_mod_cast Finset.mem_range.1 hk
    rw [abs_of_nonneg (by positivity)]; linarith
  loc := by
    intro x hx
    by_cases h : ∃ k : ℕ, x = k
    · obtain ⟨k, rfl⟩ := h
      have hk : Q.n ≤ k := by
        by_contra hcon
        exact hx (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (not_le.1 hcon), rfl⟩)
      by_cases h0 : k = 0
      · refine Eventually.of_forall fun y => ?_
        rw [Q.const _ (by omega), Q.const ⌈((k : ℕ) : ℝ)⌉₊ (by omega)]
      · have h1 : ((k : ℝ) - 1) < k := by linarith
        filter_upwards [Ioi_mem_nhds h1] with y hy
        have h2 : k ≤ ⌈y⌉₊ := by
          have : k - 1 < ⌈y⌉₊ := Nat.lt_ceil.2 (by
            rw [Nat.cast_sub (by omega)]; simpa using hy)
          omega
        rw [Q.const _ (hk.trans h2), Nat.ceil_natCast, Q.const _ hk]
    · push Not at h
      filter_upwards [ceil_loc h] with y hy; rw [hy]
  left := by
    intro x hx
    have : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.2 (by have : (0:ℝ) ≤ Q.n := by positivity
                                              linarith)
    rw [this, Q.zero]
  right := by
    intro x hx
    refine Q.const _ ?_
    have : (Q.n : ℝ) ≤ ⌈x⌉₊ := by linarith [Nat.le_ceil x]
    exact_mod_cast this
  K := Q.K
  hK := Q.hK
  gap := Q.gap

lemma Partial.mem_P {Q : Partial V} {x : ℝ} : x ∈ Q.jd.P ↔ ∃ k : ℕ, k < Q.n ∧ (k : ℝ) = x := by
  simp [Partial.jd]

lemma Partial.J_eq {Q : Partial V} (x : ℝ) : Q.jd.J x = Q.G ⌈x⌉₊ := rfl

lemma Cross.shift {D : JumpData V} {y Fp Fm : ℂ → V} {κ : V} {x : ℝ} (h : Cross D y Fp Fm κ x)
    (u w : V) : Cross D y (fun z => Fp z + u) (fun z => Fm z + w) (κ + w - D.J x u) x := by
  obtain ⟨r, hr, hg, Φ, hΦ, hu, hl⟩ := h
  refine ⟨r, hr, hg, fun z => Φ z + u, fun z hz => (hΦ z hz).add_const u, fun z hz hi => ?_,
    fun z hz hi => ?_⟩
  · simp only [hu z hz hi]
  · simp only [hl z hz hi, map_add]; abel

lemma cross_const {D : JumpData V} {y Fp Fm : ℂ → V} {κ : ℝ → V}
    (h : ∀ x, x ∉ D.P → Cross D y Fp Fm (κ x) x) {x x₀ : ℝ} (hx : ∀ t ∈ uIcc x x₀, t ∉ D.P) :
    κ x = κ x₀ := by
  refine isPreconnected_uIcc.induction₂' (fun a b => κ a = κ b) (fun t ht => ?_)
    (fun a b c _ _ _ h1 h2 => h1.trans h2) left_mem_uIcc right_mem_uIcc
  have h1 := ((h t (hx t ht)).eq).filter_mono (nhdsWithin_le_nhds (s := uIcc x x₀))
  filter_upwards [h1, self_mem_nhdsWithin] with t' ht' hm
  have := ht' _ (h t' (hx t' hm))
  exact ⟨this.symm, this⟩

/-- **The multivalued function.** `F` is holomorphic off the points `0, …, n - 1`; its derivative
`y` has the size of `s z^(s-1) v` at infinity and `o(1/|z - p|)` near each point. -/
theorem exists_section (Q : Partial V) (hn : Module.finrank ℂ V = Q.n)
    (hrk : ∀ l < Q.n, ∃ e : V, ∀ x, Q.G (l + 1) x - Q.G l x ∈ Submodule.span ℂ {e})
    {s : ℝ} {v : V} (hv : Q.G Q.n v = exp (2 * Real.pi * I * s) • v) :
    ∃ F y : ℂ → V,
      (∀ q : ℂ, (∀ p ∈ Q.jd.P, q ≠ (p : ℂ)) → ∃ r, 0 < r ∧ Good Q.jd q r ∧
        ∀ z ∈ ball q r, HasDerivAt (tw Q.jd q F) (tw Q.jd q y z) z) ∧
      (∀ p ∈ Q.jd.P, ∀ ε, 0 < ε → ∃ ρ, 0 < ρ ∧
        ∀ z : ℂ, z ≠ p → ‖z - p‖ < ρ → ‖y z‖ * ‖z - p‖ ≤ ε) ∧
      ∃ C R, 0 ≤ C ∧ Q.jd.M < R ∧ ∀ z : ℂ, R < ‖z‖ → ‖y z - powb s z • v‖ * ‖z‖ ≤ C := by
  obtain ⟨y, hy, hsmall, hbig⟩ := exists_good_section (D := Q.jd) (s := s) (v := v) hv
  have hoff : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ y z := by
    intro z hz
    obtain ⟨r, hr, -, hd⟩ := hy z fun p _ h0 => hz (by rw [h0]; simp)
    have := hd.differentiableAt (ball_mem_nhds z hr)
    rwa [tw_nonreal _ hz] at this
  obtain ⟨Fp₀, hp₀⟩ := upper_primitive fun z hz => hoff z (ne_of_gt hz)
  obtain ⟨Fm₀, hm₀⟩ := lower_primitive fun z hz => hoff z (ne_of_lt hz)
  have hex : ∀ x : ℝ, ∃ κ, x ∉ Q.jd.P → Cross Q.jd y Fp₀ Fm₀ κ x := by
    intro x
    by_cases hx : x ∈ Q.jd.P
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨κ, h⟩ := exists_cross (hy x fun p hp h0 => hx (by rw [ofReal_inj.1 h0]; exact hp))
        hp₀ hm₀
      exact ⟨κ, fun _ => h⟩
  choose κ₀ hκ₀ using hex
  -- normalize the constants on the two unbounded intervals
  have hsurj : Function.Surjective ((Q.G Q.n).toLinearEquiv.toLinearMap - (LinearMap.id : V →ₗ[ℂ] V)) := by
    refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    have h1 : Q.G Q.n x - x = 0 := hx
    have h2 := Q.gap x
    rw [h1, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  obtain ⟨u, hu⟩ := hsurj (κ₀ ((Q.n : ℝ) - 1 / 2) - κ₀ (((0 : ℕ) : ℝ) - 1 / 2))
  have hu' : Q.G Q.n u - u = κ₀ ((Q.n : ℝ) - 1 / 2) - κ₀ (((0 : ℕ) : ℝ) - 1 / 2) := hu
  set w := u - κ₀ (((0 : ℕ) : ℝ) - 1 / 2) with hw
  let Fp : ℂ → V := fun z => Fp₀ z + u
  let Fm : ℂ → V := fun z => Fm₀ z + w
  let κ : ℝ → V := fun x => κ₀ x + w - Q.jd.J x u
  have hp : ∀ z : ℂ, 0 < z.im → HasDerivAt Fp (y z) z := fun z hz => (hp₀ z hz).add_const u
  have hm : ∀ z : ℂ, z.im < 0 → HasDerivAt Fm (y z) z := fun z hz => (hm₀ z hz).add_const w
  have hκ : ∀ x, x ∉ Q.jd.P → Cross Q.jd y Fp Fm (κ x) x := fun x hx => (hκ₀ x hx).shift u w
  have hceil : ∀ l : ℕ, ⌈(l : ℝ) - 1 / 2⌉₊ = l := by
    intro l
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; exact Nat.ceil_eq_zero.2 (by norm_num)
    · refine (Nat.ceil_eq_iff h.ne').2 ⟨?_, by linarith⟩
      rw [Nat.cast_sub h]; push_cast; linarith
  have hhalf : ∀ l : ℕ, (l : ℝ) - 1 / 2 ∉ Q.jd.P := by
    intro l h
    obtain ⟨k, -, hk⟩ := Partial.mem_P.1 h
    have h1 := hceil l
    rw [← hk, Nat.ceil_natCast] at h1
    subst h1; linarith
  have hzero : ∀ l ≤ Q.n, κ ((l : ℝ) - 1 / 2) = 0 := by
    refine elim_const hn (fun l => (Q.G l).toLinearEquiv.toLinearMap) ?_ ?_
      (fun l => κ ((l : ℝ) - 1 / 2)) ?_ ?_ ?_
    · intro l hl
      obtain ⟨e, he⟩ := hrk l hl
      refine ⟨e, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact he x
    · have : ((Q.G Q.n).toLinearEquiv.toLinearMap - (Q.G 0).toLinearEquiv.toLinearMap) =
          (Q.G Q.n).toLinearEquiv.toLinearMap - LinearMap.id := by rw [Q.zero]; rfl
      rw [this]; exact hsurj
    · simp only [κ, Partial.J_eq, hceil, Q.zero, hw]
      change _ - u = 0
      abel
    · simp only [κ, Partial.J_eq, hceil, hw]
      have : Q.G Q.n u = u + (κ₀ ((Q.n : ℝ) - 1 / 2) - κ₀ (((0 : ℕ) : ℝ) - 1 / 2)) := by
        rw [← hu']; abel
      rw [this]; abel
    · intro l hl
      by_contra hcon
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hcon
      let β : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap f
      have hβ : ∀ x, β (Q.G (l + 1) x) = β (Q.G l x) := by
        intro x
        have : f (Q.G (l + 1) x - Q.G l x) = 0 := hle ⟨x, rfl⟩
        rw [map_sub, sub_eq_zero] at this; exact this
      have hlP : (l : ℝ) ∈ Q.jd.P := Partial.mem_P.2 ⟨l, hl, rfl⟩
      have hdist : ∀ x : ℝ, (x : ℂ) ∈ ball ((l : ℝ) : ℂ) (3 / 4) ↔ |x - l| < 3 / 4 := by
        intro x
        rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : β (κ ((l : ℝ) - 1 / 2)) = β (κ (((l + 1 : ℕ) : ℝ) - 1 / 2)) := by
        refine jump_const (D := Q.jd) (A := Q.G l) (p := (l : ℝ)) (δ := 3 / 4) hy hp hm
          (hsmall _ hlP) (by norm_num) ?_ ((hdist _).2 ?_) (by linarith [show (0:ℝ) < 1 / 2 by norm_num])
          ((hdist _).2 ?_) ?_ (hκ _ (hhalf l)) (hκ _ (hhalf (l + 1)))
        · intro x hx hxl
          have hx' := abs_lt.1 ((hdist x).1 hx)
          have hc : ⌈x⌉₊ = l ∨ ⌈x⌉₊ = l + 1 := by
            rcases lt_or_gt_of_ne hxl with h | h
            · left
              rcases Nat.eq_zero_or_pos l with h0 | h0
              · subst h0; exact Nat.ceil_eq_zero.2 (by simpa using h.le)
              · refine (Nat.ceil_eq_iff h0.ne').2 ⟨?_, h.le⟩
                rw [Nat.cast_sub h0]; push_cast; linarith
            · right
              refine (Nat.ceil_eq_iff (by omega)).2 ⟨by simpa using h, by push_cast; linarith⟩
          constructor
          · intro hxP
            obtain ⟨k, -, rfl⟩ := Partial.mem_P.1 hxP
            have h2 : (k : ℝ) < l + 1 := by linarith
            have h3 : (l : ℝ) < k + 1 := by linarith
            have h4 : k < l + 1 := by exact_mod_cast h2
            have h5 : l < k + 1 := by exact_mod_cast h3
            exact hxl (by rw [show k = l by omega])
          · intro x'
            rw [Partial.J_eq]
            rcases hc with h | h
            · rw [h]
            · rw [h, hβ]
        · rw [abs_lt]; constructor <;> linarith
        · push_cast; rw [abs_lt]; constructor <;> linarith
        · push_cast; intro h; linarith
      refine hf ?_
      have h2 : β (κ (((l + 1 : ℕ) : ℝ) - 1 / 2) - κ ((l : ℝ) - 1 / 2)) = 0 := by
        rw [map_sub, h1, sub_self]
      exact h2
  have hall : ∀ x, x ∉ Q.jd.P → κ x = 0 := by
    intro x hx
    rw [← hzero (min ⌈x⌉₊ Q.n) (min_le_right _ _)]
    refine cross_const hκ fun t ht htP => ?_
    obtain ⟨k, hk, rfl⟩ := Partial.mem_P.1 htP
    rw [mem_uIcc] at ht
    have hkn : (k : ℝ) + 1 ≤ Q.n := by exact_mod_cast hk
    have hxk : x ≠ k := fun h => hx (h ▸ htP)
    have h1 := Nat.le_ceil x
    rcases le_total ⌈x⌉₊ Q.n with h | h
    · rw [min_eq_left h] at ht
      have h4 : (⌈x⌉₊ : ℝ) - 1 < x ∨ ⌈x⌉₊ = 0 := by
        rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | h0
        · exact Or.inr h0
        · left
          have := Nat.lt_ceil.1 (show ⌈x⌉₊ - 1 < ⌈x⌉₊ by omega)
          rwa [Nat.cast_sub h0, Nat.cast_one] at this
      have h5 : k < ⌈x⌉₊ ∨ ⌈x⌉₊ ≤ k := lt_or_ge _ _
      rcases h5 with h5 | h5
      · have h6 : (k : ℝ) + 1 ≤ ⌈x⌉₊ := by exact_mod_cast h5
        rcases h4 with h4 | h4
        · rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
        · omega
      · have h6 : (⌈x⌉₊ : ℝ) ≤ k := by exact_mod_cast h5
        rcases ht with ⟨a, b⟩ | ⟨a, b⟩
        · linarith
        · exact hxk (le_antisymm (by linarith) b)
    · rw [min_eq_right h] at ht
      have h6 : (Q.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast h
      have h7 : (Q.n : ℝ) - 1 < x := by
        by_contra hcon
        have : x ≤ ((Q.n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
        have := Nat.ceil_le.2 this
        omega
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  -- glue
  have hlim : ∀ x : ℝ, ∃ a : V, x ∉ Q.jd.P → ∃ r, 0 < r ∧ Good Q.jd x r ∧ ∃ Φ : ℂ → V, Φ x = a ∧
      (∀ z ∈ ball (x : ℂ) r, HasDerivAt Φ (tw Q.jd x y z) z) ∧
      (∀ z ∈ ball (x : ℂ) r, 0 < z.im → Fp z = Φ z) ∧
      ∀ z ∈ ball (x : ℂ) r, z.im < 0 → Fm z = Q.jd.J x (Φ z) := by
    intro x
    by_cases hx : x ∈ Q.jd.P
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨r, hr, hg, Φ, h1, h2, h3⟩ := hκ x hx
      rw [hall x hx] at h3
      exact ⟨Φ x, fun _ => ⟨r, hr, hg, Φ, rfl, h1, h2, fun z hz hi => by rw [h3 z hz hi, add_zero]⟩⟩
  choose A hA using hlim
  let F : ℂ → V := fun z => if 0 < z.im then Fp z else if z.im < 0 then Fm z else A z.re
  refine ⟨F, y, fun q hq => ?_, hsmall, hbig⟩
  by_cases hi : q.im = 0
  · have hq' : q = (q.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hqP : q.re ∉ Q.jd.P := fun h => hq _ h hq'
    obtain ⟨r, hr, hg, Φ, -, h1, h2, h3⟩ := hA q.re hqP
    rw [← hq'] at hg h1 h2 h3
    have hFΦ : ∀ z ∈ ball q r, tw Q.jd q F z = Φ z := by
      intro z hz
      rcases lt_trichotomy z.im 0 with h | h | h
      · rw [tw_down _ hi h]
        simp only [F, not_lt.2 h.le, h, ite_true, ite_false]
        rw [h3 z hz h, LinearIsometryEquiv.symm_apply_apply]
      · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
        rw [tw_up _ h.ge]
        simp only [F, h, lt_irrefl, ite_false]
        obtain ⟨hzP, -, hJ⟩ := hg z.re (by rw [← hz']; exact hz)
        obtain ⟨r', hr', hg', Φ', hA', h1', h2', -⟩ := hA z.re hzP
        rw [← hA']
        rw [← hz'] at h1' h2' ⊢
        obtain ⟨s', hs', hsub⟩ := Metric.mem_nhds_iff.1
          (Filter.inter_mem (isOpen_ball.mem_nhds hz) (ball_mem_nhds z hr'))
        have htw : tw Q.jd z y = tw Q.jd q y := by funext w; simp [tw, hi, h, hJ]
        have m1 := up_mem z.re hs'
        rw [← hz'] at m1
        have h4 := prim_eq isOpen_ball (convex_ball _ _).isPreconnected (S := ball z s')
          (fun w hw => h1' w (hsub hw).2) (fun w hw => by rw [htw]; exact h1 w (hsub hw).1)
          m1.1 z (mem_ball_self hs')
        rw [← h2 _ (hsub m1.1).1 m1.2, ← h2' _ (hsub m1.1).2 m1.2, sub_self, sub_eq_zero] at h4
        exact h4
      · rw [tw_up _ h.le]
        simp only [F, h, ite_true]
        exact h2 z hz h
    refine ⟨r, hr, hg, fun z hz => (h1 z hz).congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hFΦ w hw
  · obtain ⟨r, hr, hg⟩ := exists_good hq
    refine ⟨min r |q.im|, lt_min hr (abs_pos.2 hi), hg.mono (min_le_left _ _), fun z hz => ?_⟩
    rw [tw_nonreal _ hi, tw_nonreal _ hi]
    have hz1 : |z.im - q.im| < |q.im| := by
      rw [mem_ball, dist_eq_norm] at hz
      exact (abs_im_le_norm (z - q)).trans_lt (hz.trans_le (min_le_right _ _))
    rcases lt_or_gt_of_ne hi with h | h
    · have hzi : z.im < 0 := by rw [abs_of_neg h] at hz1; linarith [(abs_lt.1 hz1).2]
      refine (hm z hzi).congr_of_eventuallyEq ?_
      filter_upwards [im_neg_nhds hzi] with w hw
      simp only [F, not_lt.2 (le_of_lt hw), hw, ite_true, ite_false]
    · have hzi : 0 < z.im := by rw [abs_of_pos h] at hz1; linarith [(abs_lt.1 hz1).1]
      refine (hp z hzi).congr_of_eventuallyEq ?_
      filter_upwards [im_pos_nhds hzi] with w hw
      simp only [F, hw, ite_true]

end CaseFree
