import Hurwitz.Poly

/-! Existence of the local configurations, and lines whose roots have different real parts. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

/-- Roots move continuously: a line near `a₀` has a root near each root of `a₀`. -/
lemma near_root {a₀ : Fin S.n → ℂ} {z₀ : ℂ} (hz : ¬ S.Reg (S.pt a₀ z₀)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 a₀, ∃ z, ¬ S.Reg (S.pt a z) ∧ ‖z - z₀‖ < δ := by
  set L := MvPolynomial.eval S.b S.Δ with hL
  have hL0 : L ≠ 0 := S.reg
  have hc : Continuous fun a => (S.pol a).eval z₀ := by
    simp_rw [eval_pol]
    exact (MvPolynomial.continuous_eval S.Δ).comp (by unfold pt; fun_prop)
  have h0 : (S.pol a₀).eval z₀ = 0 := by
    have := S.isRoot_pol.2 hz; exact this
  have h1 : ∀ᶠ a in 𝓝 a₀, ‖(S.pol a).eval z₀‖ < ‖L‖ * δ ^ S.n := by
    have := hc.norm.tendsto a₀
    simp only [h0, norm_zero] at this
    exact this.eventually (Iio_mem_nhds (by have := norm_pos_iff.2 hL0; positivity))
  filter_upwards [h1] with a ha
  by_contra hcon
  push Not at hcon
  have h2 : ∀ z ∈ (S.pol a).roots, δ ≤ ‖z₀ - z‖ := by
    intro z hz1
    rw [norm_sub_rev]
    exact hcon z (S.isRoot_pol.1 (Polynomial.isRoot_of_mem_roots hz1))
  have h3 := (IsAlgClosed.splits (S.pol a)).eval_eq_prod_roots z₀
  rw [h3, S.lead_pol, norm_mul] at ha
  have h4 : δ ^ S.n ≤ ‖((S.pol a).roots.map fun z => z₀ - z).prod‖ := by
    have h5 : Multiset.card (S.pol a).roots = S.n := by
      rw [← S.natDegree_pol a]
      exact (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _))
    have h6 : ∀ s : Multiset ℂ, (∀ z ∈ s, δ ≤ ‖z₀ - z‖) →
        δ ^ Multiset.card s ≤ ‖(s.map fun z => z₀ - z).prod‖ := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons z s ih =>
        intro h
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm]
        exact mul_le_mul (h z (Multiset.mem_cons_self z s))
          (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)) (by positivity) (norm_nonneg _)
    rw [← h5]; exact h6 _ h2
  exact absurd ha (not_lt.2 (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))

/-- The roots of a line in `U`, ordered by real part and then by imaginary part. -/
lemma exists_sorted {a : Fin S.n → ℂ} (ha : a ∈ S.U) : ∃ q : Fin S.n → ℂ,
    (∀ i j, i < j → (q i).re < (q j).re ∨ ((q i).re = (q j).re ∧ (q i).im < (q j).im)) ∧
      ∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ i, z = q i := by
  classical
  let e : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re, z.im)
  have he : Function.Injective e := by
    intro z w h
    have := toLex.injective h
    rw [Prod.mk.injEq] at this
    exact Complex.ext this.1 this.2
  let Z := (S.pol a).roots.toFinset.image e
  have hZ : Z.card = S.n := by rw [Finset.card_image_of_injective _ he, S.card_roots ha]
  let o := Z.orderEmbOfFin hZ
  let q : Fin S.n → ℂ := fun i => ⟨(ofLex (o i)).1, (ofLex (o i)).2⟩
  have hq : ∀ i, e (q i) = o i := fun i => rfl
  refine ⟨q, fun i j hij => ?_, fun z => ?_⟩
  · have h1 : o i < o j := o.strictMono hij
    rcases Prod.Lex.lt_iff.1 h1 with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
  · have h1 : ¬ S.Reg (S.pt a z) ↔ e z ∈ Z := by
      rw [← isRoot_pol]
      constructor
      · intro h
        exact Finset.mem_image_of_mem _ (by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (S.pol_ne_zero a)]; exact h)
      · intro h
        obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 h
        rw [← he hwz]
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (S.pol_ne_zero a)] at hw; exact hw
    rw [h1]
    have h2 : (Set.range o) = (Z : Set (ℝ ×ₗ ℝ)) := Finset.range_orderEmbOfFin Z hZ
    rw [← Finset.mem_coe, ← h2]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, he (by rw [hq, hi])⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (hq i).symm⟩

/-- Around every line with `n` simple roots there is a configuration. -/
theorem exists_cfg {a₀ : Fin S.n → ℂ} (ha : a₀ ∈ S.U) : ∃ K : Cfg S, K.a₀ = a₀ ∧ K.N ∈ 𝓝 a₀ := by
  obtain ⟨q, hq, hroot⟩ := S.exists_sorted ha
  -- the gap
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i < j → (q i).re + 8 * δ ≤ (q j).re ∨
      ((q i).re = (q j).re ∧ (q i).im + 8 * δ ≤ (q j).im) := by
    have h1 : ∀ i j : Fin S.n, ∀ᶠ δ : ℝ in 𝓝[>] 0, i < j → (q i).re + 8 * δ ≤ (q j).re ∨
        ((q i).re = (q j).re ∧ (q i).im + 8 * δ ≤ (q j).im) := by
      intro i j
      by_cases hij : i < j
      · have hlim : ∀ c : ℝ, Tendsto (fun δ : ℝ => c + 8 * δ) (𝓝[>] 0) (𝓝 c) := by
          intro c
          have : Continuous fun δ : ℝ => c + 8 * δ := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        rcases hq i j hij with h | ⟨h, h'⟩
        · filter_upwards [(hlim _).eventually (Iio_mem_nhds h)] with δ h1 _
          exact Or.inl (le_of_lt h1)
        · filter_upwards [(hlim _).eventually (Iio_mem_nhds h')] with δ h1 _
          exact Or.inr ⟨h, le_of_lt h1⟩
      · exact Eventually.of_forall fun δ h => absurd h hij
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i < j → (q i).re + 8 * δ ≤ (q j).re ∨
        ((q i).re = (q j).re ∧ (q i).im + 8 * δ ≤ (q j).im) :=
      eventually_all.2 fun i => eventually_all.2 fun j => h1 i j
    obtain ⟨δ, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨δ, h4, h3⟩
  have hev : ∀ᶠ a in 𝓝 a₀, ∀ i, ∃ z, ¬ S.Reg (S.pt a z) ∧ ‖z - q i‖ < δ :=
    eventually_all.2 fun i => S.near_root ((hroot _).2 ⟨i, rfl⟩) hδ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hch : ∀ a, ∃ r : Fin S.n → ℂ, a ∈ ball a₀ ε →
      ∀ i, ¬ S.Reg (S.pt a (r i)) ∧ ‖r i - q i‖ < δ := by
    intro a
    by_cases h : a ∈ ball a₀ ε
    · choose r hr using hball a h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using hch
  obtain ⟨R, hR0, hR⟩ := S.exists_radius (‖a₀‖ + ε)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i, |(q i).im| + 8 * δ ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun i => |(q i).im| + 8 * δ).bddAbove
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  refine ⟨{ a₀ := a₀, q := q, δ := δ, ρ := ‖a₀‖ + ε, R := R, Y := max M (R + 1), N := ball a₀ ε,
            r := r, hδ := hδ, valid := ⟨hR0, hR⟩, hY := ?_, convN := convex_ball _ _,
            mem := mem_ball_self hε, hN := ?_, bound := fun i => (hM i).trans (le_max_left _ _),
            sep := hsep, hr := fun a ha i => (hr a ha i).2, roots := ?_ }, rfl, ball_mem_nhds _ hε⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_right M (R + 1))
  · intro a ha
    rw [mem_ball, dist_eq_norm] at ha
    have := norm_sub_norm_le a a₀; linarith
  · intro a ha
    refine (S.mem_U_of_roots (q := r a) (fun i j hij => ?_) fun i => (hr a ha i).1).2
    by_contra hne
    have h1 := (hr a ha i).2
    have h2 := (hr a ha j).2
    rw [hij] at h1
    have h3 : ‖q i - q j‖ < 2 * δ := by
      calc ‖q i - q j‖ = ‖(r a j - q j) - (r a j - q i)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ < _ := by linarith
    have h4 := abs_lt.1 ((abs_re_le_norm _).trans_lt h3)
    have h5 := abs_lt.1 ((abs_im_le_norm _).trans_lt h3)
    simp only [sub_re, sub_im] at h4 h5
    rcases lt_or_gt_of_ne hne with h | h
    · rcases hsep i j h with h6 | ⟨-, h6⟩ <;> linarith [h4.1, h5.1]
    · rcases hsep j i h with h6 | ⟨-, h6⟩ <;> linarith [h4.2, h5.2]

/-- The rotated line. -/
noncomputable def rot (a : Fin S.n → ℂ) (θ : ℝ) : Fin S.n → ℂ := fun i => exp (θ * I) ^ S.d i * a i

lemma reg_rot (a : Fin S.n → ℂ) (θ : ℝ) (z : ℂ) :
    S.Reg (S.pt (S.rot a θ) (exp (θ * I) ^ S.h * z)) ↔ S.Reg (S.pt a z) := by
  have h : S.pt (S.rot a θ) (exp (θ * I) ^ S.h * z) = fun i => exp (θ * I) ^ S.d i * S.pt a z i := by
    funext i
    simp only [pt, rot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hd : S.d i = S.h
    · rw [hd]; ring
    · rw [S.b_zero (lt_of_le_of_ne (S.d_le i) hd)]; ring
  unfold Reg
  rw [h, S.wt, mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ (exp_ne_zero _))

/-- Near every line in `U` there is one whose roots have different real parts. -/
theorem exists_generic {a₀ : Fin S.n → ℂ} (ha : a₀ ∈ S.U) {O : Set (Fin S.n → ℂ)} (hO : O ∈ 𝓝 a₀) :
    ∃ a ∈ O, ∃ q : Fin S.n → ℂ, (∀ i j, i < j → (q i).re < (q j).re) ∧
      (∀ z, ¬ S.Reg (S.pt a z) ↔ ∃ i, z = q i) ∧ a ∈ S.U := by
  obtain ⟨q, hq, hroot⟩ := S.exists_sorted ha
  have hqi : Function.Injective q := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rcases hq i j h with h1 | ⟨-, h1⟩ <;> rw [hij] at h1 <;> exact lt_irrefl _ h1
    · rcases hq j i h with h1 | ⟨-, h1⟩ <;> rw [hij] at h1 <;> exact lt_irrefl _ h1
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hrot : ∀ θ : ℝ, exp (θ * I) ^ S.h = exp ((S.h * θ : ℝ) * I) := by
    intro θ; rw [← exp_nat_mul]; congr 1; push_cast; ring
  -- differences of real parts after a small rotation
  have h1 : ∀ i j, i ≠ j → ∀ᶠ θ : ℝ in 𝓝[≠] 0,
      (exp (θ * I) ^ S.h * q i).re ≠ (exp (θ * I) ^ S.h * q j).re := by
    intro i j hij
    set w := q i - q j with hw
    have hw0 : w ≠ 0 := sub_ne_zero.2 fun h => hij (hqi h)
    have key : ∀ θ : ℝ, (exp (θ * I) ^ S.h * q i).re - (exp (θ * I) ^ S.h * q j).re =
        Real.cos (S.h * θ) * w.re - Real.sin (S.h * θ) * w.im := by
      intro θ
      rw [← sub_re, ← mul_sub, hrot, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    by_cases hre : w.re = 0
    · have him : w.im ≠ 0 := fun h => hw0 (Complex.ext hre h)
      have h2 : ∀ᶠ θ : ℝ in 𝓝 0, |S.h * θ| < Real.pi := by
        have : Continuous fun θ : ℝ => |S.h * θ| := by fun_prop
        have h3 := this.tendsto 0
        simp only [mul_zero, abs_zero] at h3
        exact h3.eventually (Iio_mem_nhds Real.pi_pos)
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with θ h3 h4 h5
      have h6 := key θ
      rw [h5, sub_self, hre, mul_zero, zero_sub, eq_comm, neg_eq_zero, mul_eq_zero] at h6
      rcases h6 with h6 | h6
      · have h7 := abs_lt.1 h3
        rw [Real.sin_eq_zero_iff_of_lt_of_lt h7.1 h7.2, mul_eq_zero] at h6
        rcases h6 with h6 | h6
        · exact hh.ne' h6
        · exact h4 h6
      · exact him h6
    · have h2 : ∀ᶠ θ : ℝ in 𝓝 0, Real.cos (S.h * θ) * w.re - Real.sin (S.h * θ) * w.im ≠ 0 := by
        have : Continuous fun θ : ℝ => Real.cos (S.h * θ) * w.re - Real.sin (S.h * θ) * w.im := by
          fun_prop
        exact this.continuousAt.eventually_ne (by simpa using hre)
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with θ h3 h4
      rw [← key, h4, sub_self] at h3; exact h3 rfl
  have h2 : ∀ᶠ θ : ℝ in 𝓝[≠] 0, S.rot a₀ θ ∈ O := by
    have h3 : Continuous fun θ : ℝ => S.rot a₀ θ := by unfold rot; fun_prop
    have h4 := h3.tendsto 0
    have h5 : S.rot a₀ 0 = a₀ := by funext i; simp [rot]
    rw [h5] at h4
    exact (h4.eventually hO).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ θ : ℝ in 𝓝[≠] 0, ∀ i j, i ≠ j →
      (exp (θ * I) ^ S.h * q i).re ≠ (exp (θ * I) ^ S.h * q j).re := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [h1 i j hij] with θ h _ using h
  obtain ⟨θ, h4, h5⟩ := (h2.and h3).exists
  set ω := exp (θ * I) ^ S.h with hω
  have hω0 : ω ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hU : S.rot a₀ θ ∈ S.U := by
    refine (S.mem_U_of_roots (q := fun i => ω * q i)
      (fun i j h => hqi (mul_left_cancel₀ hω0 h)) fun i => ?_).1
    rw [S.reg_rot]; exact (hroot _).2 ⟨i, rfl⟩
  obtain ⟨q', hq', hroot'⟩ := S.exists_sorted hU
  refine ⟨_, h4, q', fun i j hij => ?_, hroot', hU⟩
  rcases hq' i j hij with h | ⟨h, h'⟩
  · exact h
  · exfalso
    have h6 : ∀ i, ∃ k, q' i = ω * q k := by
      intro i
      have h7 := (hroot' (q' i)).2 ⟨i, rfl⟩
      have h8 : q' i = ω * (ω⁻¹ * q' i) := by rw [mul_inv_cancel_left₀ hω0]
      rw [h8, S.reg_rot] at h7
      obtain ⟨k, hk⟩ := (hroot _).1 h7
      exact ⟨k, by rw [← hk, mul_inv_cancel_left₀ hω0]⟩
    obtain ⟨k, hk⟩ := h6 i
    obtain ⟨l, hl⟩ := h6 j
    have hkl : k ≠ l := by
      rintro rfl
      rw [hk, hl] at h'; exact lt_irrefl _ h'
    rw [hk, hl] at h
    exact h5 k l hkl h

end Inv

end CaseFree
