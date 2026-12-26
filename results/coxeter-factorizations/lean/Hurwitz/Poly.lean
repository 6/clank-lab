import Hurwitz.LocalLab

/-! The polynomial `Δ(a + z b)` in `z`, and the connectedness of the set of lines with `n` simple
roots. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

open Polynomial in
/-- `Δ(a + z b)` as a polynomial in `z`. -/
noncomputable def pol (a : Fin S.n → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i => C (a i) + X * C (S.b i)) S.Δ

lemma eval_pol (a : Fin S.n → ℂ) (z : ℂ) :
    (S.pol a).eval z = MvPolynomial.eval (S.pt a z) S.Δ := by
  have h : (Polynomial.evalRingHom z).comp
      (MvPolynomial.aeval (R := ℂ) fun i => Polynomial.C (a i) +
        Polynomial.X * Polynomial.C (S.b i)).toRingHom = MvPolynomial.eval (S.pt a z) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [pt]; exact mul_comm _ _
  exact congrArg (fun φ : MvPolynomial (Fin S.n) ℂ →+* ℂ => φ S.Δ) h

lemma isRoot_pol {a : Fin S.n → ℂ} {z : ℂ} : (S.pol a).IsRoot z ↔ ¬ S.Reg (S.pt a z) := by
  rw [Polynomial.IsRoot, eval_pol, Reg, not_not]

/-- The quotient `Δ(a + z b) / z ^ n` tends to `Δ(b)`. -/
lemma pol_tendsto (a : Fin S.n → ℂ) :
    Tendsto (fun t : ℝ => (S.pol a).eval (t : ℂ) / (t : ℂ) ^ S.n) atTop
      (𝓝 (MvPolynomial.eval S.b S.Δ)) := by
  have hh : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hs : (0 : ℝ) < 1 / S.h := by positivity
  have h1 : Tendsto (fun t : ℝ => S.near (a, (t : ℂ))) atTop (𝓝 S.b) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h2 : Tendsto (fun t : ℝ => powb (-(1 / S.h : ℝ) : ℝ) t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_rpow_neg_atTop hs).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [norm_powb _ (by exact_mod_cast ht.ne'), Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have h3 := ((h2.pow (S.d i)).mul_const (a i)).const_add (S.b i)
    rwa [zero_pow (by have := S.two_le i; omega), zero_mul, add_zero] at h3
  have h2 := ((MvPolynomial.continuous_eval S.Δ).tendsto S.b).comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h3 : S.pt a t = fun i => powb (1 / S.h : ℝ) t ^ S.d i * S.near (a, (t : ℂ)) i :=
    funext (S.pt_eq a ht0)
  have h4 : powb (1 / S.h : ℝ) (t : ℂ) ^ (S.n * S.h) = (t : ℂ) ^ S.n := by
    rw [mul_comm, pow_mul, powb_pow]
    have : (S.h : ℂ) * ((1 / S.h : ℝ) : ℂ) = 1 := by
      push_cast; rw [mul_one_div, div_self]; exact_mod_cast S.hpos.ne'
    rw [this, one_mul, exp_logb ht0]
  rw [eval_pol, h3, S.wt, h4, mul_div_cancel_left₀ _ (pow_ne_zero _ ht0)]
  rfl

/-- For a nonzero polynomial, `p(t) / t ^ deg p` tends to the leading coefficient. -/
lemma tendsto_lead {p : Polynomial ℂ} :
    Tendsto (fun t : ℝ => p.eval (t : ℂ) / (t : ℂ) ^ p.natDegree) atTop (𝓝 p.leadingCoeff) := by
  have h1 : Tendsto (fun t : ℝ => ((t : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have h2 := (p.reverse.continuous.tendsto 0).comp h1
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let _ := invertibleOfNonzero ht0
  have h3 := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (t : ℂ) p
  rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id] at h3
  rw [← h3, mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
  rfl

lemma pol_ne_zero (a : Fin S.n → ℂ) : S.pol a ≠ 0 := by
  intro h
  have h1 := S.pol_tendsto a
  simp only [h, Polynomial.eval_zero, zero_div] at h1
  exact S.reg (tendsto_nhds_unique h1 tendsto_const_nhds)

lemma natDegree_pol (a : Fin S.n → ℂ) : (S.pol a).natDegree = S.n := by
  have h1 := S.pol_tendsto a
  have h2 := tendsto_lead (p := S.pol a)
  have hL : (S.pol a).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (S.pol_ne_zero a)
  have hD : MvPolynomial.eval S.b S.Δ ≠ 0 := S.reg
  set m := (S.pol a).natDegree
  have hinf : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rcases lt_trichotomy m S.n with h | h | h
  · exfalso
    have h3 := h2.mul (hinf.pow (S.n - m))
    rw [zero_pow (by omega), mul_zero] at h3
    refine hD (tendsto_nhds_unique h1 (h3.congr' ?_))
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have : S.n = m + (S.n - m) := by omega
    nth_rewrite 2 [this]
    rw [pow_add, inv_pow]; field_simp
  · exact h
  · exfalso
    have h3 := h1.mul (hinf.pow (m - S.n))
    rw [zero_pow (by omega), mul_zero] at h3
    refine hL (tendsto_nhds_unique h2 (h3.congr' ?_))
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have : m = S.n + (m - S.n) := by omega
    nth_rewrite 2 [this]
    rw [pow_add, inv_pow]; field_simp

lemma lead_pol (a : Fin S.n → ℂ) : (S.pol a).leadingCoeff = MvPolynomial.eval S.b S.Δ := by
  have h2 := tendsto_lead (p := S.pol a)
  rw [S.natDegree_pol a] at h2
  exact tendsto_nhds_unique h2 (S.pol_tendsto a)

/-- The lines with `n` simple roots. -/
def U : Set (Fin S.n → ℂ) := {a | (S.pol a).Separable}

/-- `n` different roots are all the roots, and they are simple. -/
lemma mem_U_of_roots {a : Fin S.n → ℂ} {q : Fin S.n → ℂ} (hq : Function.Injective q)
    (h : ∀ i, ¬ S.Reg (S.pt a (q i))) :
    a ∈ S.U ∧ ∀ z, ¬ S.Reg (S.pt a z) → ∃ i, z = q i := by
  classical
  have h0 := S.pol_ne_zero a
  have h1 : (Finset.univ.image q) ⊆ (S.pol a).roots.toFinset := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, isRoot_pol]; exact h i
  have h2 : (Finset.univ.image q).card = S.n := by
    rw [Finset.card_image_of_injective _ hq]; simp
  have h3 : Multiset.card (S.pol a).roots ≤ S.n := by
    rw [← S.natDegree_pol a]; exact Polynomial.card_roots' _
  have h4 : (S.pol a).roots.toFinset.card ≤ Multiset.card (S.pol a).roots :=
    Multiset.toFinset_card_le _
  have h5 := Finset.card_le_card h1
  have h6 : Finset.univ.image q = (S.pol a).roots.toFinset :=
    Finset.eq_of_subset_of_card_le h1 (by omega)
  constructor
  · have hn : (S.pol a).roots.Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup]; omega
    exact (Polynomial.nodup_roots_iff_of_splits h0 (IsAlgClosed.splits _)).1 hn
  · intro z hz
    have : z ∈ (S.pol a).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, isRoot_pol]; exact hz
    rw [← h6] at this
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi.symm⟩

lemma card_roots {a : Fin S.n → ℂ} (ha : a ∈ S.U) : (S.pol a).roots.toFinset.card = S.n := by
  have hn : (S.pol a).roots.Nodup := Polynomial.nodup_roots ha
  rw [Multiset.toFinset_card_of_nodup hn, ← S.natDegree_pol a]
  exact (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _))

open Polynomial in
/-- The family over the line through `a` and `a'`. -/
noncomputable def pol2 (a a' : Fin S.n → ℂ) : ℂ[X][X] :=
  MvPolynomial.eval₂ (C.comp C) (fun i => C (C (a i) + X * C (a' i - a i)) + X * C (C (S.b i))) S.Δ

lemma pol2_map (a a' : Fin S.n → ℂ) (s : ℂ) :
    (S.pol2 a a').map (Polynomial.evalRingHom s) = S.pol (a + s • (a' - a)) := by
  have h : (Polynomial.mapRingHom (Polynomial.evalRingHom s)).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        (fun i => Polynomial.C (Polynomial.C (a i) + Polynomial.X * Polynomial.C (a' i - a i)) +
          Polynomial.X * Polynomial.C (Polynomial.C (S.b i)))) =
      (MvPolynomial.aeval (R := ℂ) fun i => Polynomial.C ((a + s • (a' - a)) i) +
        Polynomial.X * Polynomial.C (S.b i)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact congrArg (fun φ : MvPolynomial (Fin S.n) ℂ →+* Polynomial ℂ => φ S.Δ) h

/-- A polynomial with a multiple root has resultant 0 with its derivative. -/
lemma resultant_zero {p : Polynomial ℂ} (h0 : p ≠ 0) (hdeg : 0 < p.natDegree)
    (h : ¬ p.Separable) : Polynomial.resultant p p.derivative = 0 := by
  classical
  have h1 : ¬ p.roots.Nodup := fun hn =>
    h ((Polynomial.nodup_roots_iff_of_splits h0 (IsAlgClosed.splits _)).1 hn)
  rw [Multiset.nodup_iff_count_le_one] at h1
  push Not at h1
  obtain ⟨z, hz⟩ := h1
  rw [Polynomial.count_roots, Polynomial.one_lt_rootMultiplicity_iff_isRoot h0] at hz
  have hd0 : p.derivative ≠ 0 := by
    intro h2
    have := Polynomial.derivative_eq_zero.1 h2
    omega
  set u := p.leadingCoeff with hu
  set w := p.derivative.leadingCoeff with hw
  have hu0 : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 h0
  have hw0 : w ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hd0
  set f := Polynomial.C u⁻¹ * p with hf
  set g := Polynomial.C w⁻¹ * p.derivative with hg
  have hpf : p = Polynomial.C u * f := by
    rw [hf, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hu0, Polynomial.C_1, one_mul]
  have hpg : p.derivative = Polynomial.C w * g := by
    rw [hg, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hw0, Polynomial.C_1, one_mul]
  have hfm : f.Monic := by
    rw [hf, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hu0]
  have hgm : g.Monic := by
    rw [hg, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hw0]
  have hfd : p.natDegree = f.natDegree := by
    rw [hf, Polynomial.natDegree_C_mul (inv_ne_zero hu0)]
  have hgd : p.derivative.natDegree = g.natDegree := by
    rw [hg, Polynomial.natDegree_C_mul (inv_ne_zero hw0)]
  have hres : Polynomial.resultant f g = 0 := by
    rw [Polynomial.resultant_eq_prod_roots_sub f g hfm hgm (IsAlgClosed.splits _)
      (IsAlgClosed.splits _)]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨(z, z), ?_, sub_self z⟩)
    refine Multiset.mem_product.2 ⟨?_, ?_⟩
    · rw [Polynomial.mem_roots hfm.ne_zero, Polynomial.IsRoot, hf, Polynomial.eval_mul,
        show p.eval z = 0 from hz.1, mul_zero]
    · rw [Polynomial.mem_roots hgm.ne_zero, Polynomial.IsRoot, hg, Polynomial.eval_mul,
        show p.derivative.eval z = 0 from hz.2, mul_zero]
  rw [hfd, hgd]
  have hpp : Polynomial.resultant p p.derivative f.natDegree g.natDegree =
      Polynomial.resultant (Polynomial.C u * f) (Polynomial.C w * g) f.natDegree g.natDegree := by
    rw [← hpf, ← hpg]
  rw [hpp, Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right, hres, mul_zero, mul_zero]

/-- All but finitely many lines of a pencil have simple roots, if one has. -/
lemma countable_bad {a : Fin S.n → ℂ} (ha : a ∈ S.U) (a' : Fin S.n → ℂ) :
    {s : ℂ | a + s • (a' - a) ∉ S.U}.Countable := by
  let F := S.pol2 a a'
  let R := Polynomial.resultant F F.derivative S.n (S.n - 1)
  have hder : ∀ x, (S.pol x).derivative.natDegree = S.n - 1 := fun x => by
    rw [Polynomial.natDegree_derivative, S.natDegree_pol]
  have hR : ∀ s, R.eval s = Polynomial.resultant (S.pol (a + s • (a' - a)))
      (S.pol (a + s • (a' - a))).derivative := by
    intro s
    rw [S.natDegree_pol, hder, ← S.pol2_map a a' s, Polynomial.derivative_map,
      Polynomial.resultant_map_map]
    rfl
  have hR0 : R ≠ 0 := by
    intro h
    have h1 := hR 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero] at h1
    exact Polynomial.resultant_ne_zero _ _ ha h1.symm
  refine (R.roots.toFinset.finite_toSet.subset fun s hs => ?_).countable
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR0, Polynomial.IsRoot, hR]
  exact resultant_zero (S.pol_ne_zero _) (by rw [S.natDegree_pol]; exact S.npos) hs

/-- The set of lines with `n` simple roots is preconnected. -/
lemma preconn_U : IsPreconnected S.U := by
  refine isPreconnected_of_forall_pair fun a ha a' ha' => ?_
  let B : Set ℂ := {s : ℂ | a + s • (a' - a) ∉ S.U}
  have hB : IsPreconnected Bᶜ := ((S.countable_bad ha a').isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  refine ⟨(fun s : ℂ => a + s • (a' - a)) '' Bᶜ, ?_, ⟨0, ?_, by simp⟩, ⟨1, ?_, by simp⟩,
    hB.image _ (by fun_prop)⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact not_not.1 hs
  · simpa [B] using ha
  · simpa [B] using ha'

end Inv

end CaseFree
