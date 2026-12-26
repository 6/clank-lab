import Hurwitz.Near
import Hurwitz.Alg
import Hurwitz.Fiber

/-! The number of lines with roots `0, …, n - 1`. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

open MvPolynomial in
/-- A polynomial which scales like a homogeneous one is homogeneous. -/
lemma homogeneous_of_scaling {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {k : ℕ}
    (h : ∀ t : ℂ, t ≠ 0 → ∀ x, eval (t • x) p = t ^ k * eval x p) : p.IsHomogeneous k := by
  have hdec := MvPolynomial.sum_homogeneousComponent p
  have h1 : ∀ j, j ≠ k → homogeneousComponent j p = 0 := by
    intro j hj
    by_cases hjd : p.totalDegree < j
    · exact homogeneousComponent_eq_zero _ _ hjd
    refine MvPolynomial.funext fun x => ?_
    let q : Polynomial ℂ := ∑ i ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (eval x (homogeneousComponent i p)) * Polynomial.X ^ i -
        Polynomial.C (eval x p) * Polynomial.X ^ k
    have hq : q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot q (Set.Infinite.mono (s := {(0 : ℂ)}ᶜ)
        (fun t ht => ?_) (Set.finite_singleton _).infinite_compl)
      have h2 : eval (t • x) p = ∑ i ∈ Finset.range (p.totalDegree + 1),
          t ^ i * eval x (homogeneousComponent i p) := by
        conv_lhs => rw [← hdec]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => eval_smul_of_hom (homogeneousComponent_isHomogeneous i p) t x
      change q.eval t = 0
      simp only [q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero, mul_comm (eval x p), ← h t ht x, h2]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 := congrArg (fun r : Polynomial ℂ => r.coeff j) hq
    simp only [q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h3
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi.symm])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h)] at h3
    simpa [hj] using h3
  have h2 : p = homogeneousComponent k p := by
    conv_lhs => rw [← hdec]
    refine Finset.sum_eq_single k (fun i _ hi => h1 i hi) fun h => ?_
    exact homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at h; omega)
  rw [h2]; exact homogeneousComponent_isHomogeneous k p

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

/-- The coefficients of `Δ(a + z b)` are weighted homogeneous. -/
lemma coeff_pol {t : ℂ} (ht : t ≠ 0) (a : Fin S.n → ℂ) (k : ℕ) (hk : k ≤ S.n) :
    (S.pol fun i => t ^ S.d i * a i).coeff k = t ^ ((S.n - k) * S.h) * (S.pol a).coeff k := by
  have hbt : ∀ i, t ^ S.d i * S.b i = t ^ S.h * S.b i := fun i => by
    by_cases hd : S.d i = S.h
    · rw [hd]
    · rw [S.b_zero (lt_of_le_of_ne (S.d_le i) hd)]; simp
  have h1 : (S.pol fun i => t ^ S.d i * a i).comp (Polynomial.C (t ^ S.h) * Polynomial.X) =
      Polynomial.C (t ^ (S.n * S.h)) * S.pol a := by
    refine Polynomial.funext fun z => ?_
    rw [Polynomial.eval_comp, eval_pol, Polynomial.eval_mul (p := Polynomial.C (t ^ (S.n * S.h))), Polynomial.eval_C, eval_pol S a, ← S.wt]
    refine congrArg (fun a => MvPolynomial.eval a S.Δ) (funext fun i => ?_)
    simp only [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [mul_add, mul_left_comm (t ^ S.d i) z, hbt]; ring
  have h2 := congrArg (fun r : Polynomial ℂ => r.coeff k) h1
  simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at h2
  have h3 : t ^ (S.n * S.h) = t ^ ((S.n - k) * S.h) * (t ^ S.h) ^ k := by
    rw [← pow_mul, ← pow_add]; congr 1
    rw [Nat.sub_mul, mul_comm S.h k]
    exact (Nat.sub_add_cancel (Nat.mul_le_mul_right _ hk)).symm
  rw [h3] at h2
  have h4 : (t ^ S.h) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht)
  exact mul_right_cancel₀ h4 (by rw [h2]; ring)

section count

variable (T : (Fin S.n → ℂ) ≃ₗ[ℂ] V) (p : Fin S.n → MvPolynomial (Fin S.n) ℂ)

/-- The coefficients of `Δ(f(x) + z b)`, as polynomials in `x`. -/
noncomputable def Gc (k : ℕ) : MvPolynomial (Fin S.n) ℂ :=
  (MvPolynomial.aeval (fun i => Polynomial.C (p i) +
    Polynomial.X * Polynomial.C (MvPolynomial.C (S.b i))) S.Δ :
      Polynomial (MvPolynomial (Fin S.n) ℂ)).coeff k

variable {T p} (hp : ∀ x i, S.f (T x) i = MvPolynomial.eval x (p i))

include hp in
lemma eval_Gc (x : Fin S.n → ℂ) (k : ℕ) :
    MvPolynomial.eval x (S.Gc p k) = (S.pol (S.f (T x))).coeff k := by
  have h : (Polynomial.mapRingHom (MvPolynomial.eval x)).comp
      (MvPolynomial.aeval (R := ℂ) fun i => Polynomial.C (p i) +
        Polynomial.X * Polynomial.C (MvPolynomial.C (S.b i))).toRingHom =
      (MvPolynomial.aeval (R := ℂ) fun i => Polynomial.C (S.f (T x) i) +
        Polynomial.X * Polynomial.C (S.b i)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin S.n) ℂ) (Polynomial (MvPolynomial (Fin S.n) ℂ))]
    · intro i; simp [hp]
  have h1 := congrArg (fun φ : MvPolynomial (Fin S.n) ℂ →+* Polynomial ℂ => (φ S.Δ).coeff k) h
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at h1
  exact h1

include hp in
lemma Gc_hom (k : ℕ) (hk : k ≤ S.n) : (S.Gc p k).IsHomogeneous ((S.n - k) * S.h) := by
  refine homogeneous_of_scaling fun t ht x => ?_
  rw [S.eval_Gc hp, S.eval_Gc hp, map_smul,
    show S.f (t • T x) = fun i => t ^ S.d i * S.f (T x) i from funext fun i => S.hom t _ i,
    S.coeff_pol ht _ k hk]

/-- The polynomial with roots `1, …, n`. -/
noncomputable def tgt : Polynomial ℂ :=
  Polynomial.C (MvPolynomial.eval S.b S.Δ) * ∏ i : Fin S.n, (Polynomial.X - Polynomial.C ((i.val : ℂ) + 1))

lemma tgt_deg : S.tgt.natDegree = S.n ∧ S.tgt.leadingCoeff = MvPolynomial.eval S.b S.Δ := by
  have h0 : MvPolynomial.eval S.b S.Δ ≠ 0 := S.reg
  have hm : (∏ i : Fin S.n, (Polynomial.X - Polynomial.C ((i.val : ℂ) + 1))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  constructor
  · rw [tgt, Polynomial.natDegree_C_mul h0, Polynomial.natDegree_prod_of_monic _ _ fun i _ =>
      Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  · rw [tgt, Polynomial.leadingCoeff_mul, hm.leadingCoeff, Polynomial.leadingCoeff_C, mul_one]

lemma tgt_eval (z : ℂ) : S.tgt.eval z = 0 ↔ ∃ i : Fin S.n, z = (i.val : ℂ) + 1 := by
  have h0 : MvPolynomial.eval S.b S.Δ ≠ 0 := S.reg
  rw [tgt, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, or_iff_right h0,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

lemma root_inj {n : ℕ} : Function.Injective fun i : Fin n => ((i.val : ℂ) + 1) := fun i j h => by
  have h' : (i.val : ℂ) + 1 = (j.val : ℂ) + 1 := h
  exact Fin.ext (by exact_mod_cast add_right_cancel h')

/-- The polynomial of a line is determined by its `n` roots. -/
lemma pol_eq_tgt {a : Fin S.n → ℂ} :
    S.pol a = S.tgt ↔ ∀ i : Fin S.n, ¬ S.Reg (S.pt a ((i.val : ℂ) + 1)) := by
  classical
  constructor
  · intro h i
    rw [← isRoot_pol, h]; exact (S.tgt_eval _).2 ⟨i, rfl⟩
  · intro h
    have h0 := S.pol_ne_zero a
    have hd : (S.pol a).degree = S.n := by
      rw [Polynomial.degree_eq_natDegree h0, S.natDegree_pol]
    have h1 : S.tgt ≠ 0 := by
      rw [← Polynomial.leadingCoeff_ne_zero, S.tgt_deg.2]; exact S.reg
    have hd' : S.tgt.degree = S.n := by
      rw [Polynomial.degree_eq_natDegree h1, S.tgt_deg.1]
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (Finset.univ.image fun i : Fin S.n => ((i.val : ℂ) + 1)) ?_ ?_
    · rw [Finset.card_image_of_injective _ root_inj, Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_sub_lt_left (hd.trans hd'.symm) h0
        (by rw [S.lead_pol, S.tgt_deg.2])).trans_eq hd
    · intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      rw [(S.tgt_eval _).2 ⟨i, rfl⟩]; exact S.isRoot_pol.2 (h i)

/-- The first `n` coefficients determine the polynomial. -/
lemma pol_eq_tgt' {a : Fin S.n → ℂ} :
    (∀ k : Fin S.n, (S.pol a).coeff k = S.tgt.coeff k) ↔ S.pol a = S.tgt := by
  refine ⟨fun h => Polynomial.ext fun m => ?_, fun h k => by rw [h]⟩
  rcases lt_trichotomy m S.n with hm | hm | hm
  · exact h ⟨m, hm⟩
  · have h1 := S.lead_pol a
    have h2 := S.tgt_deg.2
    rw [Polynomial.leadingCoeff, S.natDegree_pol] at h1
    rw [Polynomial.leadingCoeff, S.tgt_deg.1] at h2
    rw [hm, h1, h2]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [S.natDegree_pol]; exact hm),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [S.tgt_deg.1]; exact hm)]

/-- The lines with roots `1, …, n`. -/
def A1 : Set (Fin S.n → ℂ) := {a | ∀ i : Fin S.n, ¬ S.Reg (S.pt a ((i.val : ℂ) + 1))}

/-- The lines with roots `0, …, n - 1`. -/
def A0 : Set (Fin S.n → ℂ) := {a | ∀ i : Fin S.n, ¬ S.Reg (S.pt a (i.val : ℂ))}

lemma prod_deg {n h : ℕ} : ∏ k : Fin n, ((n - k.val) * h) = n.factorial * h ^ n := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm, ← Finset.prod_range_add_one_eq_factorial,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.revPerm_apply, Fin.val_rev]; have := i.2; omega

include hp in
/-- **The number of points of `ℂⁿ` over the given roots.** -/
theorem card_X1 : {x : Fin S.n → ℂ | S.f (T x) ∈ S.A1}.ncard = S.n.factorial * S.h ^ S.n := by
  have hset : {x : Fin S.n → ℂ | S.f (T x) ∈ S.A1} =
      {x | ∀ k : Fin S.n, MvPolynomial.eval x (S.Gc p k) = S.tgt.coeff k} := by
    ext x
    change (∀ i : Fin S.n, ¬ S.Reg (S.pt (S.f (T x)) ((i.val : ℂ) + 1))) ↔ _
    rw [← S.pol_eq_tgt, ← S.pol_eq_tgt']
    simp only [mem_ofPred_eq, S.eval_Gc hp]
  rw [hset, ← prod_deg]
  refine (Bez.ncard_fiber (G := fun k : Fin S.n => S.Gc p k) (Equiv.refl _)
    (fun k => S.Gc_hom hp k k.2.le) (fun k => Nat.mul_pos (by have := k.2; omega) S.hpos) ?_ _ ?_).2
  · -- the only common zero is `0`
    intro x hx
    have h1 : S.f (T x) = 0 := by
      refine S.ll_zero fun z hz => ?_
      have h2 : S.pol (S.f (T x)) = Polynomial.C (MvPolynomial.eval S.b S.Δ) * Polynomial.X ^ S.n := by
        refine Polynomial.ext fun m => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rcases lt_trichotomy m S.n with hm | hm | hm
        · rw [ite_eq_right hm.ne, mul_zero, ← S.eval_Gc hp]; exact hx ⟨m, hm⟩
        · have h1 := S.lead_pol (S.f (T x))
          rw [Polynomial.leadingCoeff, S.natDegree_pol] at h1
          rw [ite_eq_left hm, mul_one, hm, h1]
        · rw [ite_eq_right hm.ne', mul_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [S.natDegree_pol]; exact hm)]
      unfold Reg
      rw [← eval_pol, h2]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero S.reg (pow_ne_zero _ hz)
    by_contra h
    exact S.f_ne_zero (fun h0 => h (T.map_eq_zero_iff.1 h0)) h1
  · -- local injectivity
    intro x hx
    have h1 : S.f (T x) ∈ S.A1 := by
      refine S.pol_eq_tgt.1 (S.pol_eq_tgt'.1 fun k => ?_)
      rw [← S.eval_Gc hp]; exact hx k
    have h2 : S.Reg (S.f (T x)) := by
      have h3 : S.pt (S.f (T x)) 0 = S.f (T x) := by simp [pt]
      rw [← h3]
      by_contra h4
      rw [← S.isRoot_pol, S.pol_eq_tgt.2 h1] at h4
      obtain ⟨i, hi⟩ := (S.tgt_eval 0).1 h4
      have : ((i.val + 1 : ℕ) : ℂ) = 0 := by push_cast; exact hi.symm
      exact absurd (Nat.cast_eq_zero.1 this) (Nat.succ_ne_zero _)
    obtain ⟨N, hN, hinj⟩ := pol_inj (S := S) (a₀ := S.f (T x))
      (e := fun i : Fin S.n => (i.val : ℂ) + 1) (fun i j h => by
        have h' : ((i.val : ℂ) + 1).re = ((j.val : ℂ) + 1).re := h
        simp only [add_re, natCast_re, one_re] at h'
        exact Fin.ext (by exact_mod_cast add_right_cancel h')) h1
    obtain ⟨φ, hφ, hφf⟩ := S.exists_homeo (x := T x) h2
    have hT : Continuous T := T.toContinuousLinearEquiv.continuous
    have hU : T ⁻¹' (φ.source ∩ S.f ⁻¹' N) ∈ 𝓝 x := hT.continuousAt.preimage_mem_nhds
      (Filter.inter_mem (φ.open_source.mem_nhds hφ) (S.f_cont.continuousAt.preimage_mem_nhds hN))
    refine ⟨_, hU, fun u hu u' hu' huu => ?_⟩
    have h5 : S.pol (S.f (T u)) = S.pol (S.f (T u')) := by
      refine Polynomial.ext fun m => ?_
      rcases lt_trichotomy m S.n with hm | hm | hm
      · rw [← S.eval_Gc hp, ← S.eval_Gc hp]; exact congrFun huu ⟨m, hm⟩
      · have h1 := S.lead_pol (S.f (T u))
        have h2 := S.lead_pol (S.f (T u'))
        rw [Polynomial.leadingCoeff, S.natDegree_pol] at h1 h2
        rw [hm, h1, h2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [S.natDegree_pol]; exact hm),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [S.natDegree_pol]; exact hm)]
    have h6 := hinj _ hu.2 _ hu'.2 h5
    exact T.injective (φ.injOn hu.1 hu'.1 (by rw [hφf]; exact h6))

include hp in
/-- `f` is surjective. -/
lemma f_surj (hhom : ∀ i, (p i).IsHomogeneous (S.d i)) (a : Fin S.n → ℂ) :
    ∃ x, S.f (T x) = a := by
  have hz : ∀ x : Fin S.n → ℂ, (∀ j, MvPolynomial.eval x (p j) = 0) → x = 0 := fun x hx => by
    by_contra h
    exact S.f_ne_zero (fun h0 => h (T.map_eq_zero_iff.1 h0))
      (funext fun i => (hp x i).trans (hx i))
  have := Bez.finite_AA hhom (fun i => by have := S.two_le i; omega) hz
  have hinj := Bez.injective_AA (G := p) (Equiv.refl _)
  have : FaithfulSMul (MvPolynomial (Fin S.n) ℂ) (Bez.AA p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hi : IsIntegral (MvPolynomial (Fin S.n) ℂ) (0 : Bez.AA p) := Algebra.IsIntegral.isIntegral _
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    ((minpoly (MvPolynomial (Fin S.n) ℂ) (0 : Bez.AA p)).map (MvPolynomial.eval a)) (by
      rw [(minpoly.monic hi).degree_map]
      exact (minpoly.degree_pos hi).ne')
  obtain ⟨x, hx, -⟩ := Bez.exists_point (G := p) 0 a ht
  exact ⟨x, funext fun i => (hp x i).trans (hx i)⟩

lemma reg_of_A1 {a : Fin S.n → ℂ} (ha : a ∈ S.A1) : S.Reg a := by
  have h3 : S.pt a 0 = a := by simp [pt]
  rw [← h3]
  by_contra h4
  rw [← S.isRoot_pol, S.pol_eq_tgt.2 ha] at h4
  obtain ⟨i, hi⟩ := (S.tgt_eval 0).1 h4
  have : ((i.val + 1 : ℕ) : ℂ) = 0 := by push_cast; exact hi.symm
  exact absurd (Nat.cast_eq_zero.1 this) (Nat.succ_ne_zero _)

/-- Moving the roots by one. -/
lemma card_A0 : Nat.card S.A0 = Nat.card S.A1 := by
  have h : ∀ (a : Fin S.n → ℂ) (z : ℂ), S.pt (a - S.b) (z + 1) = S.pt a z := fun a z => by
    simp only [pt, add_smul, one_smul]; abel
  refine Nat.card_congr ⟨fun a => ⟨a.1 - S.b, fun i => ?_⟩, fun a => ⟨a.1 + S.b, fun i => ?_⟩,
    fun a => Subtype.ext (sub_add_cancel _ _), fun a => Subtype.ext (add_sub_cancel_right _ _)⟩
  · rw [h]; exact a.2 i
  · have := a.2 i
    rwa [← add_sub_cancel_right a.1 S.b, h] at this

include hp in
/-- **The number of lines with roots `0, …, n - 1`.** -/
theorem card_lines (hhom : ∀ i, (p i).IsHomogeneous (S.d i)) :
    Nat.card S.A0 * Nat.card S.W = S.n.factorial * S.h ^ S.n := by
  rw [card_A0, ← S.card_X1 hp, ← Nat.card_prod, ← Nat.card_coe_set_eq]
  choose σ hσ using S.f_surj hp hhom
  refine Nat.card_congr (Equiv.ofBijective (fun q : S.A1 × S.W =>
    (⟨T.symm ((q.2 : V ≃ₗᵢ[ℂ] V) (T (σ q.1))), by
      change S.f (T (T.symm _)) ∈ S.A1
      rw [T.apply_symm_apply, S.inv _ q.2.2, hσ]; exact q.1.2⟩ :
      {x : Fin S.n → ℂ | S.f (T x) ∈ S.A1})) ⟨?_, ?_⟩)
  · rintro ⟨a, g⟩ ⟨a', g'⟩ h
    have h1 : (g : V ≃ₗᵢ[ℂ] V) (T (σ a)) = (g' : V ≃ₗᵢ[ℂ] V) (T (σ a')) :=
      T.symm.injective (congrArg Subtype.val h)
    have h2 := congrArg S.f h1
    rw [S.inv _ g.2, S.inv _ g'.2, hσ, hσ] at h2
    have h3 : a = a' := Subtype.ext h2
    subst h3
    have h4 := S.free' g.2 g'.2 (x := T (σ a)) (by rw [hσ]; exact S.reg_of_A1 a.2) h1
    rw [Subtype.ext h4]
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg, h⟩ := S.orb (T (σ (S.f (T x)))) (T x) (hσ _)
    refine ⟨(⟨_, hx⟩, ⟨g, hg⟩), Subtype.ext ?_⟩
    change T.symm (g (T (σ (S.f (T x))))) = x
    rw [h, T.symm_apply_apply]

end count

end Inv

end CaseFree
