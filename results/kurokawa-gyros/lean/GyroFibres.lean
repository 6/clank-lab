import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Connected
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option autoImplicit false
open Filter Polynomial
open scoped Matrix
noncomputable section
namespace Gyro

/-! # Finiteness of fixed-momentum singular fibres

The affine-to-homogeneous argument uses a field of germs of real sequences.
An injective sequence gives a transcendental element. A valuation ring
containing the constants but missing that element allows simultaneous
rescaling, then reduction to a nonzero solution at infinity.
-/

private abbrev L := (hyperfilter ℕ).toFilter
private abbrev K := Germ L ℝ
private abbrev seqHom : (ℕ → ℝ) →+* K := Germ.coeRingHom L
private abbrev constHom : ℝ →+* K := seqHom.comp (Pi.constRingHom ℕ ℝ)

private theorem not_integral {x : ℕ → ℝ} (hi : Function.Injective x) :
    ¬ IsIntegral constHom.range (seqHom x) := by
  classical
  rintro ⟨p, hp, hroot⟩
  let e := RingEquiv.ofLeftInverse (f := constHom) (Function.leftInverse_invFun constHom.injective)
  let q := p.map e.symm.toRingHom
  have hq : q.Monic := hp.map _
  have he : constHom.comp e.symm.toRingHom = algebraMap constHom.range K := by
    ext a
    exact congrArg Subtype.val (e.apply_symm_apply a)
  have hz : seqHom (fun n => q.eval (x n)) = 0 := by
    have hh : (fun n => q.eval (x n)) = q.eval₂ (Pi.constRingHom ℕ ℝ) x := by
      funext n
      let v : (ℕ → ℝ) →+* ℝ := Pi.evalRingHom _ n
      change _ = v _
      rw [Polynomial.hom_eval₂]
      rfl
    rw [hh, Polynomial.hom_eval₂]
    change (p.map _).eval₂ constHom _ = 0
    rw [Polynomial.eval₂_map, he]
    exact hroot
  have hEv : ∀ᶠ n in L, q.eval (x n) = 0 :=
    (Germ.coe_eq (f := fun n => q.eval (x n)) (g := fun _ => (0 : ℝ))).mp hz
  have hf := q.roots.toFinset.finite_toSet.preimage hi.injOn
  apply hf.notMem_hyperfilter
  exact hEv.mono (fun n hn => Multiset.mem_toFinset.mpr ((mem_roots hq.ne_zero).mpr hn))

private theorem outside {x : ℕ → ℝ} (hi : Function.Injective x) :
    ∃ A : ValuationSubring K, (∀ a, constHom a ∈ A) ∧ seqHom x ∉ A := by
  by_contra! hc
  apply not_integral hi
  change seqHom x ∈ (integralClosure constHom.range K).toSubring
  have hh := iInf_valuationSubring_superset (s := (constHom.range : Set K))
  rw [Subring.closure_eq] at hh
  rw [← hh, Subring.mem_iInf]
  exact fun A => hc A.val (fun a => A.property ⟨a, rfl⟩)

abbrev V (R : Type) := Fin 3 → R

variable {I : Type} [Fintype I] {R S : Type} [CommRing R] [CommRing S]

/-- Equations for gimbal momenta h on axes g with sum H and singular
torque matrix, homogenized using t. Affine settings have t = 1. -/
structure Equations (g : I → V R) (H : V R) (h : I → V R) (t : R) : Prop where
  normal (i : I) : g i ⬝ᵥ h i = 0
  length (i : I) : h i ⬝ᵥ h i = t ^ 2
  total (d : Fin 3) : ∑ i, h i d = t * H d
  minor (i j k : I) :
    (g i ⨯₃ h i) ⬝ᵥ ((g j ⨯₃ h j) ⨯₃ (g k ⨯₃ h k)) = 0

private lemma map_cross (f : R →+* S) (a b : V R) :
    f ∘ (a ⨯₃ b) = (f ∘ a) ⨯₃ (f ∘ b) := by
  funext d
  fin_cases d <;> simp [cross_apply]

variable {g h : I → V R} {H : V R} {t : R}

private theorem Equations.map (hs : Equations g H h t) (f : R →+* S) :
    Equations (fun i => f ∘ g i) (f ∘ H) (fun i => f ∘ h i) (f t) where
  normal i := by simpa only [RingHom.map_dotProduct, map_zero] using congrArg f (hs.normal i)
  length i := by simpa only [RingHom.map_dotProduct, map_pow] using congrArg f (hs.length i)
  total d := by simpa only [map_sum, map_mul, Function.comp_apply] using congrArg f (hs.total d)
  minor i j k := by
    simpa only [RingHom.map_dotProduct, map_cross, map_zero] using congrArg f (hs.minor i j k)

private theorem equations_of_maps {J : Type} (f : J → R →+* S)
    (inj : ∀ a b, (∀ j, f j a = f j b) → a = b)
    (hs : ∀ j, Equations (fun i => f j ∘ g i) (f j ∘ H) (fun i => f j ∘ h i) (f j t)) :
    Equations g H h t where
  normal i := inj _ _ fun j => by
    rw [RingHom.map_dotProduct, map_zero]
    exact (hs j).normal i
  length i := inj _ _ fun j => by
    rw [RingHom.map_dotProduct, map_pow]
    exact (hs j).length i
  total d := inj _ _ fun j => by
    rw [map_sum, map_mul]
    exact (hs j).total d
  minor i j k := inj _ _ fun l => by
    simp only [RingHom.map_dotProduct, map_cross, map_zero]
    exact (hs l).minor i j k

private theorem Equations.scale (hs : Equations g H h 1) (a : R) :
    Equations g H (fun i => a • h i) a where
  normal i := by simp [dotProduct_smul, hs.normal]
  length i := by simp [smul_dotProduct, dotProduct_smul, hs.length, pow_two]
  total d := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.total, one_mul]
  minor i j k := by
    simp only [map_smul, LinearMap.smul_apply, dotProduct_smul,
      smul_dotProduct, hs.minor, smul_zero]

private theorem in_germs {axes : I → V ℝ} {P : V ℝ}
    {w : ℕ → I → V ℝ} (hw : ∀ n, Equations axes P (w n) 1) :
    Equations (fun i => constHom ∘ axes i) (constHom ∘ P)
      (fun i d => seqHom (fun n => w n i d)) 1 := by
  let c := Pi.constRingHom ℕ ℝ
  have he : Equations (fun i => c ∘ axes i) (c ∘ P) (fun i d n => w n i d) 1 :=
    equations_of_maps (Pi.evalRingHom _) (fun _ _ e => funext e) hw
  simpa only [map_one] using! he.map seqHom

/-- Normalize at a coordinate of largest valuation. The new denominator
vanishes in the residue field and the selected coordinate becomes 1. -/
private theorem rescale {axes : I → V ℝ} {P : V ℝ} {x : I → V K}
    (hs : Equations (fun i => constHom ∘ axes i) (constHom ∘ P) x 1)
    (A : ValuationSubring K) (ha : ∀ a, constHom a ∈ A)
    {i : I} {d : Fin 3} (hout : x i d ∉ A) :
    ∃ (f : ℝ →+* IsLocalRing.ResidueField A) (w : I → V (IsLocalRing.ResidueField A)),
      Equations (fun j => f ∘ axes j) (f ∘ P) w 0 ∧ ∃ j, w j ≠ 0 := by
  classical
  let val : I × Fin 3 → _ := fun r => A.valuation (x r.1 r.2)
  obtain ⟨⟨j,b⟩, _, hm⟩ := Finset.univ.exists_max_image val ⟨(i,d), Finset.mem_univ _⟩
  let z := x j b
  have hz : 1 < A.valuation z :=
    lt_of_lt_of_le (lt_of_not_ge (mt (A.valuation_le_one_iff _).mp hout))
      (hm (i,d) (Finset.mem_univ _))
  have hz0 : z ≠ 0 := by
    intro e
    rw [e, map_zero] at hz
    exact (not_lt_of_ge zero_le_one) hz
  have hinv : z⁻¹ ∈ A.nonunits :=
    A.inv_mem_nonunits_iff.mpr (.inr (mt (A.valuation_le_one_iff _).mpr (not_le.mpr hz)))
  let s : A := ⟨z⁻¹, A.nonunits_subset hinv⟩
  have hy (k : I) (l : Fin 3) : z⁻¹ * x k l ∈ A := by
    rw [mul_comm, ← div_eq_mul_inv, ← A.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_one.trans hz)]
    exact hm (k,l) (Finset.mem_univ _)
  let y : I → V A := fun k l => ⟨_, hy k l⟩
  let c : ℝ →+* A := constHom.codRestrict A.toSubring ha
  have ht : Equations (fun k => c ∘ axes k) (c ∘ P) y s :=
    equations_of_maps (fun _ : Unit => A.toSubring.subtype)
      (fun _ _ hh => Subtype.ext (hh ())) (fun _ => hs.scale z⁻¹)
  let r := IsLocalRing.residue A
  have hr : r s = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hinv)
  have he : y j b = 1 := Subtype.ext (inv_mul_cancel₀ hz0)
  refine ⟨r.comp c, fun k => r ∘ y k, ?_, j, ?_⟩
  · have e := ht.map r
    rw [hr] at e
    exact e
  · intro e
    have hb := congrFun e b
    change r (y j b) = 0 at hb
    rw [he, map_one] at hb
    exact one_ne_zero hb

/- The geometry after reduction only needs a field of characteristic
different from two. We use scalar triple products in place of complex
eigenvectors so the residue field need not be algebraically closed. -/

variable {F : Type} [Field F]

private lemma gram (v w z : V F) :
    (v ⬝ᵥ (w ⨯₃ z)) ^ 2 =
      (v ⬝ᵥ v) * ((w ⬝ᵥ w) * (z ⬝ᵥ z) - (w ⬝ᵥ z) ^ 2)
      - (v ⬝ᵥ w) ^ 2 * (z ⬝ᵥ z) - (v ⬝ᵥ z) ^ 2 * (w ⬝ᵥ w)
      + 2 * (v ⬝ᵥ w) * (v ⬝ᵥ z) * (w ⬝ᵥ z) := by
  have he := cross_dot_cross v (w ⨯₃ z) v (w ⨯₃ z)
  rw [dotProduct_comm (w ⨯₃ z) v, cross_dot_cross w z w z,
    cross_cross_eq_smul_sub_smul'] at he
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm w v, dotProduct_comm z w] at he
  linear_combination he

private lemma separated {a b v w : V F} (hab : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≠ 0)
    (hv : v ≠ 0) (hw : w ≠ 0) (hvv : v ⬝ᵥ v = 0) (hww : w ⬝ᵥ w = 0)
    (hav : a ⬝ᵥ v = 0) (hbw : b ⬝ᵥ w = 0) : v ⬝ᵥ w ≠ 0 := by
  intro hvw
  have hc : v ⨯₃ w = 0 := by
    funext d
    have hh := gram v w (Pi.single d 1)
    rw [triple_product_permutation, triple_product_permutation,
      single_dotProduct] at hh
    simpa [hvv, hww, hvw] using hh
  have haw : a ⬝ᵥ w = 0 := by
    have hh := cross_cross_eq_smul_sub_smul' a v w
    rw [hc, map_zero, dotProduct_comm v a, hav, zero_smul, sub_zero] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_right hv
  have ht : w ⬝ᵥ (a ⨯₃ b) = 0 := by
    have hh := gram w a b
    rw [dotProduct_comm w a, dotProduct_comm w b] at hh
    simpa [hww, haw, hbw] using hh
  have hn : w ⨯₃ (a ⨯₃ b) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm w b, hbw, haw]
    simp
  have hh := cross_cross_eq_smul_sub_smul' (a ⨯₃ b) w (a ⨯₃ b)
  rw [hn, map_zero, ht, zero_smul, sub_zero] at hh
  exact hw ((smul_eq_zero.mp hh.symm).resolve_left hab)

private theorem no_infinity (two : (2 : F) ≠ 0) {a w : I → V F} {P : V F}
    (unit : ∀ i, a i ⬝ᵥ a i = 1)
    (apart : ∀ i j, i ≠ j → (a i ⨯₃ a j) ⬝ᵥ (a i ⨯₃ a j) ≠ 0)
    (hs : Equations a P w 0) (i : I) : w i = 0 := by
  classical
  by_contra hi
  have iso (j : I) : w j ⬝ᵥ w j = 0 := by simpa using hs.length j
  have sum : ∑ j, w j = 0 := by
    funext d
    rw [Fintype.sum_apply, hs.total, zero_mul]
    rfl
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ w j ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun k _ e => h k e)] at sum
    exact hi sum
  let u : I → V F := fun j => a j ⨯₃ w j
  have iso' (k : I) : u k ⬝ᵥ u k = 0 := by
    unfold u
    rw [cross_dot_cross, iso, hs.normal]
    ring
  have active (k : I) (hk : w k ≠ 0) : u k ≠ 0 := by
    intro he
    have hh := cross_cross_eq_smul_sub_smul' (a k) (a k) (w k)
    unfold u at he
    rw [he, map_zero, unit, hs.normal, zero_smul, one_smul, zero_sub] at hh
    exact hk (neg_eq_zero.mp hh.symm)
  have pair (r s : I) (hr : w r ≠ 0) (hss : w s ≠ 0) (hrs : r ≠ s) :
      u r ⬝ᵥ u s ≠ 0 :=
    separated (apart r s hrs) (active r hr) (active s hss) (iso' r) (iso' s)
      (dot_self_cross _ _) (dot_self_cross _ _)
  have rest (k : I) (hki : k ≠ i) (hkj : k ≠ j) : w k = 0 := by
    by_contra hk
    have hg := gram (u i) (u j) (u k)
    have hm : u i ⬝ᵥ (u j ⨯₃ u k) = 0 := hs.minor i j k
    rw [hm, iso', iso', iso'] at hg
    have hp := mul_ne_zero (mul_ne_zero (mul_ne_zero two (pair i j hi hj hji.symm))
      (pair i k hi hk hki.symm)) (pair j k hj hk hkj.symm)
    exact hp (by simpa using hg.symm)
  have hh := congrArg (fun b => w i ⬝ᵥ b) sum
  rw [dotProduct_sum, dotProduct_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh
  · exact separated (apart i j hji.symm) hi hj (iso i) (iso j) (hs.normal i) (hs.normal j) hh
  · intro k _ hkj
    by_cases hki : k = i
    · subst k
      exact iso i
    · rw [rest k hki hkj, dotProduct_zero]

/-- For any labelled finite array of unit axes with no two parallel
(in either orientation), there are only finitely many singular settings
at any prescribed total momentum. No genericity condition on H. -/
theorem finite_singular_fibre (axes : I → V ℝ) (P : V ℝ)
    (unit : ∀ i, axes i ⬝ᵥ axes i = 1)
    (apart : ∀ i j, i ≠ j → axes i ⨯₃ axes j ≠ 0) :
    {h : I → V ℝ | Equations axes P h 1}.Finite := by
  classical
  let B := {h : I → V ℝ | Equations axes P h 1}
  suffices ∀ i d, ((fun h : I → V ℝ => h i d) '' B).Finite by
    refine (Set.Finite.pi' (fun i => Set.Finite.pi' (fun d => this i d))).subset ?_
    intro h hh i d
    exact ⟨h, hh, rfl⟩
  intro i d
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose w hw he using fun n => (e n).property
  have hi : Function.Injective (fun n => w n i d) := by
    intro n m h
    exact e.injective (Subtype.ext ((he n).symm.trans (h.trans (he m))))
  obtain ⟨A, ha, hout⟩ := outside hi
  have hg := in_germs (axes := axes) (P := P) (w := w) hw
  obtain ⟨f, y, hs, j, hj⟩ := rescale hg A ha (i := i) (d := d) hout
  apply hj
  apply no_infinity _ _ _ hs
  · simpa only [map_ofNat, map_zero] using f.injective.ne (two_ne_zero : (2 : ℝ) ≠ 0)
  · intro k
    rw [← RingHom.map_dotProduct, unit, map_one]
  · intro k l hkl
    have hne : (axes k ⨯₃ axes l) ⬝ᵥ (axes k ⨯₃ axes l) ≠ 0 := by
      exact mt dotProduct_self_eq_zero.mp (apart k l hkl)
    rw [← map_cross, ← RingHom.map_dotProduct]
    simpa only [map_zero] using f.injective.ne hne

/-- Kurokawa, Conjecture 1, for settings represented by their labelled
momenta. Every three distinct axes span space. Singularity is expressed
by all the three-column torque determinants being zero. -/
theorem singular_motion_constant {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (hn : 3 < Fintype.card I) (axes : I → V ℝ) (P : V ℝ)
    (unit : ∀ i, axes i ⬝ᵥ axes i = 1)
    (independent : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      axes k ⬝ᵥ (axes i ⨯₃ axes j) ≠ 0)
    (motion : T → I → V ℝ) (hc : Continuous motion)
    (hs : ∀ t, Equations axes P (motion t) 1) (s t : T) :
    motion s = motion t := by
  classical
  have apart : ∀ i j, i ≠ j → axes i ⨯₃ axes j ≠ 0 := by
    intro i j hij hzero
    have hex : ∃ k, i ≠ k ∧ j ≠ k := by
      by_contra! h
      have hsub : Finset.univ ⊆ ({i, j} : Finset I) := by
        intro k _
        by_cases he : i = k
        · simp [he]
        · simp [h k he]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Finset.card_pair hij] at hle
      omega
    obtain ⟨k, hik, hjk⟩ := hex
    apply independent i j k hij hik hjk
    rw [hzero, dotProduct_zero]
  have fin : (Set.range motion).Finite :=
    (finite_singular_fibre axes P unit apart).subset (Set.range_subset_iff.mpr hs)
  by_contra h
  exact (isPreconnected_range hc).infinite_of_nontrivial
    ⟨_, Set.mem_range_self s, _, Set.mem_range_self t, h⟩ fin

#print axioms Gyro.finite_singular_fibre
#print axioms Gyro.singular_motion_constant
end Gyro
