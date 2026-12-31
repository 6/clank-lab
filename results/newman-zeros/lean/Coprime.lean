import Reduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Development proof of reciprocal coprimality.

We count disk roots with multiplicity. For a root whose inverse is also
a root, the same property holds for every root of its minimal polynomial.
Separability bounds the degree by four. Removing such a factor leaves
room for only one disk root in the quotient, so the quotient cannot
contain another such factor. The minimal polynomial of the exterior
root must therefore be quadratic, and evaluation at one gives the
integrality of the sum of the two roots.
-/

open Polynomial

namespace HJ.Coprime
noncomputable section

private abbrev cm (p : ℤ[X]) := p.map (algebraMap ℤ ℂ)
private abbrev disk (p : ℤ[X]) := (cm p).roots.filter fun z => ‖z‖ < 1
private def poly (n : ℕ) (a : Word) : ℤ[X] :=
  ∑ i ∈ Finset.range (n+1), C (a i) * X^i

private lemma cm_poly (n : ℕ) (a : Word) : cm (poly n a) = pol n a := by
  simp [cm, poly, pol, Polynomial.map_sum]

private lemma poly_props {n : ℕ} {a : Word} (ha : binary (n+1) a) (he : a n = 1) :
    (poly n a).Monic ∧ (poly n a).natDegree = n ∧ (poly n a).eval 0 = 1 := by
  have hd : (poly n a).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hc : (poly n a).coeff n = 1 := by
    simp [poly, finsetSum_coeff, he]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by simp [hc]), ?_⟩
  rw [← coeff_zero_eq_eval_zero]
  simp [poly, finsetSum_coeff, ha.1]

private lemma reverse_eval (n : ℕ) (a : Word) {z : ℂ} (hz : z ≠ 0) :
    (cm (poly n (rev n a))).eval z = z^n * (cm (poly n a)).eval (z⁻¹) := by
  simp only [cm_poly, pol, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, rev]
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i => z^n * ((a i : ℂ) * (z⁻¹)^i))]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, inv_pow]
  rw [show z^n = z^i * z^(n-i) by rw [← pow_add, Nat.add_sub_of_le hi']]
  field_simp

private lemma nodup_min {z : ℂ} (hz : IsIntegral ℤ z) :
    (cm (minpoly ℤ z)).roots.Nodup := by
  have h : IsIntegral ℚ z := hz.tower_top
  have e : minpoly ℚ z = (minpoly ℤ z).map (algebraMap ℤ ℚ) := by
    simpa using minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hz
  apply nodup_roots
  unfold cm
  rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← Polynomial.map_map, ← e]
  exact (minpoly.irreducible h).separable.map

private lemma eval_cast (p : ℤ[X]) (x : ℤ) :
    (cm p).eval (x : ℂ) = ↑(p.eval x) := by
  simp [cm, eval_map]

private lemma big_prod (s : Multiset ℂ) (hs : ∀ z ∈ s, 1 < ‖z‖) :
    1 ≤ ‖s.prod‖ ∧ (s ≠ 0 → 1 < ‖s.prod‖) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have h := (ih (fun z hz => hs z (by simp [hz]))).1
    rw [Multiset.prod_cons, norm_mul]
    have h' := lt_of_lt_of_le (hs x (by simp))
      (le_mul_of_one_le_right (norm_nonneg x) h)
    exact ⟨h'.le, fun _ => h'⟩


private lemma pass_root {p f : ℤ[X]} (hd : p ∣ f) {z : ℂ}
    (hz : (cm p).eval z = 0) : (cm f).eval z = 0 := by
  obtain ⟨g,rfl⟩ := hd
  rw [cm, Polynomial.map_mul, eval_mul, show eval z (p.map _) = 0 from hz, zero_mul]

private structure Data (f : ℤ[X]) : Prop where
  monic : f.Monic
  zero : f.eval 0 = 1
  circle : ∀ z : ℂ, ‖z‖ = 1 → (cm f).eval z ≠ 0
  count : (disk f).card = 2
  reciprocal : ∃ g : ℤ[X], ∀ z : ℂ, z ≠ 0 →
    ((cm g).eval z = 0 ↔ (cm f).eval (z⁻¹) = 0)

variable {f : ℤ[X]} (D : Data f)
include D

private lemma nonzero {z : ℂ} (hz : (cm f).eval z = 0) : z ≠ 0 := by
  rintro rfl
  have h := eval_cast f 0
  simp [D.zero, hz] at h

/-- Every nonconstant monic integral factor has constant term ±1.
If all its roots were exterior, their product would have norm greater than one. -/
private lemma inside {p : ℤ[X]} (hm : p.Monic) (hd : p ∣ f) (hp : 0 < p.natDegree) :
    0 < (disk p).card := by
  have h₀ : p.eval 0 ∣ (1 : ℤ) := by
    obtain ⟨g,hg⟩ := hd
    exact ⟨g.eval 0, by rw [← eval_mul, ← hg, D.zero]⟩
  have hn : ‖(cm p).eval 0‖ = 1 := by
    have h := eval_cast p 0
    rw [Int.cast_zero] at h
    rw [h]
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h₀) with h|h <;> simp [h]
  have sp := IsAlgClosed.splits (cm p)
  rw [sp.eval_eq_prod_roots, (hm.map _).leadingCoeff, one_mul] at hn
  by_contra! h
  have her := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  have hall : ∀ x ∈ (cm p).roots.map (fun t => 0 - t), 1 < ‖x‖ := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
    have hz' := pass_root hd ((mem_roots (hm.map _).ne_zero).mp hz)
    simpa using lt_of_le_of_ne (le_of_not_gt (her z hz)) (fun he => D.circle z he.symm hz')
  apply hn.not_gt
  apply (big_prod _ hall).2
  intro he
  have hh := congrArg Multiset.card he
  rw [Multiset.card_map, ← sp.natDegree_eq_card_roots, hm.natDegree_map, Multiset.card_zero] at hh
  omega


private def paired (f : ℤ[X]) (z : ℂ) : Prop :=
  (cm f).eval z = 0 ∧ (cm f).eval (z⁻¹) = 0

private lemma inherited {z : ℂ} (hi : IsIntegral ℤ z) (hp : paired f z)
    {y : ℂ} (hy : y ∈ (cm (minpoly ℤ z)).roots) : paired f y := by
  have hq := (mem_roots ((minpoly.monic hi).map _).ne_zero).mp hy
  have transfer (g : ℤ[X]) (hg : (cm g).eval z = 0) : (cm g).eval y = 0 := by
    apply pass_root _ hq
    apply minpoly.isIntegrallyClosed_dvd hi
    rwa [aeval_def, ← eval_map]
  have hyf := transfer f hp.1
  obtain ⟨g,hg⟩ := D.reciprocal
  exact ⟨hyf, (hg y (nonzero D hyf)).mp
    (transfer g ((hg z (nonzero D hp.1)).mpr hp.2))⟩

omit D in
private lemma inverse_small {z : ℂ} (hz : 1 < ‖z‖) : ‖z⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

/-- The roots lie in the disk multiset or its image under inversion. -/
private lemma small_degree {z : ℂ} (hi : IsIntegral ℤ z) (hp : paired f z) :
    (minpoly ℤ z).natDegree ≤ 4 := by
  let s := disk f
  have hsub : (cm (minpoly ℤ z)).roots ⊆ s + s.map (fun t => t⁻¹) := by
    intro y hy
    obtain ⟨hyf, hyi⟩ := inherited D hi hp hy
    have hm := (D.monic.map (algebraMap ℤ ℂ)).ne_zero
    apply Multiset.mem_add.mpr
    rcases lt_or_gt_of_ne (show ‖y‖ ≠ 1 from fun e => D.circle y e hyf) with h|h
    · exact Or.inl (Multiset.mem_filter.mpr ⟨(mem_roots hm).mpr hyf, h⟩)
    · exact Or.inr (Multiset.mem_map.mpr ⟨y⁻¹,
        Multiset.mem_filter.mpr ⟨(mem_roots hm).mpr hyi, inverse_small h⟩, inv_inv y⟩)
  have hc := Multiset.card_le_card ((Multiset.le_iff_subset (nodup_min hi)).mpr hsub)
  rw [Multiset.card_add, Multiset.card_map, show s.card = 2 from D.count,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, (minpoly.monic hi).natDegree_map] at hc
  exact hc

private lemma cut {p : ℤ[X]} (hm : p.Monic) (hd : p ∣ f) {z : ℂ}
    (hz : (cm p).eval z = 0) (hi : (cm f).eval (z⁻¹) = 0) :
    ∃ r : ℤ[X], r.Monic ∧ r ∣ f ∧ p = minpoly ℤ z * r ∧
      p.natDegree ≤ 4 + r.natDegree ∧
      (disk p).card = (disk (minpoly ℤ z)).card + (disk r).card ∧
      0 < (disk (minpoly ℤ z)).card := by
  have h : aeval z p = 0 := by rwa [aeval_def, ← eval_map]
  have hint : IsIntegral ℤ z := ⟨p, hm, h⟩
  obtain ⟨r,hr⟩ := minpoly.isIntegrallyClosed_dvd hint h
  have hq := minpoly.monic hint
  have hmr := hq.of_mul_monic_left (hr ▸ hm : (minpoly ℤ z * r).Monic)
  refine ⟨r, hmr, dvd_trans (by rw [hr]; exact dvd_mul_left _ _) hd, hr, ?_, ?_, ?_⟩
  · rw [hr, natDegree_mul hq.ne_zero hmr.ne_zero]
    exact Nat.add_le_add_right (small_degree D hint ⟨pass_root hd hz, hi⟩) _
  · unfold disk cm
    rw [hr, Polynomial.map_mul, roots_mul (mul_ne_zero (hq.map _).ne_zero (hmr.map _).ne_zero),
      Multiset.filter_add, Multiset.card_add]
  · exact inside D hq (dvd_trans (by rw [hr]; exact dvd_mul_right _ _) hd)
      (minpoly.natDegree_pos hint)


/-- After removing the minimal polynomial of a paired root, the quotient
cannot have another paired root. Otherwise two factors of degree at most
four and a positive-degree remainder each contribute a disk root. -/
private lemma unique_small (hn : 21 ≤ f.natDegree) {z : ℂ} (hp : paired f z) :
    ∃ w : ℂ, ∀ y : ℂ, paired f y → ‖y‖ < 1 → y = w := by
  obtain ⟨r,hm,hd,hr,hdeg,hcard,hpos⟩ := cut D D.monic (dvd_refl f) hp.1 hp.2
  have hc := D.count
  have hri := inside D hm hd (by omega)
  obtain ⟨w,hw⟩ := Multiset.card_eq_one.mp
    (show (disk (minpoly ℤ z)).card = 1 by omega)
  refine ⟨w, fun y hy hys => ?_⟩
  have hyr : (cm r).eval y ≠ 0 := by
    intro e
    obtain ⟨s,hs,hsd,_,hds,hcs,hps⟩ := cut D hm hd e hy.2
    have := inside D hs hsd (by omega)
    omega
  have hqy := hy.1
  rw [hr, cm, Polynomial.map_mul, eval_mul] at hqy
  have hint : IsIntegral ℤ z := ⟨f, D.monic, by rw [← eval_map]; exact hp.1⟩
  apply Multiset.mem_singleton.mp
  rw [← hw]
  exact Multiset.mem_filter.mpr ⟨(mem_roots ((minpoly.monic hint).map _).ne_zero).mpr
    ((mul_eq_zero.mp hqy).resolve_right hyr), hys⟩

private lemma integer_trace (hn : 21 ≤ f.natDegree) {z : ℂ} (hp : paired f z)
    (hz : 1 < ‖z‖) : ∃ k : ℤ, z + z⁻¹ = k := by
  obtain ⟨w,hw⟩ := unique_small D hn hp
  have hi : IsIntegral ℤ z := ⟨f, D.monic, by rw [← eval_map]; exact hp.1⟩
  have hzi : paired f z⁻¹ := ⟨hp.2, by rw [inv_inv]; exact hp.1⟩
  have hwz := hw _ hzi (inverse_small hz)
  let q := minpoly ℤ z
  have hq : q.Monic := minpoly.monic hi
  have hne : z ≠ z⁻¹ := fun he => (ne_of_gt (hz.trans' (inverse_small hz))) (congrArg norm he)
  have sub : (cm q).roots ⊆ ({z,z⁻¹} : Multiset ℂ) := by
    intro y hy
    have hyp := inherited D hi hp hy
    rcases lt_or_gt_of_ne (show ‖y‖ ≠ 1 from fun e => D.circle y e hyp.1) with h|h
    · have e := (hw y hyp h).trans hwz.symm
      simp [e]
    · have hyi : paired f y⁻¹ := ⟨hyp.2, by rw [inv_inv]; exact hyp.1⟩
      have e := inv_injective ((hw _ hyi (inverse_small h)).trans hwz.symm)
      simp [e]
  have hzq : z ∈ (cm q).roots := by
    apply (mem_roots (hq.map _).ne_zero).mpr
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval _ _
  have hd : q ∣ f := minpoly.isIntegrallyClosed_dvd hi
    (by rw [aeval_def, ← eval_map]; exact hp.1)
  obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp
    (inside D hq hd (minpoly.natDegree_pos hi))
  obtain ⟨hyq,hys⟩ := Multiset.mem_filter.mp hy
  have e := (hw y (inherited D hi hp hyq) hys).trans hwz.symm
  have hiq : z⁻¹ ∈ (cm q).roots := e ▸ hyq
  have he : (cm q).roots = {z,z⁻¹} := by
    refine le_antisymm ((Multiset.le_iff_subset (nodup_min hi)).mpr sub)
      ((Multiset.le_iff_subset (by simp [hne] : ({z,z⁻¹} : Multiset ℂ).Nodup)).mpr ?_)
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact hzq
    · exact hiq
  refine ⟨2 - q.eval 1, ?_⟩
  have hv := eval_cast q 1
  rw [Int.cast_one, (IsAlgClosed.splits _).eval_eq_prod_roots, (hq.map _).leadingCoeff, he] at hv
  simp at hv
  push_cast
  rw [← hv]
  field_simp [nonzero D hp.1]
  ring


omit D

private lemma modulus_bound {n : ℕ} {a : Word} (ha : binary (n+1) a)
    (he : a n = 1) {z : ℂ} (hz : (pol n a).eval z = 0) : ‖z‖ < 2 := by
  by_contra! h
  simp only [pol, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at hz
  simp only [Finset.sum_range_succ, he, Int.cast_one, one_mul] at hz
  have hle : ‖z‖^n ≤ ∑ i ∈ Finset.range n, ‖z‖^i := by
    calc
      ‖z‖^n = ‖-(z^n)‖ := by rw [norm_neg, norm_pow]
      _ = ‖∑ i ∈ Finset.range n, (a i : ℂ) * z^i‖ := by rw [eq_neg_of_add_eq_zero_left hz]
      _ ≤ _ := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rcases ha.2 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)) with hi|hi
        · simp [hi, pow_nonneg (norm_nonneg z)]
        · simp [hi, norm_pow]
  have hmul := le_mul_of_one_le_right
    ((pow_nonneg (norm_nonneg z) n).trans hle) (show 1 ≤ ‖z‖ - 1 by linarith)
  rw [geom_sum_mul] at hmul
  linarith

private lemma trace_impossible {z : ℂ} (hz : 1 < ‖z‖) (hu : ‖z‖ < 2)
    {k : ℤ} (hk : z + z⁻¹ = k) : False := by
  have hi := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq, Complex.intCast_im] at hi
  have hn : 0 < ‖z‖ := by linarith
  have he : z.im = 0 := by
    field_simp at hi
    have hmul : z.im * (‖z‖^2 - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (by nlinarith)
  have hreal : z = (z.re : ℂ) := by apply Complex.ext <;> simp [he]
  have upper : |(k : ℝ)| < 3 := by
    rw [← Complex.norm_intCast, ← hk]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [inverse_small hz])
  have lower : 2 < |(k : ℝ)| := by
    have hr := congrArg Complex.re hk
    rw [hreal] at hz hr
    simp only [Complex.norm_real, Real.norm_eq_abs] at hz
    simp only [← Complex.ofReal_inv, Complex.add_re, Complex.ofReal_re, Complex.intCast_re] at hr
    rw [← hr]
    have aux (x : ℝ) (hx : 1 < x) : 2 < x + x⁻¹ := by
      field_simp
      nlinarith
    apply lt_abs.mpr
    rcases lt_abs.mp hz with h|h
    · exact Or.inl (aux _ h)
    · right
      rw [neg_add, ← inv_neg]
      exact aux _ h
  have hl : 2 < |k| := by exact_mod_cast lower
  have hs : |k| < 3 := by exact_mod_cast upper
  omega


/-- A Newman polynomial of degree at least 21 with exactly two roots
inside the disk and none on the circle has no reciprocal pair. -/
theorem coprime : ∀ (n : ℕ) (a : Word), 21 ≤ n → binary (n+1) a → a n = 1 →
    two n a → ∀ z : ℂ, (pol n a).eval z = 0 → (pol n a).eval (z⁻¹) ≠ 0 := by
  intro n a hn ha he ht z hz hi
  obtain ⟨hm,hd,hzero⟩ := poly_props ha he
  have D : Data (poly n a) := by
    refine ⟨hm, hzero, ?_, ?_, poly n (rev n a), ?_⟩
    · rw [cm_poly]
      exact ht.1
    · unfold disk
      rw [cm_poly]
      exact ht.2
    · intro y hy
      rw [reverse_eval n a hy, mul_eq_zero, or_iff_right (pow_ne_zero n hy)]
  have exclude (x : ℂ) (hx : 1 < ‖x‖) (hf : (pol n a).eval x = 0)
      (hr : (pol n a).eval (x⁻¹) = 0) : False := by
    have hp : paired (poly n a) x := by
      unfold paired
      rw [cm_poly]
      exact ⟨hf,hr⟩
    obtain ⟨k,hk⟩ := integer_trace D (by rwa [hd]) hp hx
    exact trace_impossible hx (modulus_bound ha he hf) hk
  rcases lt_or_gt_of_ne (show ‖z‖ ≠ 1 from fun e => ht.1 z e hz) with h|h
  · have hz' := nonzero D (z := z) (by rwa [cm_poly])
    apply exclude z⁻¹ _ hi (by rwa [inv_inv])
    rw [norm_inv]
    exact one_lt_inv₀ (norm_pos_iff.mpr hz') |>.mpr h
  · exact exclude z h hz hi

#print axioms coprime

end
end HJ.Coprime

