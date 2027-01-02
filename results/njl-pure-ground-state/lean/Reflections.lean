import Local
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! Every permutation of finitely many modes, with arbitrary signs, is
implemented by an automorphism of the CAR algebra. It is a finite product
of conjugations by reflections 1 - d* d, so it is conjugation by a unitary of
any *-subalgebra that contains the modes involved. -/
namespace NJL.Reflections
variable {A : Type} [CStarAlgebra A]

/-- Conjugation by a unitary of a given subalgebra. -/
def Inner (B : StarSubalgebra ℂ A) (σ : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∃ u ∈ B, star u * u = 1 ∧ u * star u = 1 ∧ ∀ x, σ x = u * x * star u

theorem Inner.refl (B : StarSubalgebra ℂ A) : Inner B (StarAlgEquiv.refl ℂ A) :=
  ⟨1, one_mem B, by simp, by simp, fun x => by simp⟩

theorem Inner.trans {B : StarSubalgebra ℂ A} {σ τ : A ≃⋆ₐ[ℂ] A} (h : Inner B σ) (k : Inner B τ) :
    Inner B (σ.trans τ) := by
  obtain ⟨u, hu, u1, u2, hs⟩ := h
  obtain ⟨v, hv, v1, v2, ht⟩ := k
  refine ⟨v * u, mul_mem hv hu, ?_, ?_, fun x => ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star v), v1, one_mul, u1]
  · rw [star_mul, mul_assoc, ← mul_assoc u, u2, one_mul, v2]
  · change τ (σ x) = _
    rw [hs, ht, star_mul]
    simp only [mul_assoc]

/-- Conjugation by 1 - d* d changes the sign of d and fixes whatever
anticommutes with d and d*. -/
theorem reflection {d : A} (sq : d * d = 0) (two : d * star d + star d * d = 2) :
    ∃ σ : A ≃⋆ₐ[ℂ] A, σ d = -d ∧
      (∀ x, x * d = -(d * x) → x * star d = -(star d * x) → σ x = x) ∧
      ∀ B : StarSubalgebra ℂ A, d ∈ B → Inner B σ := by
  let U : A := 1 - star d * d
  have dd : d * star d * d = 2 * d := by
    have := congrArg (· * d) two
    simpa only [add_mul, mul_assoc, sq, mul_zero, add_zero] using this
  have sa : star U = U := by simp [U]
  have uu : U * U = 1 := by
    have : star d * d * (star d * d) = 2 * (star d * d) := by
      rw [mul_assoc, ← mul_assoc d, dd, two_mul, two_mul, mul_add]
    simp only [U, sub_mul, mul_sub, one_mul, mul_one, this, two_mul]
    abel
  let u : unitary A := ⟨U, by rw [Unitary.mem_iff, sa]; exact ⟨uu, uu⟩⟩
  have ap (x : A) : Unitary.conjStarAlgAut ℂ A u x = U * x * U := by
    rw [Unitary.conjStarAlgAut_apply]
    change U * x * star U = _
    rw [sa]
  refine ⟨Unitary.conjStarAlgAut ℂ A u, ?_, fun x h1 h2 => ?_, fun B hB =>
    ⟨U, B.toSubalgebra.sub_mem (one_mem B)
      (show star d * d ∈ B from mul_mem (star_mem hB) hB), by rw [sa, uu],
      by rw [sa, uu], fun x => by rw [ap, sa]⟩⟩
  · have ud : U * d = d := by simp [U, sub_mul, mul_assoc, sq]
    have du : d * U = -d := by
      simp only [U, mul_sub, mul_one, ← mul_assoc, dd, two_mul]
      abel
    rw [ap, ud, du]
  · have c : x * U = U * x := by
      simp only [U, mul_sub, sub_mul, mul_one, one_mul]
      rw [← mul_assoc, h2, neg_mul, mul_assoc, h1, mul_neg, neg_neg, mul_assoc]
    rw [ap, mul_assoc, c, ← mul_assoc, uu, one_mul]

open Model

theorem star_anti (i j : Mode) : star (field i) * star (field j) = -(star (field j) * star (field i)) := by
  rw [← star_mul, ← star_mul, anti, star_neg]

theorem square (i : Mode) : field i * field i = 0 := by
  have h := anti i i
  have : (2:ℂ) • (field i * field i) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- Exchange two modes. -/
theorem swap (m n : Mode) : ∃ σ : CAR ≃⋆ₐ[ℂ] CAR,
    (∀ k, σ (field k) = field (Equiv.swap m n k)) ∧
      ∀ B : StarSubalgebra ℂ CAR, field m ∈ B → field n ∈ B → Inner B σ := by
  rcases eq_or_ne m n with rfl | ne
  · exact ⟨StarAlgEquiv.refl ℂ CAR, fun k => by simp, fun B _ _ => Inner.refl B⟩
  let d := field m - field n
  have h1 : d * d = 0 := by
    simp only [d, sub_mul, mul_sub, square, anti m n]; abel
  have cm := cross m m
  have cn := cross n n
  rw [ite_eq_left rfl] at cm cn
  have h2 : d * star d + star d * d = 2 := by
    have : d * star d + star d * d =
        (field m * star (field m) + star (field m) * field m) +
        (field n * star (field n) + star (field n) * field n) -
        (field m * star (field n) + star (field n) * field m) -
        (field n * star (field m) + star (field m) * field n) := by
      simp only [d, star_sub, sub_mul, mul_sub]; abel
    rw [this, cm, cn, cross, cross, ite_eq_right ne, ite_eq_right ne.symm, sub_zero, sub_zero,
      one_add_one_eq_two]
  obtain ⟨σ, s1, s2, s3⟩ := reflection h1 h2
  have plus : σ (field m + field n) = field m + field n := by
    refine s2 _ ?_ ?_
    · simp only [d, add_mul, mul_add, sub_mul, mul_sub, square, anti m n]; abel
    · have a1 := cross m n
      have a2 := cross n m
      rw [ite_eq_right ne] at a1
      rw [ite_eq_right ne.symm] at a2
      have b : (field m + field n) * star d + star d * (field m + field n) =
          (field m * star (field m) + star (field m) * field m) -
          (field n * star (field n) + star (field n) * field n) -
          (field m * star (field n) + star (field n) * field m) +
          (field n * star (field m) + star (field m) * field n) := by
        simp only [d, star_sub, add_mul, mul_add, sub_mul, mul_sub]; abel
      rw [cm, cn, a1, a2, sub_self, sub_zero, add_zero] at b
      exact eq_neg_of_add_eq_zero_left b
  have two (x y z : CAR) (h : (2:ℂ) • x = (2:ℂ) • y) : x = y :=
    smul_right_injective _ (two_ne_zero (α := ℂ)) h
  have em : σ (field m) = field n := by
    refine two _ _ 0 ?_
    rw [← map_smul, show (2:ℂ) • field m = (field m + field n) + d by
      simp only [d, two_smul]; abel, map_add, plus, s1]
    simp only [d, two_smul]; abel
  have en : σ (field n) = field m := by
    refine two _ _ 0 ?_
    rw [← map_smul, show (2:ℂ) • field n = (field m + field n) - d by
      simp only [d, two_smul]; abel, map_sub, plus, s1]
    simp only [d, two_smul]; abel
  refine ⟨σ, fun k => ?_, fun B hm hn => s3 B (B.toSubalgebra.sub_mem hm hn)⟩
  by_cases km : k = m
  · rw [km, Equiv.swap_apply_left, em]
  by_cases kn : k = n
  · rw [kn, Equiv.swap_apply_right, en]
  rw [Equiv.swap_apply_of_ne_of_ne km kn]
  refine s2 _ ?_ ?_
  · simp only [d, mul_sub, sub_mul, anti k m, anti k n]; abel
  · simp only [d, star_sub, mul_sub, sub_mul, cross_ne km, cross_ne kn]; abel

/-- Change the sign of one mode. -/
theorem minus (m : Mode) : ∃ σ : CAR ≃⋆ₐ[ℂ] CAR,
    (∀ k, σ (field k) = (if k = m then (-1:ℂ) else 1) • field k) ∧
      ∀ B : StarSubalgebra ℂ CAR, field m ∈ B → Inner B σ := by
  let c : ℂ := ((√2 : ℝ) : ℂ)
  have cc : c * c = 2 := by
    simp only [c]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have sc : star c = c := Complex.conj_ofReal _
  have c0 : c ≠ 0 := fun h => by simp [h] at cc
  have cm := cross m m
  rw [ite_eq_left rfl] at cm
  obtain ⟨σ, s1, s2, s3⟩ := reflection (d := c • field m) (by rw [smul_mul_smul_comm, square, smul_zero])
    (by rw [star_smul, sc, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, cm, cc,
      ← Algebra.algebraMap_eq_smul_one, map_ofNat])
  refine ⟨σ, fun k => ?_, fun B hm => s3 B (SMulMemClass.smul_mem _ hm)⟩
  by_cases km : k = m
  · subst km
    rw [ite_eq_left rfl, neg_one_smul]
    refine smul_right_injective _ c0 ?_
    change c • σ (field k) = c • -field k
    rw [← map_smul, s1, smul_neg]
  · rw [ite_eq_right km, one_smul]
    refine s2 _ ?_ ?_
    · rw [mul_smul_comm, smul_mul_assoc, anti k m, smul_neg]
    · rw [star_smul, mul_smul_comm, smul_mul_assoc, cross_ne km, smul_neg]

theorem signs (s : Finset Mode) : ∃ σ : CAR ≃⋆ₐ[ℂ] CAR,
    (∀ k, σ (field k) = (if k ∈ s then (-1:ℂ) else 1) • field k) ∧
      ∀ B : StarSubalgebra ℂ CAR, (∀ m ∈ s, field m ∈ B) → Inner B σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨StarAlgEquiv.refl ℂ CAR, fun k => by simp, fun B _ => Inner.refl B⟩
  | insert m s hm ih =>
    obtain ⟨σ, hσ, iσ⟩ := ih
    obtain ⟨ρ, hρ, iρ⟩ := minus m
    refine ⟨σ.trans ρ, fun k => ?_, fun B hB =>
      (iσ B fun k hk => hB k (Finset.mem_insert_of_mem hk)).trans
        (iρ B (hB m (Finset.mem_insert_self m s)))⟩
    change ρ (σ (field k)) = _
    rw [hσ, map_smul, hρ, smul_smul]
    congr 1
    by_cases km : k = m
    · subst km; simp [hm]
    · simp [km]

/-- Permute the modes of a finite set. -/
theorem permute {p : Mode → Prop} [DecidablePred p] [Finite {m // p m}]
    (π : Equiv.Perm {m // p m}) :
    ∃ σ : CAR ≃⋆ₐ[ℂ] CAR, (∀ k, σ (field k) = field (Equiv.Perm.ofSubtype π k)) ∧
      ∀ B : StarSubalgebra ℂ CAR, (∀ m, p m → field m ∈ B) → Inner B σ := by
  classical
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨StarAlgEquiv.refl ℂ CAR, fun k => by simp, fun B _ => Inner.refl B⟩
  | swap_mul f x y _ ih =>
    obtain ⟨σ, hσ, iσ⟩ := ih
    obtain ⟨ρ, hρ, iρ⟩ := swap (x : Mode) y
    refine ⟨σ.trans ρ, fun k => ?_, fun B hB => (iσ B hB).trans (iρ B (hB x x.2) (hB y y.2))⟩
    change ρ (σ (field k)) = _
    rw [hσ, hρ, map_mul, Equiv.Perm.ofSubtype_swap_eq]
    rfl

#print axioms signs
#print axioms permute
end NJL.Reflections
