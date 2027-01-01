import Seq
import Orbit
import FieldStab
import LemmaACore

/-!
# A uniform open set of good windows

Only one component is needed. Once inclusions of window ideals stabilize,
choose a minimal ideal. Every component on which the separating multiplier
does not vanish then has the same window identities at all greater depths.
-/

namespace Ratrec
open MvPolynomial

namespace OrbitWindow

variable {k r : ℕ}

/-- Restricting to the first coordinates preserves polynomial evaluations. -/
private theorem eval_prefix (u : ℕ → ℚ) {t m : ℕ} (h : t ≤ m)
    (P : MvPolynomial (Fin t) ℚ) (j : ℕ) :
    eval (window u m j) (rename (Fin.castLE h) P) = eval (window u t j) P := by
  rw [eval_rename]
  rfl

/-- Choose a minimal window ideal after the inclusion relation stabilizes. -/
private theorem stable_component (u : ℕ → ℚ) (O : Fin r → Set ℕ) (hr : 0 < r) :
    ∃ i t, ∀ a, vanish (window u t) (O a) ≤ vanish (window u t) (O i) →
      ∀ m ≥ t, vanish (window u m) (O i) ≤ vanish (window u m) (O a) := by
  classical
  let R (m : ℕ) : Finset (Fin r × Fin r) :=
    Finset.univ.filter fun p => vanish (window u m) (O p.1) ≤ vanish (window u m) (O p.2)
  have mem (m : ℕ) (a b : Fin r) : (a, b) ∈ R m ↔
      vanish (window u m) (O a) ≤ vanish (window u m) (O b) := by simp [R]
  have dec {t m : ℕ} (h : t ≤ m) : R m ⊆ R t := by
    rintro ⟨a, b⟩ hp
    rw [mem] at hp ⊢
    intro P hP j hj
    rw [← eval_prefix u h P j]
    refine hp (x := rename (Fin.castLE h) P) ?_ j hj
    intro n hn
    rw [eval_prefix]
    exact hP n hn
  have ex : ∃ k, ∃ m, (R m).card = k := ⟨_, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  have stable (m : ℕ) (hm : t ≤ m) : R m = R t := by
    apply Finset.eq_of_subset_of_card_le (dec hm)
    rw [ht]
    exact Nat.find_min' ex ⟨m, rfl⟩
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨i, -, hi⟩ := Set.finite_univ.exists_minimalFor
    (fun a => vanish (window u t) (O a)) Set.univ Set.univ_nonempty
  refine ⟨i, t, fun a ha m hm => ?_⟩
  rw [← mem, stable m hm, mem]
  exact hi (Set.mem_univ a) ha

/-- Clear denominators without changing the zero test on any orbit point. -/
private theorem clear_window (d : RatrecData k) (i0 : Fin k) {t : ℕ}
    (P : MvPolynomial (Fin t) ℚ) :
    ∃ H : MvPolynomial (Fin k) ℚ, ∀ n,
      eval (d.x n) H = 0 ↔ eval (window (fun j => d.x j i0) t n) P = 0 := by
  obtain ⟨H, c, hc⟩ := window_compose d i0 t P
  exact ⟨H, fun n => by rw [(hc n).2, mul_eq_zero, or_iff_right (hc n).1]⟩

/-- Transfer primality along the polynomial zero tests. -/
private theorem prime_window (d : RatrecData k) (i0 : Fin k) (S : Set ℕ)
    (hp : (vanish d.x S).IsPrime) (t : ℕ) :
    (vanish (window (fun j => d.x j i0) t) S).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).mpr ?_, ?_⟩
  · intro h
    apply hp.one_notMem
    intro j hj
    simpa using h j hj
  · intro P Q h
    obtain ⟨A, ha⟩ := clear_window d i0 P
    obtain ⟨B, hb⟩ := clear_window d i0 Q
    have hab : A * B ∈ vanish d.x S := by
      intro j hj
      rw [map_mul, mul_eq_zero, ha, hb, ← mul_eq_zero, ← map_mul]
      exact h j hj
    exact (hp.mem_or_mem hab).imp
      (fun h j hj => (ha j).mp (h j hj)) (fun h j hj => (hb j).mp (h j hj))

/-- Choose a product outside the selected prime that vanishes on every
component whose ideal is not contained in that prime. -/
private theorem multiplier {R : Type*} [CommRing R] (q : Fin r → Ideal R)
    (i : Fin r) (hp : (q i).IsPrime) :
    ∃ E : R, E ∉ q i ∧ ∀ a, ¬ q a ≤ q i → E ∈ q a := by
  classical
  have pick (a : Fin r) : ∃ e : R, e ∉ q i ∧ (¬ q a ≤ q i → e ∈ q a) := by
    by_cases h : q a ≤ q i
    · exact ⟨1, hp.one_notMem, fun hn => False.elim (hn h)⟩
    obtain ⟨e, he, hi⟩ := Set.not_subset.mp (show ¬ (q a : Set R) ⊆ q i from h)
    exact ⟨e, hi, fun _ => he⟩
  choose e he he' using pick
  refine ⟨∏ a, e a, ?_, fun a ha => ?_⟩
  · exact fun h => by
      obtain ⟨a, _, hmem⟩ := hp.prod_mem_iff.mp h
      exact he a hmem
  · exact (q a).mem_of_dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ a)) (he' a ha)

/-- A relation on one component extends to the others with the same
window ideal. The multiplier enforces it on the remaining components. -/
private theorem extend_relation (u : ℕ → ℚ) (O : Fin r → Set ℕ)
    (cover : ∀ j, ∃ a, j ∈ O a) (i : Fin r) {t m n : ℕ} (ht : t ≤ m)
    (stable : ∀ a, vanish (window u t) (O a) ≤ vanish (window u t) (O i) →
      ∀ l ≥ t, vanish (window u l) (O i) ≤ vanish (window u l) (O a))
    (E : MvPolynomial (Fin t) ℚ) (hE : eval (window u t n) E ≠ 0)
    (kill : ∀ a, ¬ vanish (window u t) (O a) ≤ vanish (window u t) (O i) →
      E ∈ vanish (window u t) (O a))
    (N D : MvPolynomial (Fin m) ℚ) (hD : eval (window u m n) D ≠ 0)
    (rel : ∀ j ∈ O i, eval (window u m j) D * u (j + m) = eval (window u m j) N) :
    Good u m n := by
  let E' := rename (Fin.castLE ht) E
  refine ⟨E' * N, E' * D, ?_, fun j => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (by unfold E'; rwa [eval_prefix]) hD
  obtain ⟨a, ha⟩ := cover j
  rw [map_mul, map_mul, mul_assoc]
  by_cases h : vanish (window u t) (O a) ≤ vanish (window u t) (O i)
  · let f := Fin.castLE (Nat.le_succ m)
    let P := rename f D * X (Fin.last m) - rename f N
    have test (l : ℕ) : eval (window u (m + 1) l) P = 0 ↔
        eval (window u m l) D * u (l + m) = eval (window u m l) N := by
      dsimp only [P, f]
      rw [map_sub, map_mul, eval_prefix, eval_prefix, eval_X, sub_eq_zero]
      rfl
    have hP : P ∈ vanish (window u (m + 1)) (O i) :=
      fun l hl => (test l).mpr (rel l hl)
    exact congrArg (_ * ·) ((test j).mp (stable a h _ (by omega) hP j ha))
  · have hz : eval (window u m j) E' = 0 := by
      unfold E'
      rw [eval_prefix]
      exact kill a h j ha
    rw [hz, zero_mul, zero_mul]

/-- In an ambient field, an element of the field generated by the image
of a subalgebra is a ratio with nonzero denominator from that subalgebra. -/
private theorem ratio {B K : Type*} [CommRing B] [Algebra ℚ B] [Field K] [Algebra ℚ K]
    (A : Subalgebra ℚ B) (f : B →+* K) {T : Set K}
    (hT : T ⊆ (f.toRatAlgHom.comp A.val).range) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ T) :
    ∃ a s : A, s ≠ 0 ∧ x * f (s : B) = f (a : B) := by
  by_cases h : x = 0
  · have : Nontrivial B := f.domain_nontrivial
    exact ⟨0, 1, one_ne_zero, by simp [h]⟩
  have le := Algebra.adjoin_le hT
  obtain ⟨y, hy, z, hz, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have hne : z ≠ 0 := fun he => h (by rw [eq, he, div_zero])
  obtain ⟨a, rfl⟩ := le hy
  obtain ⟨s, rfl⟩ := le hz
  refine ⟨a, s, ?_, (eq_div_iff hne).mp eq⟩
  intro h0
  exact hne (by rw [h0, map_zero])

/-- Apply the uniform contraction theorem in the finite type ring B.
All evaluations are indexed by times in S. -/
private theorem descent {B K : Type*} [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] [Field K] [Algebra ℚ K]
    (S : Set ℕ) (u : ℕ → ℚ) (e : S → B →+* ℚ)
    (sep : ∀ z, (∀ j, e j z = 0) → z = 0)
    (f : B →+* K) (inj : Function.Injective f)
    (b c : ℕ → B) (hc : ∀ m (j : S), e j (c m) ≠ 0)
    (he : ∀ m (j : S), e j (c m) * u (j.val + m) = e j (b m))
    (t : ℕ) (v : Fin t → B) (hv : ∀ i (j : S), e j (v i) = u (j.val + i.val))
    (hgen : ∀ m, f (b m) / f (c m) ∈ IntermediateField.adjoin ℚ (Set.range (f ∘ v))) :
    ∃ P : MvPolynomial (Fin t) ℚ, P ∉ vanish (window u t) S ∧
      ∀ m ≥ t, ∀ n ∈ S, eval (window u t n) P ≠ 0 →
        ∃ N D : MvPolynomial (Fin m) ℚ, eval (window u m n) D ≠ 0 ∧
          ∀ j ∈ S, eval (window u m j) D * u (j + m) = eval (window u m j) N := by
  let ψ : MvPolynomial (Fin t) ℚ →ₐ[ℚ] B := aeval v
  let A := ψ.range
  have evalψ (j : S) (P : MvPolynomial (Fin t) ℚ) :
      e j (ψ P) = eval (window u t j) P := by
    have eq : (e j).toRatAlgHom.comp ψ = aeval (window u t j) := by
      ext i
      simp [ψ, hv, window]
    exact DFunLike.congr_fun eq P
  have hT : Set.range (f ∘ v) ⊆ (f.toRatAlgHom.comp A.val).range := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨v i, X i, aeval_X v i⟩, rfl⟩
  let : Algebra.FiniteType ℚ A :=
    Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have hinj : Function.Injective (algebraMap A B) := Subtype.val_injective
  obtain ⟨σ, hσ, core⟩ := lemmaA_core (k := ℚ) hinj
  obtain ⟨P, hP⟩ := σ.property
  change ψ P = (σ : B) at hP
  refine ⟨P, ?_, fun m hm n hn hne => ?_⟩
  · intro h
    apply hσ
    apply Subtype.ext
    apply sep
    intro j
    rw [← hP, evalψ]
    exact h j j.property
  let n' : S := ⟨n, hn⟩
  let q := RingHom.ker (e n')
  have : q.IsPrime := RingHom.ker_isPrime (e n')
  have hσq : algebraMap A B σ ∉ q := by
    change e n' (σ : B) ≠ 0
    rw [← hP, evalψ]
    exact hne
  obtain ⟨a, s, hs, eq⟩ := ratio A f hT (hgen m)
  have hfc : f (c m) ≠ 0 := fun h => hc m n' (by rw [inj (h.trans (map_zero f).symm), map_zero])
  have cross : (a : B) * c m = (s : B) * b m := by
    apply inj
    rw [map_mul, map_mul, ← eq, mul_right_comm, div_mul_cancel₀ _ hfc, mul_comm]
  obtain ⟨a', s', hs', eq'⟩ := core q hσq a s hs ⟨b m, c m, hc m n', cross⟩
  have cross' : (s' : B) * b m = (a' : B) * c m := by
    have eqB : (a : B) * (s' : B) = (s : B) * (a' : B) := congrArg Subtype.val eq'
    have hsB : (s : B) ≠ 0 := fun h => hs (Subtype.ext h)
    apply mul_left_cancel₀ hsB
    calc
      _ = (s' : B) * ((s : B) * b m) := mul_left_comm _ _ _
      _ = _ := by rw [← cross, ← mul_assoc, mul_comm (s' : B), eqB, mul_assoc]
  obtain ⟨N, hN⟩ := a'.property
  obtain ⟨D, hD⟩ := s'.property
  change ψ N = (a' : B) at hN
  change ψ D = (s' : B) at hD
  refine ⟨rename (Fin.castLE hm) N, rename (Fin.castLE hm) D, ?_, fun j hj => ?_⟩
  · rw [eval_prefix, ← evalψ n', hD]
    exact hs'
  · let j' : S := ⟨j, hj⟩
    rw [eval_prefix, eval_prefix, ← evalψ j', ← evalψ j', hD, hN]
    apply mul_right_cancel₀ (hc m j')
    rw [mul_assoc, mul_comm (u _), he, ← map_mul, ← map_mul, cross']

/-- Clearing a power of the inverted element reduces a zero test to
the original ring. This works for one embedding or a family of evaluations. -/
private theorem detect_zero {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (z : R) [IsLocalization.Away z B] (x : B)
    (h : ∀ a : R, ∀ n : ℕ, x * algebraMap R B z ^ n = algebraMap R B a → a = 0) :
    x = 0 := by
  obtain ⟨n, a, he⟩ := IsLocalization.Away.surj z x
  have ha := h a n he
  rw [ha, map_zero] at he
  exact (IsLocalization.Away.algebraMap_pow_isUnit (S := B) z n).mul_left_eq_zero.mp he

/-- Work in the fraction field first. Once the generating length has
been chosen, only that finite prefix of denominators needs to be inverted. -/
private theorem localize_prefix {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (S : Set ℕ) (u : ℕ → ℚ) (e : S → R →+* ℚ)
    (sep : ∀ a, (∀ j, e j a = 0) → a = 0)
    (b c : ℕ → R) (hc : ∀ m (j : S), e j (c m) ≠ 0)
    (he : ∀ m (j : S), e j (c m) * u (j.val + m) = e j (b m)) :
    ∃ (t : ℕ) (P : MvPolynomial (Fin t) ℚ), P ∉ vanish (window u t) S ∧
      ∀ m ≥ t, ∀ n ∈ S, eval (window u t n) P ≠ 0 →
        ∃ N D : MvPolynomial (Fin m) ℚ, eval (window u m n) D ≠ 0 ∧
          ∀ j ∈ S, eval (window u m j) D * u (j + m) = eval (window u m j) N := by
  let K := FractionRing R
  let g := algebraMap R K
  have gi : Function.Injective g := IsFractionRing.injective R K
  let φ : ℕ → K := fun m => g (b m) / g (c m)
  obtain ⟨t, ht⟩ := adjoin_stabilizes (fractionRing_fg (F := ℚ) (B := R)) φ
  let z := ∏ i : Fin t, c i
  have ez (j : S) : e j z ≠ 0 := by
    unfold z
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hc i j
  have hz : z ≠ 0 := by
    intro hz
    exact one_ne_zero (sep 1 fun j => False.elim (ez j (by rw [hz, map_zero])))
  let B := Localization.Away z
  let l := algebraMap R B
  let : IsDomain B := Localization.Away.isDomain hz
  let : Algebra.FiniteType ℚ B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℚ R) (inferInstance : Algebra.FiniteType R B)
  let ev : S → B →+* ℚ := fun j => IsLocalization.Away.lift z (isUnit_iff_ne_zero.mpr (ez j))
  have evl (j : S) (a : R) : ev j (l a) = e j a := IsLocalization.Away.lift_eq _ _ _
  have evsep (x : B) (hx : ∀ j, ev j x = 0) : x = 0 := by
    apply detect_zero z
    intro a n ha
    apply sep
    intro j
    rw [← evl, show l a = _ from ha.symm, map_mul, hx, zero_mul]
  have gz : IsUnit (g z) := isUnit_iff_ne_zero.mpr (fun h => hz (gi (h.trans (map_zero g).symm)))
  let f : B →+* K := IsLocalization.Away.lift z gz
  have fl (a : R) : f (l a) = g a := IsLocalization.Away.lift_eq _ _ _
  have fi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply detect_zero z
    intro a n ha
    apply gi
    rw [← fl, show l a = _ from ha.symm, map_mul, hx, zero_mul, map_zero]
  have unit (i : Fin t) : IsUnit (l (c i)) :=
    IsLocalization.Away.isUnit_of_dvd (x := z)
      (Finset.dvd_prod_of_mem (fun j : Fin t => c j) (Finset.mem_univ i))
  have solve (i : Fin t) : ∃ v, l (c i) * v = l (b i) := by
    obtain ⟨d, hd⟩ := (unit i).exists_right_inv
    exact ⟨d * l (b i), by rw [← mul_assoc, hd, one_mul]⟩
  choose v hv using solve
  have evv (i : Fin t) (j : S) : ev j (v i) = u (j.val + i.val) := by
    apply mul_left_cancel₀ (hc i j)
    rw [he, ← evl, ← evl, ← map_mul, hv]
  have fv (i : Fin t) : f (v i) = φ i := by
    have hi : g (c i) ≠ 0 := by rw [← fl]; exact ((unit i).map f).ne_zero
    apply (eq_div_iff hi).mpr
    rw [mul_comm, ← fl, ← fl, ← map_mul, hv]
  refine ⟨t, descent S u ev evsep f fi (l ∘ b) (l ∘ c) ?_ ?_ t v evv ?_⟩
  · intro m j
    simpa only [Function.comp_apply, evl] using hc m j
  · intro m j
    simpa only [Function.comp_apply, evl] using he m j
  · intro m
    simp only [Function.comp_apply, fl]
    apply IntermediateField.adjoin.mono ℚ _ _ _ (ht m)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, fv _⟩

/-- The orbit evaluations separate elements of the component coordinate ring
by the definition of its vanishing ideal. -/
private theorem component_relation (d : RatrecData k) (i0 : Fin k) (S : Set ℕ)
    (hp : (vanish d.x S).IsPrime) :
    ∃ (s : ℕ) (P : MvPolynomial (Fin s) ℚ),
      P ∉ vanish (window (fun j => d.x j i0) s) S ∧
      ∀ m ≥ s, ∀ n ∈ S, eval (window (fun j => d.x j i0) s n) P ≠ 0 →
        ∃ N D : MvPolynomial (Fin m) ℚ,
          eval (window (fun j => d.x j i0) m n) D ≠ 0 ∧
          ∀ j ∈ S, eval (window (fun j => d.x j i0) m j) D * d.x (j + m) i0 =
            eval (window (fun j => d.x j i0) m j) N := by
  let p := vanish d.x S
  let R := MvPolynomial (Fin k) ℚ ⧸ p
  let π := Ideal.Quotient.mk p
  let e : S → R →+* ℚ := fun j =>
    Ideal.Quotient.lift p (eval (d.x j)) fun _ h => h j j.property
  have sep (a : R) (ha : ∀ j, e j a = 0) : a = 0 := by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr fun j hj => ha ⟨j, hj⟩
  choose b c hc using iterate_rational d i0
  exact localize_prefix S (fun n => d.x n i0) e sep (π ∘ b) (π ∘ c)
    (fun m j => (hc m j).1) (fun m j => (hc m j).2)

end OrbitWindow

open OrbitWindow

/-- A single principal open meeting the orbit works at every sufficiently
large depth. The two prefix lengths can be chosen independently. -/
theorem lemmaA_orbit {k : ℕ} (d : RatrecData k) (hd : TailDense d.x) (i0 : Fin k) :
    ∃ (t : ℕ) (G : MvPolynomial (Fin k) ℚ), (∃ n, MvPolynomial.eval (d.x n) G ≠ 0) ∧
      ∀ m ≥ t, ∀ n, MvPolynomial.eval (d.x n) G ≠ 0 → Good (fun n => d.x n i0) m n := by
  obtain ⟨r, p, _, hr, _, prime, cover, dense, _, _, _, sep⟩ := components d hd
  let u := fun n => d.x n i0
  let O := fun a => {n | p a ≤ vanish d.x {n}}
  obtain ⟨i, t, stable⟩ := stable_component u O hr
  have hp : (vanish d.x (O i)).IsPrime := by
    rw [show vanish d.x (O i) = p i from dense i]
    exact prime i
  obtain ⟨E, he, kill⟩ := multiplier (fun a => vanish (window u t) (O a)) i
    (prime_window d i0 (O i) hp t)
  obtain ⟨s, P, hnz, localRel⟩ := component_relation d i0 (O i) hp
  obtain ⟨H, hH⟩ := clear_window d i0 E
  obtain ⟨F, hF⟩ := clear_window d i0 P
  obtain ⟨h, hh, inside⟩ := sep i
  have hG : h * H * F ∉ vanish d.x (O i) := by
    apply hp.mul_notMem
    · apply hp.mul_notMem
      · rwa [show vanish d.x (O i) = p i from dense i]
      · exact fun h0 => he fun j hj => (hH j).mp (h0 j hj)
    · exact fun h0 => hnz fun j hj => (hF j).mp (h0 j hj)
  refine ⟨max t s, h * H * F, ?_, fun m hm n hne => ?_⟩
  · by_contra! hall
    exact hG fun n _ => hall n
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hne
  obtain ⟨N, D, hD, rel⟩ := localRel m (le_of_max_le_right hm) n (inside n hne.1.1)
    (mt (hF n).mpr hne.2)
  exact extend_relation u O cover i (le_of_max_le_left hm) stable E (mt (hH n).mpr hne.1.2)
    kill N D hD rel

end Ratrec

#print axioms Ratrec.lemmaA_orbit
