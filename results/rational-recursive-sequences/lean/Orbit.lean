import Defs

/-!
# Orbit ideals of a rational recurrence

All vanishing ideals are taken on sets of times. Clearing denominators on the
orbit preserves zero tests, both for runs of zeros and for images of components.
-/

namespace Ratrec

open MvPolynomial

/-- Clear denominators using a power of the product of all coordinate denominators. -/
theorem pullback_poly {k : ℕ} (d : RatrecData k) (p : MvPolynomial (Fin k) ℚ) :
    ∃ (p' : MvPolynomial (Fin k) ℚ) (e : ℕ), ∀ y : Fin k → ℚ,
      (∀ i, MvPolynomial.eval y (d.Q i) ≠ 0) →
      MvPolynomial.eval y p' = (∏ i, MvPolynomial.eval y (d.Q i)) ^ e *
        MvPolynomial.eval (fun i => MvPolynomial.eval y (d.P i) / MvPolynomial.eval y (d.Q i)) p := by
  let D := ∏ i, d.Q i
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨C a, 0, fun y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, e, ha⟩ := hp
    obtain ⟨b, f, hb⟩ := hq
    refine ⟨a * D ^ f + b * D ^ e, e + f, fun y hy => ?_⟩
    simp only [D, map_add, map_mul, map_pow, map_prod, ha y hy, hb y hy, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, e, ha⟩ := hp
    refine ⟨a * d.P i * ∏ j ∈ Finset.univ.erase i, d.Q j, e + 1, fun y hy => ?_⟩
    rw [map_mul, map_mul, ha y hy, map_prod, pow_succ, map_mul, eval_X]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => eval y (d.Q j))
      (Finset.mem_univ i)]
    field_simp [hy i]

variable {k : ℕ}

private lemma pullback_zero (d : RatrecData k) (p : MvPolynomial (Fin k) ℚ) :
    ∃ q : MvPolynomial (Fin k) ℚ, ∀ n, eval (d.x n) q = 0 ↔ eval (d.x (n + 1)) p = 0 := by
  obtain ⟨q, e, hq⟩ := pullback_poly d p
  refine ⟨q, fun n => ?_⟩
  have hn : (∏ i, eval (d.x n) (d.Q i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => d.hQ n i
  rw [hq _ (d.hQ n), ← funext (d.hx n), mul_eq_zero, or_iff_right (pow_ne_zero e hn)]

private lemma stable_vanish (x : ℕ → Fin k → ℚ) (S : ℕ → Set ℕ) (hS : Antitone S) :
    ∃ N, ∀ m ≥ N, vanish x (S m) = vanish x (S N) := by
  let K : ℕ →o Ideal (MvPolynomial (Fin k) ℚ) :=
    ⟨fun n => vanish x (S n), fun _ _ h _ hp n hn => hp n (hS h hn)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  exact ⟨N, fun m hm => (hN m hm).symm⟩

private lemma vanish_shift (d : RatrecData k) (N m : ℕ) :
    vanish (d.shift N).x {n | m ≤ n} = vanish d.x {n | m + N ≤ n} := by
  ext p
  rw [mem_vanish, mem_vanish]
  constructor
  · intro hp n hn
    change m + N ≤ n at hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_right_comm]
    exact hp (m + j) (Nat.le_add_right _ _)
  · exact fun hp n hn => hp (n + N) (Nat.add_le_add_right hn N)

theorem exists_tailDense {k : ℕ} (d : RatrecData k) : ∃ N0, TailDense (d.shift N0).x := by
  obtain ⟨N, hN⟩ := stable_vanish d.x (fun m => {n | m ≤ n})
    (fun _ _ h _ hn => le_trans h hn)
  refine ⟨N, fun m => ?_⟩
  have hu : (Set.univ : Set ℕ) = {n | 0 ≤ n} := by ext; simp
  rw [hu, vanish_shift, vanish_shift, zero_add]
  exact hN _ (Nat.le_add_left _ _)

/-- Lemma C. A stable run ideal propagates forward at every point of the orbit. -/
theorem runs_bounded_alg {k : ℕ} (d : RatrecData k) (hd : TailDense d.x)
    (G : MvPolynomial (Fin k) ℚ) (hG : ∃ n, MvPolynomial.eval (d.x n) G ≠ 0) :
    ∃ L0, ∀ n, ∃ j ≤ L0, MvPolynomial.eval (d.x (n + j)) G ≠ 0 := by
  let S := fun L : ℕ => {n : ℕ | ∀ j ≤ L, eval (d.x (n + j)) G = 0}
  obtain ⟨L, hL⟩ := stable_vanish d.x S (fun _ _ h _ hn j hj => hn j (hj.trans h))
  have step : ∀ n, vanish d.x (S L) ≤ vanish d.x {n} →
      vanish d.x (S L) ≤ vanish d.x {n + 1} := by
    intro n hn p hp
    obtain ⟨q, hq⟩ := pullback_zero d p
    have hmem : q ∈ vanish d.x (S (L + 1)) := by
      intro m hm
      apply (hq m).mpr
      apply hp (m + 1)
      intro j hj
      rw [Nat.add_right_comm]
      exact hm (j + 1) (Nat.succ_le_succ hj)
    rw [hL _ (Nat.le_succ L)] at hmem
    rintro _ rfl
    exact (hq n).mp (hn hmem n rfl)
  refine ⟨L, fun n => ?_⟩
  by_contra! hn
  have ht : vanish d.x (S L) ≤ vanish d.x {m | n ≤ m} := by
    intro p hp m hm
    change n ≤ m at hm
    have hi : vanish d.x (S L) ≤ vanish d.x {m} := by
      induction hm with
      | refl => exact fun _ h _ he => by cases he; exact h n hn
      | step _ ih => exact step _ ih
    exact hi hp m rfl
  rw [hd n] at ht
  obtain ⟨m, hm⟩ := hG
  exact hm (ht (show G ∈ vanish d.x (S L) from fun _ h => h 0 (Nat.zero_le _)) m trivial)

/-- Primality is preserved on shifting a set of times forward one step. -/
private lemma prime_succ (d : RatrecData k) (S : Set ℕ) (hS : (vanish d.x S).IsPrime) :
    (vanish d.x ((· + 1) '' S)).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).mpr ?_, ?_⟩
  · intro h
    apply hS.one_notMem
    intro n hn
    simpa using h (n + 1) ⟨n, hn, rfl⟩
  · intro a b hab
    obtain ⟨a', ha⟩ := pullback_zero d a
    obtain ⟨b', hb⟩ := pullback_zero d b
    have h : a' * b' ∈ vanish d.x S := by
      intro n hn
      rw [map_mul, mul_eq_zero, ha, hb, ← mul_eq_zero, ← map_mul]
      exact hab (n + 1) ⟨n, hn, rfl⟩
    rcases hS.mem_or_mem h with h | h
    · left
      rintro _ ⟨n, hn, rfl⟩
      exact (ha n).mp (h n hn)
    · right
      rintro _ ⟨n, hn, rfl⟩
      exact (hb n).mp (h n hn)

/-- Enumerate the minimal primes. Every evaluation kernel contains one of them. -/
private lemma minimal_cover (x : ℕ → Fin k → ℚ) :
    ∃ (r : ℕ) (p : Fin r → Ideal (MvPolynomial (Fin k) ℚ)),
      Function.Injective p ∧ (∀ i, (vanish x Set.univ).IsMinimalPrime (p i)) ∧
      ∀ n, ∃ i, p i ≤ vanish x {n} := by
  let I := vanish x Set.univ
  let := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  let e := (Fintype.equivFin I.minimalPrimes).symm
  refine ⟨_, fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => (e i).property, fun n => ?_⟩
  have := RingHom.ker_isPrime (eval (x n))
  have hle : I ≤ RingHom.ker (eval (x n)) := fun _ hp => hp n trivial
  obtain ⟨q, hq, hqn⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨e.symm ⟨q, hq⟩, ?_⟩
  simp only [e.apply_symm_apply]
  intro a ha m hm
  obtain rfl : m = n := hm
  exact hqn ha

/-- An element of all other minimal primes, outside the chosen one. -/
private lemma separator {R : Type*} [CommRing R] {I : Ideal R} {r : ℕ}
    (p : Fin r → Ideal R) (hinj : Function.Injective p)
    (hmin : ∀ i, I.IsMinimalPrime (p i)) (i : Fin r) :
    ∃ h : R, h ∉ p i ∧ ∀ j, j ≠ i → h ∈ p j := by
  let s := Finset.univ.erase i
  have hne : ¬s.inf p ≤ p i := by
    intro h
    obtain ⟨j, hj, hji⟩ := (hmin i).isPrime.inf_le'.mp h
    exact (Finset.mem_erase.mp hj).1 (hinj (le_antisymm hji ((hmin i).2 (hmin j).1 hji)))
  obtain ⟨a, ha, hai⟩ := Set.not_subset.mp
    (show ¬(↑(s.inf p) : Set R) ⊆ (p i : Set R) from hne)
  exact ⟨a, hai, fun j hj => (Finset.inf_le (f := p) (show j ∈ s by simp [s, hj])) ha⟩

/-- A finite family of primes over I whose intersection is I and whose size
equals the number of minimal primes must list those primes in some order. -/
private lemma match_primes {R : Type*} [CommRing R] {I : Ideal R} {r : ℕ}
    (p f : Fin r → Ideal R) (hinj : Function.Injective p)
    (hmin : ∀ i, I.IsMinimalPrime (p i)) (hf : ∀ i, (f i).IsPrime)
    (hle : ∀ i, I ≤ f i) (hint : Finset.univ.inf f ≤ I) :
    ∃ τ : Equiv.Perm (Fin r), ∀ i, f i = p (τ i) := by
  have hex : ∀ j, ∃ i, f i = p j := by
    intro j
    obtain ⟨i, _, hi⟩ := (hmin j).isPrime.inf_le'.mp (hint.trans (hmin j).le)
    exact ⟨i, le_antisymm hi ((hmin j).2 ⟨hf i, hle i⟩ hi)⟩
  choose g hg using hex
  have hginj : Function.Injective g := by
    intro i j h
    apply hinj
    rw [← hg i, ← hg j, h]
  let σ := Equiv.ofBijective g ⟨hginj, Finite.surjective_of_injective hginj⟩
  refine ⟨σ.symm, fun i => ?_⟩
  have h : f (σ (σ.symm i)) = p (σ.symm i) := hg _
  rwa [σ.apply_symm_apply] at h

/-- The orbit components form a single cycle under the shift. -/
theorem components {k : ℕ} (d : RatrecData k) (hd : TailDense d.x) :
    ∃ (r : ℕ) (p : Fin r → Ideal (MvPolynomial (Fin k) ℚ)) (τ : Equiv.Perm (Fin r)),
      0 < r ∧ Function.Injective p ∧ (∀ i, (p i).IsPrime) ∧
      (∀ n, ∃ i, n ∈ {n | p i ≤ vanish d.x {n}}) ∧
      (∀ i, vanish d.x {n | p i ≤ vanish d.x {n}} = p i) ∧
      (∀ i, ∀ n, p i ≤ vanish d.x {n} → p (τ i) ≤ vanish d.x {n + 1}) ∧
      (∀ i, vanish d.x ((· + 1) '' {n | p i ≤ vanish d.x {n}}) = p (τ i)) ∧
      (∀ i j, ∃ e : ℕ, (τ ^ e) i = j) ∧
      (∀ i, ∃ h : MvPolynomial (Fin k) ℚ, h ∉ p i ∧
        ∀ n, MvPolynomial.eval (d.x n) h ≠ 0 → p i ≤ vanish d.x {n}) := by
  obtain ⟨r, p, hinj, hmin, cover⟩ := minimal_cover d.x
  let O := fun i => {n | p i ≤ vanish d.x {n}}
  choose h hout hother using separator p hinj hmin
  -- Nonvanishing of h i forces *every* component containing this point to be i.
  have unique : ∀ i n, eval (d.x n) (h i) ≠ 0 → ∀ j, n ∈ O j → j = i := by
    intro i n hn j hj
    by_contra hji
    exact hn (hj (hother i j hji) n rfl)
  have sep : ∀ i n, eval (d.x n) (h i) ≠ 0 → n ∈ O i := by
    intro i n hn
    obtain ⟨j, hj⟩ := cover n
    rwa [← unique i n hn j hj]
  -- Multiplication by the separator extends a vanishing relation to the whole orbit.
  have dense : ∀ i, vanish d.x (O i) = p i := by
    intro i
    refine le_antisymm ?_ (fun _ ha n hn => hn ha n rfl)
    intro a ha
    have ham : a * h i ∈ vanish d.x Set.univ := by
      intro n _
      rw [map_mul, mul_eq_zero]
      exact or_iff_not_imp_right.mpr fun hn => ha n (sep i n hn)
    exact ((hmin i).isPrime.mem_or_mem ((hmin i).le ham)).resolve_right (hout i)
  let f := fun i => vanish d.x ((· + 1) '' O i)
  have hf : ∀ i, (f i).IsPrime := by
    intro i
    apply prime_succ
    rw [dense]
    exact (hmin i).isPrime
  -- Every point after time zero occurs in at least one shifted component.
  have hint : Finset.univ.inf f ≤ vanish d.x Set.univ := by
    rw [← hd 1]
    intro a ha n hn
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ n =>
      obtain ⟨i, hi⟩ := cover n
      have hai : a ∈ f i := Finset.inf_le (f := f) (Finset.mem_univ i) ha
      exact hai (n + 1) ⟨n, hi, rfl⟩
  obtain ⟨τ, hτ⟩ := match_primes p f hinj hmin hf (fun _ _ ha n _ => ha n trivial) hint
  have step : ∀ i n, n ∈ O i → n + 1 ∈ O (τ i) := by
    intro i n hn
    change p (τ i) ≤ vanish d.x {n + 1}
    rw [← hτ]
    intro a ha
    rintro _ rfl
    exact ha (n + 1) ⟨n, hn, rfl⟩
  obtain ⟨i₀, _⟩ := cover 0
  refine ⟨r, p, τ, Nat.zero_lt_of_lt i₀.isLt, hinj, fun i => (hmin i).isPrime,
    cover, dense, step, hτ, ?_, fun i => ⟨h i, hout i, sep i⟩⟩
  -- Every tail visits a point belonging only to the specified component.
  have visit : ∀ i N, ∃ n ≥ N, eval (d.x n) (h i) ≠ 0 := by
    intro i N
    by_contra! hzero
    apply hout i
    apply (hmin i).le
    rw [← hd N]
    exact hzero
  intro i j
  obtain ⟨n, _, hn⟩ := visit i 0
  obtain ⟨m, hm, hmj⟩ := visit j n
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨e, unique j (n + e) hmj _ ?_⟩
  clear hm hmj
  induction e with
  | zero => simpa using sep i n hn
  | succ e ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Nat.add_succ]
    exact step _ _ ih

end Ratrec

#print axioms Ratrec.pullback_poly
#print axioms Ratrec.exists_tailDense
#print axioms Ratrec.runs_bounded_alg
#print axioms Ratrec.components
