import GridPartition
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.ZMod.Basic

/-!
# Building the odd grid one prime at a time

When multiplying k by p we scale the old encoding by p. The new digit ranges
modulo p with a step coprime to p divisible by every divisor of k prime to p.
We only need injectivity modulo the product.
-/

namespace GridParity
open Finset

structure Layout (v : ℕ) where
  I : Type
  [fi : Fintype I]
  [de : DecidableEq I]
  b : I → ℕ
  [positive : ∀ i, NeZero (b i)]
  step : I → ℕ
  code : Point b → ℕ
  total : ∏ i, (b i * 2 + 1) = v
  unique : ∀ x y, code x ≡ code y [MOD v] → x = y
  along : ∀ i x y, axis i x y → code x ≡ code y [MOD step i]
  avoid : ∀ (A : Finset I) (d : ℕ), (∀ i ∈ A, ¬ Nat.gcd d v ∣ step i) →
    (∏ i ∈ A, (b i * 2 + 1)) ∣ d

attribute [instance] Layout.fi Layout.de Layout.positive

namespace Layout
variable {k p : ℕ}

lemma stride (hp : p.Prime) (hk : k ≠ 0) :
    ∃ L, p.Coprime L ∧ ∀ d : ℕ, ¬ p ∣ d → Nat.gcd d (p*k) ∣ L := by
  let S := k.divisors.filter fun t => ¬ p ∣ t
  have hc : ∀ T : Finset ℕ, T ⊆ S → p.Coprime (∏ t ∈ T, t) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      intro h
      rw [prod_insert ha]
      exact Nat.Coprime.mul_right
        (hp.coprime_iff_not_dvd.mpr (mem_filter.mp (h (mem_insert_self _ _))).2)
        (ih (Subset.trans (subset_insert _ _) h))
  refine ⟨_, hc S (Subset.refl _), ?_⟩
  intro d hd
  have hn : ¬ p ∣ Nat.gcd d (p*k) := fun h => hd (h.trans (Nat.gcd_dvd_left _ _))
  have ht := (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left
    (Nat.gcd_dvd_right d (p*k))
  exact dvd_prod_of_mem (fun t => t) (show Nat.gcd d (p*k) ∈ S from
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ht,hk⟩,hn⟩)

lemma old_step (d : ℕ) : Nat.gcd d (p*k) ∣ p * Nat.gcd d k := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right _ _)

lemma extend_avoid (g : Layout k) {L : ℕ}
    (hL : ∀ d : ℕ, ¬ p ∣ d → Nat.gcd d (p*k) ∣ L)
    {a : ℕ} (ha : a * 2 + 1 = p)
    (A : Finset (Option g.I)) (d : ℕ)
    (h : ∀ i ∈ A, ¬ Nat.gcd d (p*k) ∣ i.elim L (fun j => p * g.step j)) :
    (∏ i ∈ A, (i.elim a g.b * 2 + 1)) ∣ d := by
  let T := univ.filter fun j => some j ∈ A
  have ht (j) : j ∈ T ↔ some j ∈ A := by simp [T]
  have he : (T.image some) = A.erase none := by
    ext i
    cases i <;> simp [ht]
  have hprod : (∏ i ∈ A.erase none, (i.elim a g.b * 2 + 1)) =
      ∏ i ∈ T, (g.b i * 2 + 1) := by
    rw [← he, prod_image (show Set.InjOn some (↑T : Set g.I) from fun _ _ _ _ => Option.some.inj)]
    rfl
  by_cases hn : none ∈ A
  · have hp : p ∣ d := by
      by_contra hd
      exact h none hn (hL d hd)
    obtain ⟨r, rfl⟩ := hp
    rw [← mul_prod_erase A _ hn, hprod, show (none : Option g.I).elim a g.b * 2 + 1 = p from ha]
    refine Nat.mul_dvd_mul_left p (g.avoid T r ?_)
    intro i hi hd
    apply h (some i) ((ht i).mp hi)
    rw [Nat.gcd_mul_left]
    exact Nat.mul_dvd_mul_left _ hd
  · rw [erase_eq_of_notMem hn] at hprod
    rw [hprod]
    exact g.avoid T d fun i hi hd =>
      h (some i) ((ht i).mp hi) ((old_step d).trans (Nat.mul_dvd_mul_left p hd))

lemma detect {a a' u u' L : ℕ} (hp : p.Prime) (hL : p.Coprime L)
    (ha : a < p) (ha' : a' < p)
    (h : a * L + p * u ≡ a' * L + p * u' [MOD p*k]) :
    a = a' ∧ u ≡ u' [MOD k] := by
  have hu : p*u ≡ p*u' [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have he := Nat.ModEq.cancel_right_of_coprime hL
    (hu.add_right_cancel (h.of_dvd (dvd_mul_right _ _)))
  have he' := he.eq_of_lt_of_lt ha ha'
  subst a'
  exact ⟨rfl, Nat.ModEq.mul_left_cancel' hp.ne_zero
    ((Nat.ModEq.refl _).add_left_cancel h)⟩


theorem extend (g : Layout k) (hk : k ≠ 0) (hp : p.Prime) (ho : Odd p) :
    Nonempty (Layout (p*k)) := by
  obtain ⟨L,hc,hL⟩ := stride hp hk
  obtain ⟨a,ha⟩ := ho
  have he : a * 2 + 1 = p := by omega
  have hpos := hp.two_le
  let b : Option g.I → ℕ := fun i => i.elim a g.b
  let hn (i : Option g.I) : NeZero (b i) := by
    cases i with
    | none => exact ⟨show a ≠ 0 by omega⟩
    | some i => exact g.positive i
  let e : Option (Fin a × Bool) ≃ Fin p :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_option, Fintype.card_prod, he])
  let tail (x : Point b) : Point g.b := fun i => x (some i)
  refine ⟨⟨Option g.I, b, (fun i => i.elim L (fun j => p * g.step j)),
    (fun x => (e (x none)).val * L + p * g.code (tail x)), ?_, ?_, ?_,
    extend_avoid g hL he⟩⟩
  · rw [Fintype.prod_option]
    exact congrArg₂ (· * ·) he g.total
  · intro x y h
    obtain ⟨h₁,h₂⟩ := detect hp hc (e (x none)).isLt (e (y none)).isLt h
    funext i
    cases i with
    | none => exact e.injective (Fin.ext h₁)
    | some i => exact congrFun (g.unique _ _ h₂) i
  · intro i x y h
    cases i with
    | none =>
      have ht : tail x = tail y := funext fun j => h (some j) (by simp)
      rw [ht]
      exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left L _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left L _)).symm).add_right _
    | some i =>
      have ht : axis i (tail x) (tail y) := fun j hj => h (some j) (by simp [hj])
      rw [h none (by simp)]
      exact ((g.along i _ _ ht).mul_left' p).add_left _

theorem exists_of_odd (v : ℕ) (h : Odd v) : Nonempty (Layout v) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases he : v = 1
    · subst v
      let b : Empty → ℕ := fun _ => 1
      refine ⟨⟨Empty, b, (fun _ => 1), (fun _ => 0), by simp,
        (fun _ _ _ => funext fun i => i.elim), (fun i => i.elim), ?_⟩⟩
      intro A d _
      have : A = ∅ := by ext i; exact i.elim
      simp [this]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨ho,hk⟩ := Nat.odd_mul.mp h
    have hk' : 0 < k := by obtain ⟨a,ha⟩ := hk; omega
    have hlt : k < p * k := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk'
    exact extend (ih k hlt hk).some hk'.ne' hp ho

end Layout
#print axioms Layout.exists_of_odd
end GridParity
