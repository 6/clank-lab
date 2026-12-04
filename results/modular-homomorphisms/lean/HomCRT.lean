import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

/-! Prime-power oracle coordinates and their exact inverse for a fixed composite modulus. -/
namespace HomCRT

open scoped BigOperators

def pp (m p : ℕ) : ℕ := p ^ m.factorization p

private theorem pairwise (m : ℕ) : Set.Pairwise m.primeFactors
    (fun p q => (pp m p).Coprime (pp m q)) :=
  fun _ hp _ hq hne => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) hne

private theorem nonzero (m : ℕ) : ∀ p ∈ m.primeFactors, pp m p ≠ 0 :=
  fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private theorem prod_pp (m : ℕ) (hm : m ≠ 0) : ∏ p ∈ m.primeFactors, pp m p = m :=
  Nat.factorization_prod_pow_eq_self hm

theorem project_mod (m p x : ℕ) (hm : m ≠ 0) (hp : p ∈ m.primeFactors) :
    (x % m) % pp m p = x % pp m p := by
  have hd : pp m p ∣ m := by
    have hv := Finset.dvd_prod_of_mem (pp m) hp
    rwa [prod_pp m hm] at hv
  exact Nat.mod_mod_of_dvd x hd

def combine (m : ℕ) (r : ℕ → ℕ) : ℕ :=
  Nat.chineseRemainderOfFinset r (pp m) m.primeFactors (nonzero m) (pairwise m)

theorem combine_correct (m x : ℕ) (hm : m ≠ 0) (r : ℕ → ℕ)
    (h : ∀ p ∈ m.primeFactors, r p = x % pp m p) : combine m r = x % m := by
  let ps := m.primeFactors.toList
  have co : ps.Pairwise (fun p q => (pp m p).Coprime (pp m q)) :=
    List.Nodup.pairwise_of_forall_ne m.primeFactors.nodup_toList
      (fun p hp q hq hn => pairwise m (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hn)
  have hprod : (ps.map (pp m)).prod = m := by
    exact (show (ps.map (pp m)).prod = ∏ p ∈ m.primeFactors, pp m p by simp [ps]).trans (prod_pp m hm)
  have he : combine m r ≡ x [MOD (ps.map (pp m)).prod] := by
    apply (Nat.modEq_list_prod_iff' co).2
    intro p hp
    have hp' : p ∈ m.primeFactors := Finset.mem_toList.mp hp
    have hz := (Nat.chineseRemainderOfFinset r (pp m) m.primeFactors
      (nonzero m) (pairwise m)).property p hp'
    exact hz.trans ((h p hp') ▸ Nat.mod_modEq _ _)
  have hlt : combine m r < m := by
    calc combine m r < ∏ p ∈ m.primeFactors, pp m p :=
           Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
         _ = m := prod_pp m hm
  rw [hprod] at he
  exact (Nat.mod_eq_of_lt hlt).symm.trans he

end HomCRT

#print axioms HomCRT.project_mod
#print axioms HomCRT.combine_correct
