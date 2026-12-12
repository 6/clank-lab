import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Saturation

private theorem central_bound (m : Nat) :
    ((m.centralBinom : ℝ) / 2^(2*m))^2 * (m+1) ≤ 1 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have rec' : ((m : ℝ)+1) * ((m+1).centralBinom : ℝ) =
        2 * (2*(m : ℝ)+1) * (m.centralBinom : ℝ) := by exact_mod_cast hrec
    have ratio : (((m+1).centralBinom : ℝ) / 2^(2*(m+1))) =
        ((m.centralBinom : ℝ) / 2^(2*m)) * ((2*(m : ℝ)+1)/(2*(m+1))) := by
      rw [show 2*(m+1) = 2*m+2 by omega, pow_add]
      have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
      field_simp
      nlinarith [rec']
    rw [ratio, mul_pow]
    have hq : ((2*(m : ℝ)+1)/(2*(m+1)))^2 * ((m : ℝ)+2) ≤ (m : ℝ)+1 := by
      have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
      field_simp
      have hm' : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith
    push_cast
    rw [show (m : ℝ)+1+1 = (m : ℝ)+2 by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ih

/-- A point mass of a fair binomial distribution is at most 2/√s. -/
private theorem atom_bound (s k : Nat) (hs : 0 < s) :
    (s.choose k : ℝ) ≤ 2^s * (2 / Real.sqrt (s : ℝ)) := by
  have ev (m : Nat) (k : Nat) :
      ((2*m).choose k : ℝ) / 2^(2*m) ≤ 1 / Real.sqrt ((m : ℝ)+1) := by
    have hc : ((2*m).choose k : ℝ) ≤ m.centralBinom := by
      exact_mod_cast Nat.choose_le_centralBinom k m
    have hp : (0 : ℝ) < Real.sqrt ((m : ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    apply le_trans (div_le_div_of_nonneg_right hc (by positivity))
    apply (le_div_iff₀ hp).2
    have h := central_bound m
    have he := Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ)+1 by positivity)
    have hm : (0 : ℝ) ≤ (m.centralBinom : ℝ) / 2^(2*m) * Real.sqrt ((m : ℝ)+1) := by positivity
    have hsq : ((m.centralBinom : ℝ) / 2^(2*m) * Real.sqrt ((m : ℝ)+1)) ^ 2 ≤ 1 := by
      rwa [mul_pow, he]
    nlinarith
  let m := s / 2
  have parity : s = 2*m ∨ s = 2*m+1 := by omega
  have hsq : Real.sqrt (s : ℝ) ≤ 2 * Real.sqrt ((m : ℝ)+1) := by
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ (s : ℝ) by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ)+1 by positivity)
    have hh : (s : ℝ) ≤ 2 * (m : ℝ)+1 := by
      exact_mod_cast (show s ≤ 2*m+1 by omega)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith
  have hpos : (0 : ℝ) < Real.sqrt (s : ℝ) := by positivity
  have hmpos : (0 : ℝ) < Real.sqrt ((m : ℝ)+1) := by positivity
  have hy : (1 : ℝ) / Real.sqrt ((m : ℝ)+1) ≤ 2 / Real.sqrt (s : ℝ) := by
    apply (div_le_div_iff₀ hmpos hpos).mpr
    simpa using hsq
  suffices hh : (s.choose k : ℝ) / 2^s ≤ 1 / Real.sqrt ((m : ℝ)+1) by
    have := (div_le_iff₀ (show (0 : ℝ) < 2^s by positivity)).mp (hh.trans hy)
    simpa [mul_comm] using this
  rcases parity with h | h
  · rw [h]
    exact ev m k
  · rw [h]
    cases k with
    | zero =>
      have h := ev m 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at h ⊢
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ 2^(2*m) by positivity])).trans h
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      have h := add_le_add (ev m k) (ev m (k+1))
      rw [← add_div] at h
      rw [div_mul_eq_div_div]
      linarith

def heads {α : Type*} [Fintype α] (f : α → Bool) : Nat :=
  (univ.filter fun x => f x = true).card

private theorem card_heads_eq {α : Type*} [Fintype α] [DecidableEq α] (k : Nat) :
    ((univ : Finset (α → Bool)).filter fun f => heads f = k).card ≤
      (Fintype.card α).choose k := by
  classical
  rw [← card_univ (α := α), ← card_powersetCard]
  apply card_le_card_of_injOn (fun f => univ.filter fun x => f x = true)
  · intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hf).2⟩
  · intro f hf g hg heq
    funext x
    have h := congrArg (fun s : Finset α => x ∈ s) heq
    simp only [mem_filter, mem_univ, true_and] at h
    cases hfx : f x <;> cases hgx : g x <;> simp_all

private theorem near_heads {α : Type*} [Fintype α] [DecidableEq α] (base : Int) (B : Nat)
    (hα : 0 < Fintype.card α) :
    (((univ : Finset (α → Bool)).filter
      (fun f => |(heads f : Int) - base| ≤ B)).card : ℝ) ≤
      (2^(Fintype.card α)) * ((2*(B : ℝ)+1)*2 / Real.sqrt (Fintype.card α : ℝ)) := by
  classical
  let s := (univ : Finset (α → Bool)).filter (fun f => |(heads f : Int) - base| ≤ B)
  have hs : s.card = ∑ i ∈ Icc (base-B) (base+B), (s.filter fun f => (heads f : Int) = i).card := by
    apply card_eq_sum_card_fiberwise
    intro f hf
    have h := abs_le.mp (mem_filter.mp hf).2
    change (heads f : Int) ∈ Icc (base-B) (base+B)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  change (s.card : ℝ) ≤ _
  rw [hs, Nat.cast_sum]
  have hb (i : Int) : ((s.filter fun f => (heads f : Int) = i).card : ℝ) ≤
      (2^(Fintype.card α)) * (2 / Real.sqrt (Fintype.card α : ℝ)) := by
    by_cases hi : 0 ≤ i
    · have hsub : (s.filter fun f => (heads f : Int) = i) ⊆
          (univ : Finset (α → Bool)).filter (fun f => heads f = i.toNat) := by
        intro f hf
        have he := (mem_filter.mp hf).2
        simp only [mem_filter, mem_univ, true_and]
        omega
      apply le_trans (show ((s.filter fun f => (heads f : Int) = i).card : ℝ) ≤
        ((univ : Finset (α → Bool)).filter (fun f => heads f = i.toNat)).card
        from by exact_mod_cast card_le_card hsub)
      apply le_trans (show (((univ : Finset (α → Bool)).filter
        (fun f => heads f = i.toNat)).card : ℝ) ≤ (Fintype.card α).choose i.toNat
        from by exact_mod_cast card_heads_eq (α := α) i.toNat)
      exact atom_bound _ _ hα
    · have he : (s.filter fun f => (heads f : Int) = i) = ∅ := by
        ext f
        simp only [mem_filter, notMem_empty, iff_false]
        omega
      rw [he, card_empty, Nat.cast_zero]
      positivity
  apply le_trans (sum_le_sum fun i _ => hb i)
  rw [sum_const, nsmul_eq_mul]
  have he : (Icc (base-(B : Int)) (base+B)).card = 2*B+1 := by
    rw [Int.card_Icc]
    omega
  rw [he]
  push_cast
  ring_nf
  exact le_rfl

/-- Once the other coins are fixed, each coordinate uses its own finite block of coins. -/
private theorem card_independent_near {κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (β : κ → Type*) [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (base : (γ → Bool) → κ → Int) (B : Nat) (δ : ℝ) (_hδ : 0 ≤ δ)
    (hβ : ∀ c, 0 < Fintype.card (β c))
    (hb : ∀ c, (2*(B : ℝ)+1)*2 / Real.sqrt (Fintype.card (β c) : ℝ) ≤ δ) :
    (Fintype.card {p : (γ → Bool) × (∀ c, β c → Bool) //
      ∀ c, |(heads (p.2 c) : Int) - base p.1 c| ≤ B} : ℝ) ≤
      (Fintype.card ((γ → Bool) × (∀ c, β c → Bool)) : ℝ) * δ^(Fintype.card κ) := by
  classical
  let good (r : γ → Bool) (c : κ) := {f : β c → Bool // |(heads f : Int)-base r c| ≤ B}
  let e : {p : (γ → Bool) × (∀ c, β c → Bool) //
      ∀ c, |(heads (p.2 c) : Int)-base p.1 c| ≤ B} ≃ Σ r : γ → Bool, ∀ c, good r c :=
    { toFun := fun p => ⟨p.1.1, fun c => ⟨p.1.2 c, p.2 c⟩⟩
      invFun := fun p => ⟨(p.1, fun c => (p.2 c).1), fun c => (p.2 c).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  have hg (r : γ → Bool) (c : κ) :
      (Fintype.card (good r c) : ℝ) ≤ (Fintype.card (β c → Bool) : ℝ) * δ := by
    rw [Fintype.card_of_subtype (univ.filter fun f : β c → Bool =>
      |(heads f : Int)-base r c| ≤ B) (by simp), Fintype.card_fun,
      Fintype.card_bool, Nat.cast_pow]
    exact (near_heads (base r c) B (hβ c)).trans (mul_le_mul_of_nonneg_left (hb c) (by positivity))
  have hprod (r : γ → Bool) : (Fintype.card (∀ c, good r c) : ℝ) ≤
      (Fintype.card (∀ c, β c → Bool) : ℝ) * δ^(Fintype.card κ) := by
    rw [Fintype.card_pi, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
      ← card_univ (α := κ), ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun c _ => by positivity) (fun c _ => hg r c)
  apply (sum_le_sum fun r _ => hprod r).trans
  simp [sum_const, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_assoc]

/-- A finite set whose image under an injection satisfies the coordinate
restrictions obeys the same product bound. -/
theorem card_le_of_independent_near {α κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (β : κ → Type*) [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (base : (γ → Bool) → κ → Int) (B : Nat) (δ : ℝ) (hδ : 0 ≤ δ)
    (hβ : ∀ c, 0 < Fintype.card (β c))
    (hb : ∀ c, (2*(B : ℝ)+1)*2 / Real.sqrt (Fintype.card (β c) : ℝ) ≤ δ)
    (s : Finset α) (f : s → (γ → Bool) × (∀ c, β c → Bool))
    (hf : Function.Injective f)
    (hgood : ∀ x c, |(heads ((f x).2 c) : Int) - base (f x).1 c| ≤ B) :
    (s.card : ℝ) ≤ (Fintype.card ((γ → Bool) × (∀ c, β c → Bool)) : ℝ) *
      δ^(Fintype.card κ) := by
  let lift (x : s) : {p : (γ → Bool) × (∀ c, β c → Bool) //
      ∀ c, |(heads (p.2 c) : Int) - base p.1 c| ≤ B} := ⟨f x, hgood x⟩
  have hcard := Fintype.card_le_of_injective lift (fun _ _ eq => hf (congrArg Subtype.val eq))
  rw [Fintype.card_coe] at hcard
  exact (Nat.cast_le.mpr hcard).trans (card_independent_near β base B δ hδ hβ hb)

end Saturation
