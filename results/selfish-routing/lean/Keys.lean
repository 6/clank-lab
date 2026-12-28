import Margins
import SwapScore

/-! Stage endpoints may have different block sizes. Using the global
index in the key adds the same constant throughout a block. -/
namespace Traffic.V2.Keys
noncomputable section
open Finset SwapScore Margins

abbrev Label (m : ℕ) := Fin m × ℕ
variable {m : ℕ} (E : Finset (Label m)) (D k : ℕ) (y : Label m → ℝ) (v : ℝ)

def key (x : Label m) : ℕ ×ₗ ℝ ×ₗ Fin m ×ₗ ℕ :=
  toLex (block D k x.1, toLex (y x + v * x.1.val, toLex x))

lemma key_inj : Function.Injective (key D k y v) := by
  intro a b hab
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hab
  exact hab.2.2

abbrev order : LinearOrder (Label m) := LinearOrder.lift' _ (key_inj D k y v)

def steps : List (Label m) :=
  letI : LinearOrder (Label m) := order D k y v
  E.sort (order D k y v).le

lemma nodup : (steps E D k y v).Nodup := by
  let : LinearOrder (Label m) := order D k y v
  exact sort_nodup E (order D k y v).le

lemma perm : (steps E D k y v).Perm E.toList := by
  let : LinearOrder (Label m) := order D k y v
  exact sort_perm_toList E (order D k y v).le

@[simp] lemma listed : (steps E D k y v).toFinset = E := by
  ext a
  rw [List.mem_toFinset, (perm E D k y v).mem_iff, mem_toList]

lemma ordered :
    (steps E D k y v).Pairwise (fun a b => key D k y v a < key D k y v b) := by
  have h : (steps E D k y v).Pairwise (fun a b => key D k y v a ≤ key D k y v b) := by
    let : LinearOrder (Label m) := order D k y v
    exact pairwise_sort E (order D k y v).le
  exact (h.and (nodup E D k y v)).imp fun h => lt_of_le_of_ne h.1
    (fun he => h.2 (key_inj D k y v he))

lemma before {x z : Label m} :
    key D k y v x < key D k y v z ↔
      block D k x.1 < block D k z.1 ∨
      block D k x.1 = block D k z.1 ∧
      (y x + v * x.1.val < y z + v * z.1.val ∨
      y x + v * x.1.val = y z + v * z.1.val ∧ toLex x < toLex z) := by
  rw [key, key, Prod.Lex.lt_iff]
  exact or_congr Iff.rfl (and_congr Iff.rfl Prod.Lex.lt_iff)

variable {k v} {l : ℕ} {w : ℝ}

lemma preserve (div : l ∣ k) (speed : v ≤ w)
    {x z : Label m} (h : key D k y v x < key D k y v z) (hi : x.1 ≤ z.1) :
    key D l y w x < key D l y w z := by
  rw [before]
  have hb : block D l x.1 ≤ block D l z.1 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hi _)
  rcases hb.eq_or_lt with h'|h'
  · right
    refine ⟨h',?_⟩
    have he : block D k x.1 = block D k z.1 := by
      obtain ⟨r,rfl⟩ := div
      unfold block at *
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h']
    have hv : (x.1.val : ℝ) ≤ z.1.val := by exact_mod_cast hi
    have hu := mul_nonneg (sub_nonneg.mpr speed) (sub_nonneg.mpr hv)
    rcases (before _ _ _ _).mp h with hn|⟨_,hn|⟨hn,ht⟩⟩
    · exact (hn.ne he).elim
    · left; linarith
    · rcases (show y x + w * x.1.val ≤ y z + w * z.1.val by linarith).lt_or_eq with h₁|h₁
      · exact Or.inl h₁
      · exact Or.inr ⟨h₁,ht⟩
  · exact Or.inl h'

/-- This covers both a speed increment and a stable split into halves. -/
theorem sorts (div : l ∣ k) (speed : v ≤ w) :
    Sorts ((steps E D k y v).map Prod.fst) ((steps E D l y w).map Prod.fst) := by
  refine sorts_of_key Prod.fst (key D l y w) (· < ·)
    ((perm E D k y v).trans (perm E D l y w).symm) ?_ (ordered E D l y w)
  exact (ordered E D k y v).imp fun h hi => not_lt_of_ge (preserve D y div speed h hi).le

end
end Traffic.V2.Keys

#print axioms Traffic.V2.Keys.listed
#print axioms Traffic.V2.Keys.ordered
#print axioms Traffic.V2.Keys.sorts

namespace Traffic.V2.Keys
noncomputable section
open Finset SwapScore Margins

variable {g : Grid} (E : Finset (Label g.m)) (D : ℕ) (y : Label g.m → ℝ)
  {Y : Prices g.m} {p : Profile g.m} {τ ν : ℝ}

def path (k : ℕ) (v : ℝ) := (steps E D k y v).map Prod.fst

lemma final_order (hs : ∀ a ∈ E, D ≤ a.1.val) (v : ℝ) :
    (path E D y 1 v).Pairwise (· ≤ ·) := by
  rw [path, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (ordered E D 1 y v)
  intro a b ha hb h
  have h₁ := hs a ((mem_toList.mp ((perm E D 1 y v).mem_iff.mp ha)))
  have h₂ := hs b ((mem_toList.mp ((perm E D 1 y v).mem_iff.mp hb)))
  rw [before] at h
  simp only [block, Nat.div_one] at h
  change a.1.val ≤ b.1.val
  omega

def value (Y : Prices g.m) (τ : ℝ) (p : Profile g.m) (ν : ℝ) (k j : ℕ) :=
  score Y τ p (path E D y k (j * ν))

theorem gains (ht : Tests g Y) (hτ : 0 < τ) (hν : 0 ≤ ν)
    {k l : ℕ} (hd : l ∣ k) {a b : ℕ} (hab : a ≤ b)
    (hs : Legal g τ p (path E D y k (a * ν))) :
    Legal g τ p (path E D y l (b * ν)) ∧
    value E D y Y τ p ν k a ≤ value E D y Y τ p ν l b := by
  have hv := mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ b by exact_mod_cast hab) hν
  obtain ⟨h,_,h'⟩ := (sorts E D y hd hv).budget ht hτ hs
  exact ⟨h,h'⟩

def gain (Y : Prices g.m) (τ : ℝ) (p : Profile g.m) (ν : ℝ) (k j : ℕ) :=
  value E D y Y τ p ν k (j+1) - value E D y Y τ p ν k j

/-- Dropping all the nonnegative changes at block splits. The mesh
indexes at a stage are L i, ..., L i + L i - 1. -/
theorem budget (ht : Tests g Y) (hτ : 0 < τ) (hν : 0 ≤ ν)
    (K L : ℕ → ℕ) (n : ℕ) (hd : ∀ i < n, K (i+1) ∣ K i)
    (hl : ∀ i < n, L (i+1) = L i + L i)
    (hs : Legal g τ p (path E D y (K 0) (L 0 * ν))) :
    (∑ i ∈ range n, ∑ j ∈ range (L i), gain E D y Y τ p ν (K i) (L i + j)) ≤
      value E D y Y τ p ν (K n) (L n) - value E D y Y τ p ν (K 0) (L 0) := by
  have ok (i : ℕ) (hi : i ≤ n) :
      Legal g τ p (path E D y (K i) (L i * ν)) := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      have h : i < n := hi
      exact (gains E D y ht hτ hν (hd i h) ((hl i h) ▸ Nat.le_add_right _ _ :
        L i ≤ L (i+1)) (ih h.le)).1
  let f := value E D y Y τ p ν
  refine le_trans ?_ (sum_range_sub (fun i => f (K i) (L i)) n).le
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have h := (gains E D y ht hτ hν (hd i hi') (a := L i + L i) (b := L i + L i)
    le_rfl (gains E D y ht hτ hν (dvd_refl (K i)) (Nat.le_add_right (L i) (L i))
      (ok i hi'.le)).1).2
  rw [hl i hi']
  refine le_trans ?_ (sub_le_sub h le_rfl)
  simpa only [gain, Nat.add_succ, Nat.add_zero, f] using
    (sum_range_sub (fun j => f (K i) (L i + j)) (L i)).le

end
end Traffic.V2.Keys

#print axioms Traffic.V2.Keys.final_order
#print axioms Traffic.V2.Keys.gains
#print axioms Traffic.V2.Keys.budget
