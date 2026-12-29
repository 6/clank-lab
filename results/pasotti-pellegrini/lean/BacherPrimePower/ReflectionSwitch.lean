import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Reflection Switching: Bacher's Conjecture for ALL Odd `v` and Pasotti–Pellegrini Conjecture 1.4 for Prime Powers & Divisibility Chains

Attribution:
- Switching principle adapted from J. Hou, C. Hu, and H. Wang,
  *A Proof of the Kézdy–Snevily Conjecture* (`arXiv:2612.18393`, December 11, 2026, Lemma 3.1),
  which handles directed partial permutations.

Main public theorems:
1. `reflection_switch` (**Lemma 1**): Reflection switching of any partial matching on `ZMod (2*n+1)`.
2. `insertion_three_holes` (**Lemma 2**): Inserting any length `d ≠ 0` into a 3-hole partial matching
   whose holes `{u, w, x}` satisfy `gcd(d.val, v) ∣ (x - u).val`.
3. `bacher_all_odd` & `pasotti_pellegrini_units_all_odd` (**Theorem A — Bacher's Conjecture /
   Karasev–Petrov Conjecture 1 for ALL odd `v = 2*n+1`**).
4. `exchange_unit` (**Corollary — unit exchange**): Replacing any edge length in a near `1`-factor
   by any unit mod `v`.
5. `pasotti_pellegrini_divisibility_chain` (**Theorem B+ — Chain-of-Divisors Theorem**): Full
   Pasotti–Pellegrini Conjecture 1.4 for every odd `v = 2*n+1` and every admissible multiset `L`
   whose gcds `{gcd(L j, v)}` are totally ordered by divisibility.
6. `pasotti_pellegrini_prime_power` (**Theorem B**): Full Conjecture 1.4 for ALL odd prime powers `v = p^r`.
7. `pasotti_pellegrini_single_divisor` (**Theorem C**): Full Conjecture 1.4 whenever every entry has
   `gcd(L j, v) ∈ {1, g}` for a single divisor `g ∣ v`.
-/

namespace BacherPrimePower

open Finset

/-! ### Section 1: Partial Matchings (Involutions on `ZMod v`) and Doubled Edge-Length Multisets -/

/-- Cyclic edge-length `min((x - y).val, (y - x).val)` in `ZMod v`. -/
def zmodDist (v : ℕ) (x y : ZMod v) : ℕ :=
  min (x - y).val (y - x).val

lemma zmodDist_comm (v : ℕ) (x y : ZMod v) : zmodDist v x y = zmodDist v y x :=
  min_comm _ _

lemma zmodDist_reflect (v : ℕ) (c x y : ZMod v) :
    zmodDist v (c - x) (c - y) = zmodDist v x y := by
  unfold zmodDist
  have h1 : (c - x) - (c - y) = y - x := by ring
  have h2 : (c - y) - (c - x) = x - y := by ring
  rw [h1, h2, min_comm]

lemma zmodDist_add_right (v : ℕ) (t x y : ZMod v) :
    zmodDist v (x + t) (y + t) = zmodDist v x y := by
  unfold zmodDist
  have h1 : (x + t) - (y + t) = x - y := by ring
  have h2 : (y + t) - (x + t) = y - x := by ring
  rw [h1, h2]

lemma zmodDist_eq_of_sub {n d : ℕ} (hd : d ≤ n) {x y : ZMod (2 * n + 1)}
    (h : x - y = (d : ZMod (2 * n + 1)) ∨ y - x = (d : ZMod (2 * n + 1))) :
    zmodDist (2 * n + 1) x y = d := by
  have hsub : ∀ a b : ZMod (2 * n + 1), a - b = (d : ZMod (2 * n + 1)) →
      zmodDist (2 * n + 1) a b = d := fun a b hab => by
    have hba : b - a = -(d : ZMod (2 * n + 1)) := by rw [← neg_sub, hab]
    have hv1 : (a - b).val = d := by
      rw [hab, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv2 : d ≤ (b - a).val := by
      by_cases hd0 : d = 0
      · omega
      · rw [hba]
        have hlt : 2 * n + 1 - d < 2 * n + 1 := by omega
        have hneg : -(d : ZMod (2 * n + 1)) = ((2 * n + 1 - d : ℕ) : ZMod (2 * n + 1)) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        omega
    unfold zmodDist
    rw [hv1]
    exact min_eq_left hv2
  rcases h with h1 | h2
  · exact hsub x y h1
  · rw [zmodDist_comm]; exact hsub y x h2

lemma eq_sub_or_sub_of_zmodDist {n d : ℕ} {x y : ZMod (2 * n + 1)}
    (h : zmodDist (2 * n + 1) x y = d) :
    x - y = (d : ZMod (2 * n + 1)) ∨ y - x = (d : ZMod (2 * n + 1)) := by
  unfold zmodDist at h
  rcases min_cases (x - y).val (y - x).val with ⟨hm, _⟩ | ⟨hm, _⟩
  · left; rw [hm] at h; rw [← h, ZMod.natCast_zmod_val]
  · right; rw [hm] at h; rw [← h, ZMod.natCast_zmod_val]

/-- The reflection involution `x ↦ c - x` on `ZMod v`. -/
def reflectPerm (v : ℕ) (c : ZMod v) : Equiv.Perm (ZMod v) where
  toFun x := c - x
  invFun x := c - x
  left_inv x := sub_sub_cancel c x
  right_inv x := sub_sub_cancel c x

@[simp] lemma reflectPerm_apply (v : ℕ) (c x : ZMod v) : reflectPerm v c x = c - x := rfl

lemma reflectPerm_mul_self (v : ℕ) (c : ZMod v) : reflectPerm v c * reflectPerm v c = 1 := by
  ext x; simp

/-- Unique fixed point `f = (n + 1) * c` of `reflectPerm (2 * n + 1) c`. -/
lemma reflectPerm_fixedPoint_unique (n : ℕ) (c : ZMod (2 * n + 1)) :
    let f : ZMod (2 * n + 1) := ((n + 1 : ℕ) : ZMod (2 * n + 1)) * c
    reflectPerm (2 * n + 1) c f = f ∧ ∀ x, reflectPerm (2 * n + 1) c x = x → x = f := by
  have h2 : (2 : ZMod (2 * n + 1)) * ((n + 1 : ℕ) : ZMod (2 * n + 1)) = 1 := by
    have hcast : ((2 * (n + 1) : ℕ) : ZMod (2 * n + 1)) = 1 := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simpa [Nat.cast_mul] using hcast
  dsimp only
  set f : ZMod (2 * n + 1) := ((n + 1 : ℕ) : ZMod (2 * n + 1)) * c
  have h2f : (2 : ZMod (2 * n + 1)) * f = c := by
    simp only [f, ← mul_assoc, h2, one_mul]
  constructor
  · simp only [reflectPerm_apply]
    calc c - f = (2 : ZMod (2 * n + 1)) * f - f := by rw [h2f]
      _ = f := by ring
  · intro x hx
    simp only [reflectPerm_apply] at hx
    have h2x : (2 : ZMod (2 * n + 1)) * x = c := by
      calc (2 : ZMod (2 * n + 1)) * x = x + x := by ring
        _ = (c - x) + x := by rw [hx]
        _ = c := sub_add_cancel c x
    calc x = 1 * x := (one_mul x).symm
      _ = (((n + 1 : ℕ) : ZMod (2 * n + 1)) * 2) * x := by rw [mul_comm _ (2 : ZMod (2 * n + 1)), h2]
      _ = ((n + 1 : ℕ) : ZMod (2 * n + 1)) * (2 * x) := mul_assoc _ _ _
      _ = f := by rw [h2x]

/-- Doubled edge-length multiset of an involution `μ` on `ZMod v`: sums `zmodDist v x (μ x)` over
all non-fixed vertices `x` (so every matched edge `{x, μ x}` contributes its length twice). -/
def doubleLengths (v : ℕ) [NeZero v] (μ : Equiv.Perm (ZMod v)) : Multiset ℕ :=
  (Finset.univ.filter fun x : ZMod v => μ x ≠ x).val.map fun x => zmodDist v x (μ x)

/-- Conjugating an involution by translation preserves `doubleLengths`. -/
def translatePerm (v : ℕ) (t : ZMod v) : Equiv.Perm (ZMod v) where
  toFun x := x + t
  invFun x := x - t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t

lemma doubleLengths_translate (v : ℕ) [NeZero v] (t : ZMod v) (μ : Equiv.Perm (ZMod v)) :
    doubleLengths v (translatePerm v t * μ * translatePerm v (-t)) = doubleLengths v μ := by
  let μ' := translatePerm v t * μ * translatePerm v (-t)
  have hμ' : ∀ x, μ' x = μ (x - t) + t := fun x => by
    simp [μ', translatePerm, Equiv.Perm.mul_apply, sub_eq_add_neg]
  unfold doubleLengths
  let S := Finset.univ.filter fun x : ZMod v => μ x ≠ x
  let S' := Finset.univ.filter fun x : ZMod v => μ' x ≠ x
  have hS' : S' = S.map (translatePerm v t).toEmbedding := by
    ext y
    simp only [S', S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, translatePerm, Equiv.coe_fn_mk, hμ']
    constructor
    · intro hne
      refine ⟨y - t, ?_, sub_add_cancel y t⟩
      intro h0; apply hne; rw [h0, sub_add_cancel]
    · rintro ⟨x, hne, rfl⟩
      rw [add_sub_cancel_right]
      intro h0; exact hne (add_right_cancel h0)
  change (S'.val.map fun x => zmodDist v x (μ' x)) = (S.val.map fun x => zmodDist v x (μ x))
  rw [hS', Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_def, Equiv.coe_toEmbedding, translatePerm, Equiv.coe_fn_mk, hμ',
    add_sub_cancel_right]
  exact zmodDist_add_right v t x (μ x)

/-! ### Section 2: Lemma 1 (Reflection Switching) -/

/-- **Lemma 1 (Reflection Switching, pure involution proof):**
For any odd `v = 2 * n + 1`, any involution `μ : Equiv.Perm (ZMod v)` (`μ * μ = 1`), and any
`c : ZMod v`, there exist a fixed point `a` of `μ` (a hole) and a new involution `μ'` with:
1. `μ' * μ' = 1`,
2. `doubleLengths v μ' = doubleLengths v μ`,
3. `c - a ≠ a → μ (c - a) ≠ c - a` (`c - a` is not a distinct existing hole), and
4. `∀ x, μ' x = x ↔ x = c - a ∨ (x ≠ a ∧ μ x = x)` (exact hole replacement `a ↦ c - a`). -/
theorem reflection_switch {n : ℕ} (μ : Equiv.Perm (ZMod (2 * n + 1))) (hμ : μ * μ = 1)
    (c : ZMod (2 * n + 1)) :
    ∃ (a : ZMod (2 * n + 1)) (μ' : Equiv.Perm (ZMod (2 * n + 1))),
      μ a = a ∧
      μ' * μ' = 1 ∧
      doubleLengths (2 * n + 1) μ' = doubleLengths (2 * n + 1) μ ∧
      (c - a ≠ a → μ (c - a) ≠ c - a) ∧
      ∀ x, μ' x = x ↔ x = c - a ∨ (x ≠ a ∧ μ x = x) := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  let ρ := reflectPerm v c
  have hρ : ρ * ρ = 1 := reflectPerm_mul_self v c
  have hρ_inv : ∀ x, ρ (ρ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hρ x; simpa using this
  have hμ_inv : ∀ x, μ (μ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hμ x; simpa using this
  obtain ⟨hf_fix, hf_uniq⟩ := reflectPerm_fixedPoint_unique n c
  set f : ZMod v := ((n + 1 : ℕ) : ZMod v) * c
  -- Consider `τ = ρ * μ`: conjugation by `ρ` inverts `τ`!
  let τ : Equiv.Perm (ZMod v) := ρ * μ
  have hτ_inv : τ⁻¹ = μ * ρ := by
    rw [inv_eq_iff_mul_eq_one]
    calc (ρ * μ) * (μ * ρ) = ρ * (μ * μ) * ρ := by group
      _ = ρ * 1 * ρ := by rw [hμ]
      _ = 1 := by simp [hρ]
  have hconj : ∀ k : ℕ, ρ ((τ ^ k) f) = (τ⁻¹ ^ k) f := fun k => by
    induction k with
    | zero => simpa [ρ, v, f] using hf_fix
    | succ k ih =>
      have hstep : ∀ y, ρ (τ y) = τ⁻¹ (ρ y) := fun y => by
        simp [τ, hτ_inv, Equiv.Perm.mul_apply, hρ_inv]
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, pow_succ', Equiv.Perm.mul_apply]
  -- Smallest positive period `L` of `f` under `τ`:
  have hexL : ∃ m : ℕ, 0 < m ∧ (τ ^ m) f = f := by
    refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
    rw [pow_orderOf_eq_one]; rfl
  classical
  let L : ℕ := Nat.find hexL
  have hL_pos : 0 < L := (Nat.find_spec hexL).1
  have hL_fix : (τ ^ L) f = f := (Nat.find_spec hexL).2
  have hL_min : ∀ m : ℕ, 0 < m → m < L → (τ ^ m) f ≠ f := fun m hm hlt =>
    fun h => Nat.find_min hexL hlt ⟨hm, h⟩
  -- For `k ≤ L`, `(τ⁻¹ ^ k) f = (τ ^ (L - k)) f`:
  have hinv_eq : ∀ k : ℕ, k ≤ L → (τ⁻¹ ^ k) f = (τ ^ (L - k)) f := fun k hk => by
    apply (τ ^ k).injective
    have h1 : (τ ^ k) ((τ⁻¹ ^ k) f) = f := by
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
    have h2 : (τ ^ k) ((τ ^ (L - k)) f) = f := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hL_fix]
    rw [h1, h2]
  -- `L` MUST be odd (an even period `L = 2m` gives a second fixed point `τ^m f` of `ρ`!):
  have hL_odd : L % 2 = 1 := by
    by_contra hev
    have hL2 : L % 2 = 0 := by omega
    let m := L / 2
    have hm_pos : 0 < m := by omega
    have hm_lt : m < L := by omega
    have hm_fix : ρ ((τ ^ m) f) = (τ ^ m) f := by
      rw [hconj m, hinv_eq m (by omega), show L - m = m by omega]
    exact hL_min m hm_pos hm_lt (hf_uniq _ hm_fix)
  -- Orbit `K = {τ^k f : k < L}` and midpoint `a = τ^r f` (`L = 2r + 1`):
  let r : ℕ := L / 2
  have hL_eq : L = 2 * r + 1 := by omega
  let K : Finset (ZMod v) := (Finset.range L).image fun k => (τ ^ k) f
  let a : ZMod v := (τ ^ r) f
  have hτ_inj : ∀ k₁ k₂ : ℕ, k₁ < L → k₂ < L → (τ ^ k₁) f = (τ ^ k₂) f → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h0 : (τ ^ (k₂ - k₁)) f = f := by
        apply (τ ^ k₁).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
      exact hL_min (k₂ - k₁) (by omega) (by omega) h0
    · have h0 : (τ ^ (k₁ - k₂)) f = f := by
        apply (τ ^ k₂).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq.symm]
      exact hL_min (k₁ - k₂) (by omega) (by omega) h0
  -- `K` is invariant under `ρ` and `μ`!
  have hρ_K : ∀ x ∈ K, ρ x ∈ K := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    rw [hconj k, hinv_eq k (le_of_lt hk)]
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.sub_zero, hL_fix]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, by simp⟩
    · exact Finset.mem_image.mpr ⟨L - k, Finset.mem_range.mpr (by omega), rfl⟩
  have hμ_K : ∀ x ∈ K, μ x ∈ K := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    have hμ_eq : μ ((τ ^ k) f) = ρ ((τ ^ (k + 1)) f) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp [τ, Equiv.Perm.mul_apply, hρ_inv]
    rw [hμ_eq]
    by_cases hk1 : k + 1 = L
    · rw [hk1, hL_fix, hf_fix]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, by simp⟩
    · exact hρ_K _ (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩)
  -- `a = τ^r f` is a fixed point of `μ`, and is the UNIQUE fixed point of `μ` in `K`!
  have ha_mem : a ∈ K := Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
  have ha_fix : μ a = a := by
    have h1 : μ a = ρ ((τ ^ (r + 1)) f) := by
      simp only [a, pow_succ', Equiv.Perm.mul_apply, τ, hρ_inv]
    rw [h1, hconj (r + 1), hinv_eq (r + 1) (by omega), show L - (r + 1) = r by omega]
  have ha_uniq : ∀ x ∈ K, μ x = x → x = a := by
    intro x hx hfix
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    have h1 : (τ ^ (k + 1)) f = ρ ((τ ^ k) f) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp [τ, Equiv.Perm.mul_apply, hfix]
    rw [hconj k, hinv_eq k (le_of_lt hk)] at h1
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add, Nat.sub_zero, hL_fix] at h1
      have hL1 : L = 1 := by
        by_contra hne1
        exact hL_min 1 (by omega) (by omega) (by simpa using h1)
      have hr0 : r = 0 := by omega
      simp [a, hr0]
    · by_cases hk1 : k + 1 = L
      · rw [hk1, hL_fix] at h1
        have hLk : L - k = 1 := by omega
        rw [hLk] at h1
        have hL1 : L = 1 := by
          by_contra hne1
          exact hL_min 1 (by omega) (by omega) (by simpa using h1.symm)
        omega
      · have heq := hτ_inj (k + 1) (L - k) (by omega) (by omega) h1
        have hkr : k = r := by omega
        simp [a, hkr]
  -- Define `φ : Perm (ZMod v)` = `ρ` on `K`, `id` outside `K`, and `μ' := φ * μ * φ`!
  let φ_fn : ZMod v → ZMod v := fun x => if x ∈ K then ρ x else x
  have hφ_inv : ∀ x, φ_fn (φ_fn x) = x := fun x => by
    by_cases hx : x ∈ K
    · simp only [φ_fn, hx, ↓reduceIte, hρ_K x hx, hρ_inv]
    · simp only [φ_fn, hx, ↓reduceIte]
  let φ : Equiv.Perm (ZMod v) :=
    { toFun := φ_fn, invFun := φ_fn, left_inv := hφ_inv, right_inv := hφ_inv }
  have hφ_apply : ∀ x, φ (φ x) = x := hφ_inv
  let μ' : Equiv.Perm (ZMod v) := φ * μ * φ
  have hφ_mul_self : φ * φ = 1 := by ext x; exact hφ_apply x
  have hμ'_inv : μ' * μ' = 1 := by
    calc (φ * μ * φ) * (φ * μ * φ) = φ * μ * (φ * φ) * μ * φ := by group
      _ = φ * (μ * μ) * φ := by rw [hφ_mul_self]; group
      _ = 1 := by rw [hμ]; simp [hφ_mul_self]
  -- `doubleLengths v μ' = doubleLengths v μ` via the bijection `φ`!
  have hlen_eq : doubleLengths v μ' = doubleLengths v μ := by
    unfold doubleLengths
    let S := Finset.univ.filter fun x : ZMod v => μ x ≠ x
    let S' := Finset.univ.filter fun x : ZMod v => μ' x ≠ x
    have hS' : S' = S.map φ.toEmbedding := by
      ext y
      simp only [S', S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · intro hne
        refine ⟨φ y, ?_, hφ_apply y⟩
        intro hfix; apply hne
        change φ (μ (φ y)) = y
        rw [hfix, hφ_apply]
      · rintro ⟨x, hne, rfl⟩
        intro hfix; apply hne
        change φ (μ (φ (φ x))) = φ x at hfix
        rw [hφ_apply] at hfix
        exact φ.injective hfix
    change (S'.val.map fun x => zmodDist v x (μ' x)) = (S.val.map fun x => zmodDist v x (μ x))
    rw [hS', Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    change zmodDist v (φ x) (φ (μ (φ (φ x)))) = zmodDist v x (μ x)
    rw [hφ_apply x]
    by_cases hx : x ∈ K
    · have hμx : μ x ∈ K := hμ_K x hx
      simp only [φ, Equiv.coe_fn_mk, φ_fn, hx, hμx, ↓reduceIte, ρ, reflectPerm_apply]
      exact zmodDist_reflect v c x (μ x)
    · have hμx : μ x ∉ K := fun hm => hx (hμ_inv x ▸ hμ_K (μ x) hm)
      simp only [φ, Equiv.coe_fn_mk, φ_fn, hx, hμx, ↓reduceIte]
  -- Check `c - a` is not an unmoved hole, and exact fixed-point characterization!
  have hca_not_hole : c - a ≠ a → μ (c - a) ≠ c - a := fun hne hfix =>
    hne (ha_uniq (c - a) (hρ_K a ha_mem) hfix)
  refine ⟨a, μ', ha_fix, hμ'_inv, hlen_eq, hca_not_hole, fun x => ?_⟩
  have hfix_iff : μ' x = x ↔ μ (φ x) = φ x := by
    constructor
    · intro h
      have h1 := congrArg φ h
      change φ (φ (μ (φ x))) = φ x at h1
      rwa [hφ_apply] at h1
    · intro h
      change φ (μ (φ x)) = x
      rw [h, hφ_apply]
  rw [hfix_iff]
  by_cases hx : x ∈ K
  · have hφx : φ x = c - x := by simp [φ, φ_fn, hx, ρ]
    rw [hφx]
    constructor
    · intro h
      have h1 : c - x = a := ha_uniq (c - x) (hρ_K x hx) h
      left; rw [← h1, sub_sub_cancel]
    · rintro (rfl | ⟨hne, hμx⟩)
      · rw [sub_sub_cancel]; exact ha_fix
      · exfalso; exact hne (ha_uniq x hx hμx)
  · have hφx : φ x = x := by simp [φ, φ_fn, hx]
    rw [hφx]
    have hx_ne_a : x ≠ a := fun h => hx (h ▸ ha_mem)
    have hx_ne_ca : x ≠ c - a := fun h => hx (h ▸ hρ_K a ha_mem)
    simp [hx_ne_a, hx_ne_ca]

/-! ### Section 3: Adding/Deleting Single Edges and Lemma 2 (Insertion) -/

/-- Adding an edge `{u, w}` between two distinct holes `u, w` of `μ`. -/
lemma add_edge_perm {n : ℕ} (μ : Equiv.Perm (ZMod (2 * n + 1))) (hμ : μ * μ = 1)
    {u w : ZMod (2 * n + 1)} (huw : u ≠ w) (hu : μ u = u) (hw : μ w = w) :
    let μ' := μ * Equiv.swap u w
    μ' * μ' = 1 ∧
    doubleLengths (2 * n + 1) μ' =
      zmodDist (2 * n + 1) u w ::ₘ zmodDist (2 * n + 1) u w ::ₘ doubleLengths (2 * n + 1) μ ∧
    ∀ x, μ' x = x ↔ (x ≠ u ∧ x ≠ w ∧ μ x = x) := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  have hμ_inv : ∀ x, μ (μ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hμ x; simpa using this
  let μ' := μ * Equiv.swap u w
  have hμ'_u : μ' u = w := by simp [μ', Equiv.Perm.mul_apply, hw]
  have hμ'_w : μ' w = u := by simp [μ', Equiv.Perm.mul_apply, hu]
  have hμ'_other : ∀ x, x ≠ u → x ≠ w → μ' x = μ x := fun x hxu hxw => by
    simp [μ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxw]
  have hμ'_inv : μ' * μ' = 1 := by
    ext x
    by_cases hxu : x = u
    · subst hxu; simp [hμ'_u, hμ'_w]
    · by_cases hxw : x = w
      · subst hxw; simp [hμ'_u, hμ'_w]
      · have hμx_u : μ x ≠ u := fun h => hxu (by rw [← hμ_inv x, h, hu])
        have hμx_w : μ x ≠ w := fun h => hxw (by rw [← hμ_inv x, h, hw])
        simp [Equiv.Perm.mul_apply, hμ'_other x hxu hxw, hμ'_other (μ x) hμx_u hμx_w, hμ_inv]
  have hfix : ∀ x, μ' x = x ↔ (x ≠ u ∧ x ≠ w ∧ μ x = x) := fun x => by
    by_cases hxu : x = u
    · subst hxu; simp [hμ'_u, huw.symm]
    · by_cases hxw : x = w
      · subst hxw; simp [hμ'_w, huw]
      · simp [hμ'_other x hxu hxw, hxu, hxw]
  have hlen : doubleLengths v μ' = zmodDist v u w ::ₘ zmodDist v u w ::ₘ doubleLengths v μ := by
    unfold doubleLengths
    let S := Finset.univ.filter fun x : ZMod v => μ x ≠ x
    let S' := Finset.univ.filter fun x : ZMod v => μ' x ≠ x
    have hu_not_S : u ∉ S := by simp [S, hu]
    have hw_not_S : w ∉ S := by simp [S, hw]
    have hS' : S' = insert u (insert w S) := by
      ext x
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : x = u
      · subst h1; simp [hμ'_u, huw.symm]
      · by_cases h2 : x = w
        · subst h2; simp [hμ'_w, huw]
        · simp [hμ'_other x h1 h2, h1, h2]
    have hu_not_ins : u ∉ insert w S := by simp [huw, hu_not_S]
    change (S'.val.map fun x => zmodDist v x (μ' x)) =
      zmodDist v u w ::ₘ zmodDist v u w ::ₘ (S.val.map fun x => zmodDist v x (μ x))
    rw [hS', Finset.insert_val_of_notMem hu_not_ins, Finset.insert_val_of_notMem hw_not_S]
    simp only [Multiset.map_cons, hμ'_u, hμ'_w, zmodDist_comm v w u]
    congr 2
    refine Multiset.map_congr rfl fun x hx => ?_
    have hxS : x ∈ S := hx
    have hxu : x ≠ u := fun h => hu_not_S (h ▸ hxS)
    have hxw : x ≠ w := fun h => hw_not_S (h ▸ hxS)
    rw [hμ'_other x hxu hxw]
  exact ⟨hμ'_inv, hlen, hfix⟩

/-- Deleting an edge `{u, w}` (`μ u = w`, `u ≠ w`) from `μ`. -/
lemma del_edge_perm {n : ℕ} (μ : Equiv.Perm (ZMod (2 * n + 1))) (hμ : μ * μ = 1)
    {u w : ZMod (2 * n + 1)} (huw : u ≠ w) (hμu : μ u = w) :
    let μ' := μ * Equiv.swap u w
    μ' * μ' = 1 ∧
    doubleLengths (2 * n + 1) μ =
      zmodDist (2 * n + 1) u w ::ₘ zmodDist (2 * n + 1) u w ::ₘ doubleLengths (2 * n + 1) μ' ∧
    ∀ x, μ' x = x ↔ (x = u ∨ x = w ∨ μ x = x) := by
  have hμ_inv : ∀ x, μ (μ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hμ x; simpa using this
  have hμw : μ w = u := by rw [← hμu, hμ_inv]
  let μ' := μ * Equiv.swap u w
  have hμ'_u : μ' u = u := by simp [μ', Equiv.Perm.mul_apply, hμw]
  have hμ'_w : μ' w = w := by simp [μ', Equiv.Perm.mul_apply, hμu]
  have hμ'_other : ∀ x, x ≠ u → x ≠ w → μ' x = μ x := fun x hxu hxw => by
    simp [μ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxw]
  have hμ'_inv : μ' * μ' = 1 := by
    ext x
    by_cases hxu : x = u
    · subst hxu; simp [hμ'_u]
    · by_cases hxw : x = w
      · subst hxw; simp [hμ'_w]
      · have hμx_u : μ x ≠ u := fun h => hxw (by rw [← hμ_inv x, h, hμu])
        have hμx_w : μ x ≠ w := fun h => hxu (by rw [← hμ_inv x, h, hμw])
        simp [Equiv.Perm.mul_apply, hμ'_other x hxu hxw, hμ'_other (μ x) hμx_u hμx_w, hμ_inv]
  have hback : μ' * Equiv.swap u w = μ := by
    simp only [μ', mul_assoc, Equiv.swap_mul_self, mul_one]
  obtain ⟨_, hlen, hfix_back⟩ := add_edge_perm μ' hμ'_inv huw hμ'_u hμ'_w
  rw [hback] at hlen hfix_back
  refine ⟨hμ'_inv, hlen, fun x => ?_⟩
  change μ' x = x ↔ x = u ∨ x = w ∨ μ x = x
  by_cases hxu : x = u
  · subst hxu; simp [hμ'_u]
  · by_cases hxw : x = w
    · subst hxw; simp [hμ'_w]
    · simp [hμ'_other x hxu hxw, hxu, hxw]

/-- Algebraic core of Lemma 2: induction on `k : ℕ` where `x - 2 * k * d = u + d`. -/
private lemma insertion_three_holes_steps {n d : ℕ} (hd_pos : 1 ≤ d) (hd_le : d ≤ n) :
    ∀ (k : ℕ) (μ : Equiv.Perm (ZMod (2 * n + 1))) (u w x : ZMod (2 * n + 1)),
      μ * μ = 1 →
      u ≠ w → u ≠ x → w ≠ x →
      (∀ z, μ z = z ↔ z = u ∨ z = w ∨ z = x) →
      x - (2 * k : ZMod (2 * n + 1)) * (d : ZMod (2 * n + 1)) = u + (d : ZMod (2 * n + 1)) →
      ∃ (h0 : ZMod (2 * n + 1)) (μ' : Equiv.Perm (ZMod (2 * n + 1))),
        μ' * μ' = 1 ∧
        (∀ z, μ' z = z ↔ z = h0) ∧
        doubleLengths (2 * n + 1) μ' = d ::ₘ d ::ₘ doubleLengths (2 * n + 1) μ := by
  let v := 2 * n + 1
  have hd_ne0 : (d : ZMod v) ≠ 0 := by
    intro h0
    have hdvd : v ∣ d := (ZMod.natCast_eq_zero_iff d v).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  intro k
  induction k with
  | zero =>
    intro μ u w x hμ huw hux hwx hholes hrel
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hrel
    have hu_fix : μ u = u := (hholes u).mpr (Or.inl rfl)
    have hx_fix : μ x = x := (hholes x).mpr (Or.inr (Or.inr rfl))
    obtain ⟨hμ'_inv, hlen, hfix⟩ := add_edge_perm μ hμ hux hu_fix hx_fix
    have hdist : zmodDist v u x = d := zmodDist_eq_of_sub hd_le (Or.inr (by rw [hrel]; ring))
    rw [hdist] at hlen
    refine ⟨w, μ * Equiv.swap u x, hμ'_inv, fun z => ?_, hlen⟩
    rw [hfix, hholes]
    constructor
    · rintro ⟨hzu, hzx, h1 | h2 | h3⟩
      · exact absurd h1 hzu
      · exact h2
      · exact absurd h3 hzx
    · rintro rfl; exact ⟨huw.symm, hwx, Or.inr (Or.inl rfl)⟩
  | succ k ih =>
    intro μ u w x hμ huw hux hwx hholes hrel
    -- First reflection switch at `c₁ = u + w + d`:
    let c1 : ZMod v := u + w + (d : ZMod v)
    obtain ⟨a1, μ1, ha1_fix, hμ1_inv, hlen1, hca1_ne, hholes1⟩ := reflection_switch μ hμ c1
    have ha1_mem : a1 = u ∨ a1 = w ∨ a1 = x := (hholes a1).mp ha1_fix
    rcases ha1_mem with ha1_eq | ha1_eq | ha1_eq
    · -- `u` moves to `c1 - u = w + d`; join `{w, w + d}`!
      rw [ha1_eq] at hca1_ne hholes1
      have hc1u : c1 - u = w + (d : ZMod v) := by simp only [c1]; ring
      have hwd_ne_w : w + (d : ZMod v) ≠ w := fun h => hd_ne0 (by linear_combination h)
      have hwd_ne_x : w + (d : ZMod v) ≠ x := by
        intro heq
        have hfix_x : μ x = x := (hholes x).mpr (Or.inr (Or.inr rfl))
        have hne_u : c1 - u ≠ u := by rw [hc1u, heq]; exact hux.symm
        exact hca1_ne hne_u (by rw [hc1u, heq]; exact hfix_x)
      have hwd_fix : μ1 (w + (d : ZMod v)) = w + (d : ZMod v) := (hholes1 _).mpr (Or.inl hc1u.symm)
      have hw_fix : μ1 w = w := (hholes1 w).mpr (Or.inr ⟨huw.symm, (hholes w).mpr (Or.inr (Or.inl rfl))⟩)
      obtain ⟨hμ2_inv, hlen2, hfix2⟩ := add_edge_perm μ1 hμ1_inv hwd_ne_w hwd_fix hw_fix
      have hdist : zmodDist v (w + (d : ZMod v)) w = d := zmodDist_eq_of_sub hd_le (Or.inl (by ring))
      rw [hdist, hlen1] at hlen2
      refine ⟨x, μ1 * Equiv.swap (w + (d : ZMod v)) w, hμ2_inv, fun z => ?_, hlen2⟩
      rw [hfix2, hholes1, hc1u]
      constructor
      · rintro ⟨hz1, hz2, h3 | ⟨hzu, hμz⟩⟩
        · exact absurd h3 hz1
        · rcases (hholes z).mp hμz with rfl | rfl | rfl
          · exact absurd rfl hzu
          · exact absurd rfl hz2
          · rfl
      · intro hz; subst z
        exact ⟨hwd_ne_x.symm, hwx.symm, Or.inr ⟨hux.symm, (hholes x).mpr (Or.inr (Or.inr rfl))⟩⟩
    · -- `w` moves to `c1 - w = u + d`; join `{u, u + d}`!
      rw [ha1_eq] at hca1_ne hholes1
      have hc1w : c1 - w = u + (d : ZMod v) := by simp only [c1]; ring
      have hud_ne_u : u + (d : ZMod v) ≠ u := fun h => hd_ne0 (by linear_combination h)
      have hud_ne_x : u + (d : ZMod v) ≠ x := by
        intro heq
        have hfix_x : μ x = x := (hholes x).mpr (Or.inr (Or.inr rfl))
        have hne_w : c1 - w ≠ w := by rw [hc1w, heq]; exact hwx.symm
        exact hca1_ne hne_w (by rw [hc1w, heq]; exact hfix_x)
      have hud_fix : μ1 (u + (d : ZMod v)) = u + (d : ZMod v) := (hholes1 _).mpr (Or.inl hc1w.symm)
      have hu_fix : μ1 u = u := (hholes1 u).mpr (Or.inr ⟨huw, (hholes u).mpr (Or.inl rfl)⟩)
      obtain ⟨hμ2_inv, hlen2, hfix2⟩ := add_edge_perm μ1 hμ1_inv hud_ne_u hud_fix hu_fix
      have hdist : zmodDist v (u + (d : ZMod v)) u = d := zmodDist_eq_of_sub hd_le (Or.inl (by ring))
      rw [hdist, hlen1] at hlen2
      refine ⟨x, μ1 * Equiv.swap (u + (d : ZMod v)) u, hμ2_inv, fun z => ?_, hlen2⟩
      rw [hfix2, hholes1, hc1w]
      constructor
      · rintro ⟨hz1, hz2, h3 | ⟨hzw, hμz⟩⟩
        · exact absurd h3 hz1
        · rcases (hholes z).mp hμz with rfl | rfl | rfl
          · exact absurd rfl hz2
          · exact absurd rfl hzw
          · rfl
      · intro hz; subst z
        exact ⟨hud_ne_x.symm, hux.symm, Or.inr ⟨hwx.symm, (hholes x).mpr (Or.inr (Or.inr rfl))⟩⟩
    · -- `x` moves to `x' = c1 - x`; now apply second reflection switch at `c2 = u + w - d`!
      rw [ha1_eq] at hca1_ne hholes1
      set x' : ZMod v := c1 - x
      have hux' : u ≠ x' := by
        intro heq
        have hne_x : x' ≠ x := by rw [← heq]; exact hux
        exact hca1_ne hne_x (by rw [← heq]; exact (hholes u).mpr (Or.inl rfl))
      have hwx' : w ≠ x' := by
        intro heq
        have hne_x : x' ≠ x := by rw [← heq]; exact hwx
        exact hca1_ne hne_x (by rw [← heq]; exact (hholes w).mpr (Or.inr (Or.inl rfl)))
      have hholes1' : ∀ z, μ1 z = z ↔ z = u ∨ z = w ∨ z = x' := fun z => by
        rw [hholes1]
        constructor
        · rintro (rfl | ⟨hzx, hμz⟩)
          · exact Or.inr (Or.inr rfl)
          · rcases (hholes z).mp hμz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd rfl hzx
        · rintro (hz | hz | hz)
          · subst z; exact Or.inr ⟨hux, (hholes u).mpr (Or.inl rfl)⟩
          · subst z; exact Or.inr ⟨hwx, (hholes w).mpr (Or.inr (Or.inl rfl))⟩
          · subst z; exact Or.inl rfl
      let c2 : ZMod v := u + w - (d : ZMod v)
      obtain ⟨a2, μ2, ha2_fix, hμ2_inv, hlen2, hca2_ne, hholes2⟩ := reflection_switch μ1 hμ1_inv c2
      have ha2_mem : a2 = u ∨ a2 = w ∨ a2 = x' := (hholes1' a2).mp ha2_fix
      rcases ha2_mem with ha2_eq | ha2_eq | ha2_eq
      · -- `u` moves to `c2 - u = w - d`; join `{w, w - d}`!
        rw [ha2_eq] at hca2_ne hholes2
        have hc2u : c2 - u = w - (d : ZMod v) := by simp only [c2]; ring
        have hwd_ne_w : w - (d : ZMod v) ≠ w := fun h => hd_ne0 (by linear_combination -h)
        have hwd_ne_x' : w - (d : ZMod v) ≠ x' := by
          intro heq
          have hfix_x' : μ1 x' = x' := (hholes1' x').mpr (Or.inr (Or.inr rfl))
          have hne_u : c2 - u ≠ u := by rw [hc2u, heq]; exact hux'.symm
          exact hca2_ne hne_u (by rw [hc2u, heq]; exact hfix_x')
        have hwd_fix : μ2 (w - (d : ZMod v)) = w - (d : ZMod v) := (hholes2 _).mpr (Or.inl hc2u.symm)
        have hw_fix : μ2 w = w := (hholes2 w).mpr (Or.inr ⟨huw.symm, (hholes1' w).mpr (Or.inr (Or.inl rfl))⟩)
        obtain ⟨hμ3_inv, hlen3, hfix3⟩ := add_edge_perm μ2 hμ2_inv hwd_ne_w hwd_fix hw_fix
        have hdist : zmodDist v (w - (d : ZMod v)) w = d := zmodDist_eq_of_sub hd_le (Or.inr (by ring))
        rw [hdist, hlen2, hlen1] at hlen3
        refine ⟨x', μ2 * Equiv.swap (w - (d : ZMod v)) w, hμ3_inv, fun z => ?_, hlen3⟩
        rw [hfix3, hholes2, hc2u]
        constructor
        · rintro ⟨hz1, hz2, h3 | ⟨hzu, hμz⟩⟩
          · exact absurd h3 hz1
          · rcases (hholes1' z).mp hμz with rfl | rfl | rfl
            · exact absurd rfl hzu
            · exact absurd rfl hz2
            · rfl
        · intro hz; subst z
          exact ⟨hwd_ne_x'.symm, hwx'.symm, Or.inr ⟨hux'.symm, (hholes1' x').mpr (Or.inr (Or.inr rfl))⟩⟩
      · -- `w` moves to `c2 - w = u - d`; join `{u, u - d}`!
        rw [ha2_eq] at hca2_ne hholes2
        have hc2w : c2 - w = u - (d : ZMod v) := by simp only [c2]; ring
        have hud_ne_u : u - (d : ZMod v) ≠ u := fun h => hd_ne0 (by linear_combination -h)
        have hud_ne_x' : u - (d : ZMod v) ≠ x' := by
          intro heq
          have hfix_x' : μ1 x' = x' := (hholes1' x').mpr (Or.inr (Or.inr rfl))
          have hne_w : c2 - w ≠ w := by rw [hc2w, heq]; exact hwx'.symm
          exact hca2_ne hne_w (by rw [hc2w, heq]; exact hfix_x')
        have hud_fix : μ2 (u - (d : ZMod v)) = u - (d : ZMod v) := (hholes2 _).mpr (Or.inl hc2w.symm)
        have hu_fix : μ2 u = u := (hholes2 u).mpr (Or.inr ⟨huw, (hholes1' u).mpr (Or.inl rfl)⟩)
        obtain ⟨hμ3_inv, hlen3, hfix3⟩ := add_edge_perm μ2 hμ2_inv hud_ne_u hud_fix hu_fix
        have hdist : zmodDist v (u - (d : ZMod v)) u = d := zmodDist_eq_of_sub hd_le (Or.inr (by ring))
        rw [hdist, hlen2, hlen1] at hlen3
        refine ⟨x', μ2 * Equiv.swap (u - (d : ZMod v)) u, hμ3_inv, fun z => ?_, hlen3⟩
        rw [hfix3, hholes2, hc2w]
        constructor
        · rintro ⟨hz1, hz2, h3 | ⟨hzw, hμz⟩⟩
          · exact absurd h3 hz1
          · rcases (hholes1' z).mp hμz with rfl | rfl | rfl
            · exact absurd rfl hz2
            · exact absurd rfl hzw
            · rfl
        · intro hz; subst z
          exact ⟨hud_ne_x'.symm, hux'.symm, Or.inr ⟨hwx'.symm, (hholes1' x').mpr (Or.inr (Or.inr rfl))⟩⟩
      · -- `x'` moves to `x'' = c2 - x' = x - 2*d`; apply induction hypothesis at `k`!
        rw [ha2_eq] at hca2_ne hholes2
        set x'' : ZMod v := c2 - x'
        have hx''_eq : x'' = x - 2 * (d : ZMod v) := by simp only [x'', x', c2, c1]; ring
        have hux'' : u ≠ x'' := by
          intro heq
          have hne_x' : x'' ≠ x' := by rw [← heq]; exact hux'
          exact hca2_ne hne_x' (by rw [← heq]; exact (hholes1' u).mpr (Or.inl rfl))
        have hwx'' : w ≠ x'' := by
          intro heq
          have hne_x' : x'' ≠ x' := by rw [← heq]; exact hwx'
          exact hca2_ne hne_x' (by rw [← heq]; exact (hholes1' w).mpr (Or.inr (Or.inl rfl)))
        have hholes2' : ∀ z, μ2 z = z ↔ z = u ∨ z = w ∨ z = x'' := fun z => by
          rw [hholes2]
          constructor
          · rintro (rfl | ⟨hzx', hμz⟩)
            · exact Or.inr (Or.inr rfl)
            · rcases (hholes1' z).mp hμz with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact absurd rfl hzx'
          · rintro (hz | hz | hz)
            · subst z; exact Or.inr ⟨hux', (hholes1' u).mpr (Or.inl rfl)⟩
            · subst z; exact Or.inr ⟨hwx', (hholes1' w).mpr (Or.inr (Or.inl rfl))⟩
            · subst z; exact Or.inl rfl
        have hrel' : x'' - (2 * k : ZMod v) * (d : ZMod v) = u + (d : ZMod v) := by
          rw [hx''_eq]
          calc x - 2 * (d : ZMod v) - (2 * k : ZMod v) * (d : ZMod v)
              = x - (2 * ((k + 1 : ℕ) : ZMod v)) * (d : ZMod v) := by push_cast; ring
            _ = u + (d : ZMod v) := hrel
        obtain ⟨h0, μ', hμ'_inv, hfix', hlen'⟩ := ih μ2 u w x'' hμ2_inv huw hux'' hwx'' hholes2' hrel'
        rw [hlen2, hlen1] at hlen'
        exact ⟨h0, μ', hμ'_inv, hfix', hlen'⟩

/-- **Lemma 2 (Insertion):**
Let `μ` be a partial matching on `ZMod (2 * n + 1)` with exactly 3 distinct holes `{u, w, x}`,
and let `1 ≤ d ≤ n` satisfy `Nat.gcd d (2 * n + 1) ∣ (x - u).val`. Then there exists a near
`1`-factor `μ'` of `ZMod (2 * n + 1)` whose length multiset is `d` together with the lengths of `μ`. -/
theorem insertion_three_holes {n d : ℕ} (hd_pos : 1 ≤ d) (hd_le : d ≤ n)
    (μ : Equiv.Perm (ZMod (2 * n + 1))) (hμ : μ * μ = 1)
    {u w x : ZMod (2 * n + 1)} (huw : u ≠ w) (hux : u ≠ x) (hwx : w ≠ x)
    (hholes : ∀ z, μ z = z ↔ z = u ∨ z = w ∨ z = x)
    (hcong : Nat.gcd d (2 * n + 1) ∣ (x - u).val) :
    ∃ (h0 : ZMod (2 * n + 1)) (μ' : Equiv.Perm (ZMod (2 * n + 1))),
      μ' * μ' = 1 ∧
      (∀ z, μ' z = z ↔ z = h0) ∧
      doubleLengths (2 * n + 1) μ' = d ::ₘ d ::ₘ doubleLengths (2 * n + 1) μ := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  set g := Nat.gcd d v
  have hg_d : g ∣ d := Nat.gcd_dvd_left d v
  have hg_v : g ∣ v := Nat.gcd_dvd_right d v
  -- Express `(x - (u + d))` as a multiple of `(g : ZMod v)` and hence of `2 * d`:
  obtain ⟨q1, hq1⟩ := hcong
  obtain ⟨q2, hq2⟩ := hg_d
  have hdiff_mul : x - (u + (d : ZMod v)) = (g : ZMod v) * ((q1 : ZMod v) - (q2 : ZMod v)) := by
    have hxu : x - u = ((x - u).val : ZMod v) := (ZMod.natCast_zmod_val _).symm
    calc x - (u + (d : ZMod v)) = (x - u) - (d : ZMod v) := by ring
      _ = ((g * q1 : ℕ) : ZMod v) - ((g * q2 : ℕ) : ZMod v) := by
          conv_lhs => rw [hxu, hq1, hq2]
      _ = (g : ZMod v) * ((q1 : ZMod v) - (q2 : ZMod v)) := by push_cast; ring
  have hbez : (g : ZMod v) = (d : ZMod v) * (Nat.gcdA d v : ZMod v) := by
    have hz : ((g : ℕ) : ℤ) = (d : ℤ) * Nat.gcdA d v + (v : ℤ) * Nat.gcdB d v :=
      Nat.gcd_eq_gcd_ab d v
    have hcast := congrArg (Int.cast (R := ZMod v)) hz
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast
  have h2 : (2 : ZMod v) * ((n + 1 : ℕ) : ZMod v) = 1 := by
    have hcast : ((2 * (n + 1) : ℕ) : ZMod v) = 1 := by
      have : 2 * (n + 1) = v + 1 := by omega
      rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simpa [Nat.cast_mul] using hcast
  set t : ZMod v := ((n + 1 : ℕ) : ZMod v) * (Nat.gcdA d v : ZMod v) * ((q1 : ZMod v) - (q2 : ZMod v))
  set k : ℕ := t.val
  have hk_cast : (k : ZMod v) = t := ZMod.natCast_zmod_val t
  have hrel : x - (2 * k : ZMod v) * (d : ZMod v) = u + (d : ZMod v) := by
    have hprod : (2 * k : ZMod v) * (d : ZMod v) = x - (u + (d : ZMod v)) := by
      rw [hdiff_mul, hbez, hk_cast]
      calc (2 * t) * (d : ZMod v)
          = ((2 * ((n + 1 : ℕ) : ZMod v)) * ((d : ZMod v) * (Nat.gcdA d v : ZMod v))) *
              ((q1 : ZMod v) - (q2 : ZMod v)) := by simp only [t]; ring
        _ = (d : ZMod v) * (Nat.gcdA d v : ZMod v) * ((q1 : ZMod v) - (q2 : ZMod v)) := by rw [h2, one_mul]
    rw [hprod]; ring
  exact insertion_three_holes_steps hd_pos hd_le k μ u w x hμ huw hux hwx hholes hrel

/-! ### Section 4: Exchange Corollary, Base Matching, and Theorem A (Bacher for ALL Odd `v`) -/

/-- **Corollary (Unit Exchange):**
In any near `1`-factor `μ` on `ZMod (2 * n + 1)` containing an edge of length `old`, we can
replace one copy of `old` by any unit `d` (`1 ≤ d ≤ n`, `Nat.Coprime d (2 * n + 1)`). -/
theorem exchange_unit {n old d : ℕ} (hd_pos : 1 ≤ d) (hd_le : d ≤ n)
    (hd_cop : Nat.Coprime d (2 * n + 1))
    (μ : Equiv.Perm (ZMod (2 * n + 1))) (hμ : μ * μ = 1)
    {h0 : ZMod (2 * n + 1)} (hholes : ∀ z, μ z = z ↔ z = h0)
    {M : Multiset ℕ} (hlen : doubleLengths (2 * n + 1) μ = old ::ₘ old ::ₘ M) :
    ∃ (h0' : ZMod (2 * n + 1)) (μ' : Equiv.Perm (ZMod (2 * n + 1))),
      μ' * μ' = 1 ∧
      (∀ z, μ' z = z ↔ z = h0') ∧
      doubleLengths (2 * n + 1) μ' = d ::ₘ d ::ₘ M := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  -- Find an edge `{u, w}` of `μ` with `zmodDist v u w = old`:
  have hold_mem : old ∈ doubleLengths v μ := by rw [hlen]; simp
  unfold doubleLengths at hold_mem
  obtain ⟨u, hu_mem, hu_dist⟩ := Multiset.mem_map.mp hold_mem
  have hu_filt : u ∈ Finset.univ.filter fun x : ZMod v => μ x ≠ x := hu_mem
  have hu_ne : μ u ≠ u := (Finset.mem_filter.mp hu_filt).2
  set w := μ u
  have huw : u ≠ w := hu_ne.symm
  have hu_ne_h0 : u ≠ h0 := fun h => hu_ne ((hholes u).mpr h)
  have hw_ne_h0 : w ≠ h0 := by
    intro h
    have hμ_inv : μ (μ u) = u := by
      have := Equiv.Perm.congr_fun hμ u; simpa using this
    have hμw : μ w = w := (hholes w).mpr h
    exact huw (hμ_inv.symm.trans hμw)
  obtain ⟨hμ1_inv, hlen1, hholes1⟩ := del_edge_perm μ hμ huw rfl
  rw [hu_dist, hlen] at hlen1
  have hM1 : doubleLengths v (μ * Equiv.swap u w) = M := by
    have h1 : old ::ₘ M = old ::ₘ doubleLengths v (μ * Equiv.swap u w) := by
      simpa using hlen1
    exact (by simpa using h1 : M = doubleLengths v (μ * Equiv.swap u w)).symm
  have hholes1' : ∀ z, (μ * Equiv.swap u w) z = z ↔ z = u ∨ z = w ∨ z = h0 := fun z => by
    rw [hholes1, hholes]
  have hcong : Nat.gcd d v ∣ (h0 - u).val := by
    rw [hd_cop.gcd_eq_one]; exact one_dvd _
  obtain ⟨h0', μ', hμ'_inv, hfix', hlen'⟩ :=
    insertion_three_holes hd_pos hd_le (μ * Equiv.swap u w) hμ1_inv huw hu_ne_h0 hw_ne_h0
      hholes1' hcong
  rw [hM1] at hlen'
  exact ⟨h0', μ', hμ'_inv, hfix', hlen'⟩

/-- Replace a multiset `olds` of lengths by a multiset `news` of units of the same cardinality. -/
lemma exchange_units_multiset {n : ℕ} :
    ∀ (olds news : List ℕ), olds.length = news.length →
      (∀ d ∈ news, 1 ≤ d ∧ d ≤ n ∧ Nat.Coprime d (2 * n + 1)) →
      ∀ (μ : Equiv.Perm (ZMod (2 * n + 1))) (h0 : ZMod (2 * n + 1)) (R : Multiset ℕ),
        μ * μ = 1 →
        (∀ z, μ z = z ↔ z = h0) →
        doubleLengths (2 * n + 1) μ = (olds : Multiset ℕ) + (olds : Multiset ℕ) + R →
        ∃ (h0' : ZMod (2 * n + 1)) (μ' : Equiv.Perm (ZMod (2 * n + 1))),
          μ' * μ' = 1 ∧
          (∀ z, μ' z = z ↔ z = h0') ∧
          doubleLengths (2 * n + 1) μ' = (news : Multiset ℕ) + (news : Multiset ℕ) + R := by
  intro olds
  induction olds with
  | nil =>
    intro news hlen _ μ h0 R hμ hholes hdbl
    cases news with
    | nil => exact ⟨h0, μ, hμ, hholes, hdbl⟩
    | cons _ _ => simp at hlen
  | cons a olds' ih =>
    intro news hlen hnews μ h0 R hμ hholes hdbl
    cases news with
    | nil => simp at hlen
    | cons b news' =>
      have hb := hnews b (List.mem_cons_self ..)
      have hlen' : olds'.length = news'.length := by simpa using hlen
      have hnews' : ∀ d ∈ news', 1 ≤ d ∧ d ≤ n ∧ Nat.Coprime d (2 * n + 1) :=
        fun d hd => hnews d (List.mem_cons_of_mem b hd)
      have hdbl_re : doubleLengths (2 * n + 1) μ =
          a ::ₘ a ::ₘ ((olds' : Multiset ℕ) + (olds' : Multiset ℕ) + R) := by
        rw [hdbl]
        simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
      obtain ⟨h1, μ1, hμ1, hholes1, hdbl1⟩ :=
        exchange_unit hb.1 hb.2.1 hb.2.2 μ hμ hholes hdbl_re
      have hdbl1_re : doubleLengths (2 * n + 1) μ1 =
          (olds' : Multiset ℕ) + (olds' : Multiset ℕ) + (b ::ₘ b ::ₘ R) := by
        rw [hdbl1]
        simp only [Multiset.add_cons]
      obtain ⟨h2, μ2, hμ2, hholes2, hdbl2⟩ :=
        ih news' hlen' hnews' μ1 h1 (b ::ₘ b ::ₘ R) hμ1 hholes1 hdbl1_re
      refine ⟨h2, μ2, hμ2, hholes2, ?_⟩
      rw [hdbl2]
      simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]

/-- Standard base near `1`-factor on `ZMod (2 * n + 1)`: pairs `{1, 2}, {3, 4}, ..., {2n-1, 2n}`,
unique hole `0`, all `n` lengths equal to `1`. -/
private lemma exists_base_matching_ones (n : ℕ) :
    ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
      μ * μ = 1 ∧
      (∀ z, μ z = z ↔ z = 0) ∧
      doubleLengths (2 * n + 1) μ =
        (List.replicate n 1 : Multiset ℕ) + (List.replicate n 1 : Multiset ℕ) := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  -- Build by adding `{2*k + 1, 2*k + 2}` for `k = 0, ..., n - 1`:
  have hbuild : ∀ m : ℕ, m ≤ n →
      ∃ μ : Equiv.Perm (ZMod v),
        μ * μ = 1 ∧
        (∀ z : ZMod v, μ z = z ↔ (z.val = 0 ∨ 2 * m < z.val)) ∧
        doubleLengths v μ =
          (List.replicate m 1 : Multiset ℕ) + (List.replicate m 1 : Multiset ℕ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, mul_one 1, fun z => ?_, ?_⟩
      · simp only [Equiv.Perm.one_apply, mul_zero, true_iff]; omega
      · unfold doubleLengths; simp
    | succ m ih =>
      intro hm
      obtain ⟨μ, hμ, hholes, hdbl⟩ := ih (by omega)
      set u : ZMod v := ((2 * m + 1 : ℕ) : ZMod v)
      set w : ZMod v := ((2 * m + 2 : ℕ) : ZMod v)
      have hu_val : u.val = 2 * m + 1 := by
        simp only [u, ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * m + 1 < v by omega)]
      have hw_val : w.val = 2 * m + 2 := by
        simp only [w, ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * m + 2 < v by omega)]
      have huw : u ≠ w := fun h => by have := congrArg ZMod.val h; omega
      have hu_fix : μ u = u := (hholes u).mpr (Or.inr (by omega))
      have hw_fix : μ w = w := (hholes w).mpr (Or.inr (by omega))
      obtain ⟨hμ', hlen', hfix'⟩ := add_edge_perm μ hμ huw hu_fix hw_fix
      have hdist : zmodDist v u w = 1 :=
        zmodDist_eq_of_sub (show 1 ≤ n by omega) (Or.inr (by simp [u, w]; ring))
      rw [hdist, hdbl] at hlen'
      refine ⟨μ * Equiv.swap u w, hμ', fun z => ?_, ?_⟩
      · rw [hfix', hholes]
        have hzu : z ≠ u ↔ z.val ≠ 2 * m + 1 :=
          ⟨fun h hv => h (ZMod.val_injective v (by omega)), fun h heq => h (by rw [heq, hu_val])⟩
        have hzw : z ≠ w ↔ z.val ≠ 2 * m + 2 :=
          ⟨fun h hv => h (ZMod.val_injective v (by omega)), fun h heq => h (by rw [heq, hw_val])⟩
        rw [hzu, hzw]; omega
      · rw [hlen']
        simp only [List.replicate_succ, ← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
  obtain ⟨μ, hμ, hholes, hdbl⟩ := hbuild n le_rfl
  refine ⟨μ, hμ, fun z => ?_, hdbl⟩
  rw [hholes]
  have hlt := ZMod.val_lt z
  have hz0 : z.val = 0 ↔ z = 0 :=
    ⟨fun h => ZMod.val_injective v (by simp [h]), fun h => by simp [h]⟩
  rw [hz0]
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · intro h; exact Or.inl h

/-- Translate a near `1`-factor with unique hole `h1` so that its unique hole is `0`, preserving
all doubled edge lengths. -/
private lemma center_near1Factor {n : ℕ} (μ1 : Equiv.Perm (ZMod (2 * n + 1))) (h1 : ZMod (2 * n + 1))
    (hμ1 : μ1 * μ1 = 1) (hholes1 : ∀ z, μ1 z = z ↔ z = h1) :
    ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
      μ * μ = 1 ∧
      (∀ z, μ z = z ↔ z = 0) ∧
      doubleLengths (2 * n + 1) μ = doubleLengths (2 * n + 1) μ1 := by
  let v := 2 * n + 1
  let μ := translatePerm v (-h1) * μ1 * translatePerm v (-(-h1))
  have hμ_inv : μ * μ = 1 := by
    have htr : translatePerm v (-(-h1)) * translatePerm v (-h1) = 1 := by
      ext x; simp [translatePerm]
    have htr2 : translatePerm v (-h1) * translatePerm v (-(-h1)) = 1 := by
      ext x; simp [translatePerm]
    calc μ * μ = translatePerm v (-h1) * μ1 * (translatePerm v (-(-h1)) * translatePerm v (-h1)) *
          μ1 * translatePerm v (-(-h1)) := by simp only [μ]; group
      _ = translatePerm v (-h1) * (μ1 * μ1) * translatePerm v (-(-h1)) := by rw [htr]; group
      _ = 1 := by rw [hμ1, mul_one, htr2]
  have hholes : ∀ z, μ z = z ↔ z = 0 := fun z => by
    simp only [μ, Equiv.Perm.mul_apply, translatePerm, Equiv.coe_fn_mk, neg_neg]
    constructor
    · intro h
      have h1' : μ1 (z + h1) = z + h1 := by linear_combination h
      have h2 := (hholes1 (z + h1)).mp h1'
      linear_combination h2
    · rintro rfl
      simp [(hholes1 h1).mpr rfl]
  exact ⟨μ, hμ_inv, hholes, doubleLengths_translate v (-h1) μ1⟩

/-- **Master Involution Form of Theorem A (Bacher's Conjecture for ALL odd `v = 2 * n + 1`):**
For every `n : ℕ` and every list `L` of `n` units in `{1, ..., n}` (`Nat.Coprime d (2 * n + 1)`),
there exists a near `1`-factor `μ` of `ZMod (2 * n + 1)` with unique hole `0` and doubled length
multiset `L + L`. -/
theorem exists_near1Factor_units {n : ℕ} (L : List ℕ) (hL_len : L.length = n)
    (hL : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n ∧ Nat.Coprime d (2 * n + 1)) :
    ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
      μ * μ = 1 ∧
      (∀ z, μ z = z ↔ z = 0) ∧
      doubleLengths (2 * n + 1) μ = (L : Multiset ℕ) + (L : Multiset ℕ) := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  obtain ⟨μ0, hμ0, hholes0, hdbl0⟩ := exists_base_matching_ones n
  have hdbl0' : doubleLengths v μ0 =
      (List.replicate n 1 : Multiset ℕ) + (List.replicate n 1 : Multiset ℕ) + 0 := by
    simpa using hdbl0
  obtain ⟨h1, μ1, hμ1, hholes1, hdbl1⟩ :=
    exchange_units_multiset (List.replicate n 1) L (by simp [hL_len]) hL μ0 0 0 hμ0 hholes0 hdbl0'
  -- Translate unique hole `h1` to `0`!
  let μ := translatePerm v (-h1) * μ1 * translatePerm v (-(-h1))
  have hμ_inv : μ * μ = 1 := by
    have htr : translatePerm v (-(-h1)) * translatePerm v (-h1) = 1 := by
      ext x; simp [translatePerm]
    have htr2 : translatePerm v (-h1) * translatePerm v (-(-h1)) = 1 := by
      ext x; simp [translatePerm]
    calc μ * μ = translatePerm v (-h1) * μ1 * (translatePerm v (-(-h1)) * translatePerm v (-h1)) *
          μ1 * translatePerm v (-(-h1)) := by simp only [μ]; group
      _ = translatePerm v (-h1) * (μ1 * μ1) * translatePerm v (-(-h1)) := by rw [htr]; group
      _ = 1 := by rw [hμ1, mul_one, htr2]
  have hholes : ∀ z, μ z = z ↔ z = 0 := fun z => by
    simp only [μ, Equiv.Perm.mul_apply, translatePerm, Equiv.coe_fn_mk, neg_neg]
    constructor
    · intro h
      have h1' : μ1 (z + h1) = z + h1 := by linear_combination h
      have h2 := (hholes1 (z + h1)).mp h1'
      linear_combination h2
    · rintro rfl
      simp [(hholes1 h1).mpr rfl]
  have hdbl : doubleLengths v μ = (L : Multiset ℕ) + (L : Multiset ℕ) := by
    rw [doubleLengths_translate, hdbl1, add_zero]
  exact ⟨μ, hμ_inv, hholes, hdbl⟩

/-! ### Section 5: Extracting Explicit `Fin n → Fin (2 * n) × Fin (2 * n)` Matchings -/

/-- Lift a permutation `(S.toList.map g).Perm (List.ofFn L)` to an injective map `f : Fin n → α`
with image in `S` and `g (f j) = L j`. -/
private lemma exists_inj_of_perm_map {α β : Type*} [DecidableEq α] (g : α → β) :
    ∀ (n : ℕ) (S : Finset α) (L : Fin n → β),
      (S.toList.map g).Perm (List.ofFn L) →
      ∃ f : Fin n → α, Function.Injective f ∧ (∀ j, f j ∈ S) ∧ (∀ j, g (f j) = L j) := by
  intro n
  induction n with
  | zero =>
    intro S L _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro S L hP
    have h0_mem : L 0 ∈ S.toList.map g :=
      hP.symm.subset (by rw [List.ofFn_succ]; exact List.mem_cons_self ..)
    obtain ⟨a, ha_list, hga⟩ := List.mem_map.mp h0_mem
    have ha : a ∈ S := Finset.mem_toList.mp ha_list
    let S' := S.erase a
    have hperm_erase : (a :: S'.toList).Perm S.toList := by
      refine (List.perm_ext_iff_of_nodup ?_ S.nodup_toList).mpr fun x => ?_
      · exact List.nodup_cons.mpr ⟨by simp [S'], S'.nodup_toList⟩
      · simp only [List.mem_cons, Finset.mem_toList, S', Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa]
    have hmap_erase : (L 0 :: S'.toList.map g).Perm (S.toList.map g) := by
      simpa [List.map_cons, hga] using hperm_erase.map g
    have hsub : (S'.toList.map g).Perm (List.ofFn (L ∘ Fin.succ)) := by
      have h1 : (L 0 :: S'.toList.map g).Perm (L 0 :: List.ofFn (L ∘ Fin.succ)) := by
        simpa [List.ofFn_succ, Function.comp_def] using hmap_erase.trans hP
      exact List.Perm.cons_inv h1
    obtain ⟨f', hf'_inj, hf'_mem, hf'_g⟩ := ih S' (L ∘ Fin.succ) hsub
    refine ⟨Fin.cons a f', ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exfalso; have hm := hf'_mem j'; rw [← hij] at hm; exact (Finset.notMem_erase a S) hm
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exfalso; have hm := hf'_mem i'; rw [hij] at hm; exact (Finset.notMem_erase a S) hm
      · simp only [Fin.cons_succ] at hij
        exact congrArg Fin.succ (hf'_inj hij)
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.cons_zero]; exact ha
      · simp only [Fin.cons_succ]; exact Finset.mem_of_mem_erase (hf'_mem j')
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.cons_zero]; exact hga
      · simp only [Fin.cons_succ]; exact hf'_g j'

/-- Extract an explicit matching `pairs : Fin n → Fin (2 * n) × Fin (2 * n)` realizing `L : Fin n → ℕ`
from any near `1`-factor involution `μ` with unique hole `0` and `doubleLengths (2*n+1) μ = L + L`. -/
lemma exists_pairs_of_near1Factor {n : ℕ} (L : Fin n → ℕ)
    (_hL_range : ∀ j : Fin n, 1 ≤ L j ∧ L j ≤ n)
    (μ : Equiv.Perm (ZMod (2 * n + 1))) (hμ : μ * μ = 1)
    (hholes : ∀ z, μ z = z ↔ z = 0)
    (hdbl : doubleLengths (2 * n + 1) μ = (List.ofFn L : Multiset ℕ) + (List.ofFn L : Multiset ℕ)) :
    ∃ (pairs : Fin n → Fin (2 * n) × Fin (2 * n)),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        (((pairs j).2.succ : ℕ) : ZMod (2 * n + 1)) =
          (((pairs j).1.succ : ℕ) : ZMod (2 * n + 1)) + (L j : ZMod (2 * n + 1)) ∨
        (((pairs j).1.succ : ℕ) : ZMod (2 * n + 1)) =
          (((pairs j).2.succ : ℕ) : ZMod (2 * n + 1)) + (L j : ZMod (2 * n + 1)) := by
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  have hμ_inv : ∀ x, μ (μ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hμ x; simpa using this
  let E : Finset (ZMod v) := Finset.univ.filter fun x : ZMod v => x.val < (μ x).val
  let F : Finset (ZMod v) := E.map μ.toEmbedding
  have hdisj : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro x hxE hxF
    obtain ⟨y, hyE, rfl⟩ := Finset.mem_map.mp hxF
    have h1 := (Finset.mem_filter.mp hxE).2
    have h2 := (Finset.mem_filter.mp hyE).2
    simp only [Equiv.coe_toEmbedding] at h1
    rw [hμ_inv] at h1
    omega
  have hunion : E ∪ F = Finset.univ.filter fun x : ZMod v => μ x ≠ x := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      E, F, Equiv.coe_toEmbedding]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · intro h0; rw [h0] at h; omega
      · intro h0; rw [hμ_inv y] at h0; rw [← h0] at hy; omega
    · intro hne
      have hvne : x.val ≠ (μ x).val := fun h => hne (ZMod.val_injective v h).symm
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨μ x, by rw [hμ_inv]; exact hgt, hμ_inv x⟩
  have hE_dbl : doubleLengths v μ =
      (E.val.map fun x => zmodDist v x (μ x)) + (E.val.map fun x => zmodDist v x (μ x)) := by
    unfold doubleLengths
    have hval : (E ∪ F).val = E.val + F.val := by
      rw [← Finset.disjUnion_eq_union E F hdisj]; rfl
    rw [← hunion, hval, Multiset.map_add]
    congr 1
    simp only [F, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_def, Equiv.coe_toEmbedding, hμ_inv]
    exact zmodDist_comm v (μ x) x
  have hE_ms : (E.val.map fun x => zmodDist v x (μ x)) = (List.ofFn L : Multiset ℕ) := by
    ext d
    have hcnt := congrArg (Multiset.count d) (hE_dbl.symm.trans hdbl)
    simp only [Multiset.count_add] at hcnt
    omega
  have hE_perm : (E.toList.map fun x => zmodDist v x (μ x)).Perm (List.ofFn L) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact hE_ms
  obtain ⟨f, hf_inj, hf_mem, hf_dist⟩ := exists_inj_of_perm_map (fun x => zmodDist v x (μ x)) n E L hE_perm
  have hf_ne0 : ∀ j : Fin n, f j ≠ 0 := fun j h0 => by
    have hlt := (Finset.mem_filter.mp (hf_mem j)).2
    have hfix : μ 0 = 0 := (hholes 0).mpr rfl
    rw [h0, hfix] at hlt; omega
  have hμf_ne0 : ∀ j : Fin n, μ (f j) ≠ 0 := fun j h0 =>
    hf_ne0 j (by rw [← hμ_inv (f j), h0, (hholes 0).mpr rfl])
  let toFin : (x : ZMod v) → x ≠ 0 → Fin (2 * n) := fun x hx =>
    ⟨x.val - 1, by
      have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 =>
        hx (ZMod.val_injective v (by simp [h0]))
      have hlt : x.val < 2 * n + 1 := ZMod.val_lt x
      omega⟩
  have htoFin_succ : ∀ (x : ZMod v) (hx : x ≠ 0), (((toFin x hx).succ : ℕ) : ZMod v) = x := fun x hx => by
    have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 =>
      hx (ZMod.val_injective v (by simp [h0]))
    have heq : (toFin x hx).succ.val = x.val := by simp [toFin]; omega
    rw [heq, ZMod.natCast_zmod_val]
  let pairs : Fin n → Fin (2 * n) × Fin (2 * n) := fun j =>
    (toFin (f j) (hf_ne0 j), toFin (μ (f j)) (hμf_ne0 j))
  refine ⟨pairs, ?_, ?_⟩
  · intro s1 s2 hs
    have hcast : ∀ s : Fin n ⊕ Fin n,
        (((Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s).succ : ℕ) : ZMod v) =
        Sum.elim f (fun i => μ (f i)) s := fun s => by
      cases s with
      | inl i => exact htoFin_succ _ (hf_ne0 i)
      | inr i => exact htoFin_succ _ (hμf_ne0 i)
    have hs' := congrArg (fun x : Fin (2 * n) => ((x.succ : ℕ) : ZMod v)) hs
    rw [hcast s1, hcast s2] at hs'
    cases s1 with
    | inl i1 =>
      cases s2 with
      | inl i2 =>
        simp only [Sum.elim_inl] at hs'
        exact congrArg Sum.inl (hf_inj hs')
      | inr i2 =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hs'
        exfalso
        exact Finset.disjoint_left.mp hdisj (hf_mem i1)
          (hs' ▸ Finset.mem_map.mpr ⟨f i2, hf_mem i2, rfl⟩)
    | inr i1 =>
      cases s2 with
      | inl i2 =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hs'
        exfalso
        exact Finset.disjoint_left.mp hdisj (hf_mem i2)
          (hs'.symm ▸ Finset.mem_map.mpr ⟨f i1, hf_mem i1, rfl⟩)
      | inr i2 =>
        simp only [Sum.elim_inr] at hs'
        exact congrArg Sum.inr (hf_inj (μ.injective hs'))
  · intro j
    rw [htoFin_succ _ (hf_ne0 j), htoFin_succ _ (hμf_ne0 j)]
    rcases eq_sub_or_sub_of_zmodDist (hf_dist j) with h1 | h2
    · right; exact eq_add_of_sub_eq' h1
    · left; exact eq_add_of_sub_eq' h2

/-- Convert a `ZMod v` near `1`-factor into the verbatim integer cyclic-distance form
`min(|a - b|, v - |a - b|) = L j` whenever `1 ≤ L j ≤ n` (`v = 2 * n + 1`). -/
private lemma cyclic_dist_of_zmod_matching_odd {v n : ℕ} (hv : v = 2 * n + 1) (L : Fin n → ℕ)
    (hL_range : ∀ j : Fin n, 1 ≤ L j ∧ L j ≤ n)
    (pairs : Fin n → Fin (2 * n) × Fin (2 * n))
    (hdiff : ∀ j : Fin n,
      (((pairs j).2.succ : ℕ) : ZMod v) = (((pairs j).1.succ : ℕ) : ZMod v) + (L j : ZMod v) ∨
      (((pairs j).1.succ : ℕ) : ZMod v) = (((pairs j).2.succ : ℕ) : ZMod v) + (L j : ZMod v)) :
    ∀ j : Fin n,
      let a : ℕ := (pairs j).1.succ.1
      let b : ℕ := (pairs j).2.succ.1
      let diff : ℕ := if a ≤ b then b - a else a - b
      min diff (v - diff) = L j := by
  intro j
  dsimp only
  set a : ℕ := (pairs j).1.succ.1
  set b : ℕ := (pairs j).2.succ.1
  have ha_lt : a < v := hv ▸ (pairs j).1.succ.2
  have hb_lt : b < v := hv ▸ (pairs j).2.succ.2
  have hd_lo := (hL_range j).1
  have hd_hi := (hL_range j).2
  have hmod_eq : ∀ x y : ℕ, x < v → y < v →
      ((y : ZMod v) = (x : ZMod v) + (L j : ZMod v)) →
      (x ≤ y ∧ y - x = L j) ∨ (y < x ∧ x - y = v - L j) := fun x y hx hy heq => by
    have hval := congrArg ZMod.val heq
    rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy] at hval
    by_cases hsum : x + L j < v
    · rw [Nat.mod_eq_of_lt hsum] at hval
      exact Or.inl ⟨by omega, by omega⟩
    · have hsub : (x + L j) % v = x + L j - v := by
        have hlt2 : x + L j - v < v := by omega
        have heq2 : x + L j = (x + L j - v) + v * 1 := by omega
        conv_lhs => rw [heq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at hval
      exact Or.inr ⟨by omega, by omega⟩
  rcases hdiff j with h1 | h2
  · rcases hmod_eq a b ha_lt hb_lt h1 with ⟨hle, hsub⟩ | ⟨hlt, hsub⟩
    · simp only [hle, ↓reduceIte, hsub]; omega
    · have hnot : ¬ a ≤ b := by omega
      simp only [hnot, ↓reduceIte, hsub]; omega
  · rcases hmod_eq b a hb_lt ha_lt h2 with ⟨hle, hsub⟩ | ⟨hlt, hsub⟩
    · by_cases hab : a ≤ b
      · omega
      · simp only [hab, ↓reduceIte, hsub]; omega
    · have hle : a ≤ b := by omega
      simp only [hle, ↓reduceIte, hsub]; omega

/-! ### Section 6: Public Exports of Theorem A (Bacher's Conjecture for ALL Odd `v`) -/

/-- **Theorem A (Bacher's Conjecture / Karasev–Petrov Conjecture 1 for ALL odd `v`):**
For EVERY odd `v = 2 * n + 1` and ANY multiset `L : Fin n → ℕ` of units coprime to `v`,
there exists a near `1`-factor of `ZMod v \ {0}` realizing the cyclic differences `± L j`. -/
theorem bacher_all_odd {v n : ℕ} (hv : v = 2 * n + 1) (L : Fin n → ℕ)
    (hL : ∀ j : Fin n, Nat.Coprime (L j) v) :
    ∃ (pairs : Fin n → Fin (2 * n) × Fin (2 * n)),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        (((pairs j).2.succ : ℕ) : ZMod v) =
          (((pairs j).1.succ : ℕ) : ZMod v) + (L j : ZMod v) ∨
        (((pairs j).1.succ : ℕ) : ZMod v) =
          (((pairs j).2.succ : ℕ) : ZMod v) + (L j : ZMod v) := by
  subst hv
  let v := 2 * n + 1
  have : NeZero v := ⟨by omega⟩
  let L' : Fin n → ℕ := fun j => zmodDist v (L j : ZMod v) 0
  have hL'_props : ∀ j : Fin n, 1 ≤ L' j ∧ L' j ≤ n ∧ Nat.Coprime (L' j) v ∧
      ((L' j : ZMod v) = (L j : ZMod v) ∨ (L' j : ZMod v) = -(L j : ZMod v)) := fun j => by
    have hn_pos : 1 ≤ n := by have := j.2; omega
    have hnz : (L j : ZMod v) ≠ 0 := by
      intro h0
      have hdvd : v ∣ L j := (ZMod.natCast_eq_zero_iff (L j) v).mp h0
      have h1 := Nat.dvd_gcd hdvd (dvd_refl v)
      rw [(hL j).gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hv1_pos : 0 < (L j : ZMod v).val := Nat.pos_of_ne_zero fun h0 =>
      hnz (ZMod.val_injective v (by simp [h0]))
    have hv1_lt : (L j : ZMod v).val < v := ZMod.val_lt _
    have hv2_eq : (-(L j : ZMod v)).val = v - (L j : ZMod v).val := by
      have hcast : -(L j : ZMod v) = ((v - (L j : ZMod v).val : ℕ) : ZMod v) := by
        rw [Nat.cast_sub (le_of_lt hv1_lt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hL'_eq : L' j = min (L j : ZMod v).val (v - (L j : ZMod v).val) := by
      simp [L', zmodDist, hv2_eq]
    have hpm : (L' j : ZMod v) = (L j : ZMod v) ∨ (L' j : ZMod v) = -(L j : ZMod v) := by
      rw [hL'_eq]
      rcases min_cases (L j : ZMod v).val (v - (L j : ZMod v).val) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; rw [hm, ZMod.natCast_zmod_val]
      · right; rw [hm, ← hv2_eq, ZMod.natCast_zmod_val]
    have hcop : Nat.Coprime (L' j) v := by
      -- Since `(L' j : ZMod v) = ± (L j : ZMod v)`, any common divisor of `L' j` and `v` divides `L j`!
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd_L : Nat.gcd (L' j) v ∣ L j := by
        have hg1 : Nat.gcd (L' j) v ∣ L' j := Nat.gcd_dvd_left _ _
        have hg2 : Nat.gcd (L' j) v ∣ v := Nat.gcd_dvd_right _ _
        rcases hpm with hpos | hneg
        · have hsub : ((L j : ZMod v) - (L' j : ZMod v)) = 0 := by rw [hpos, sub_self]
          have hmod : L j % v = L' j % v := by
            have := congrArg ZMod.val hpos
            simpa [ZMod.val_natCast] using this.symm
          have h1 : Nat.gcd (L' j) v ∣ L' j % v := (Nat.dvd_mod_iff hg2).mpr hg1
          rw [← hmod] at h1
          exact (Nat.dvd_mod_iff hg2).mp h1
        · have hsum : ((L j + L' j : ℕ) : ZMod v) = 0 := by
            rw [Nat.cast_add, hneg, add_neg_cancel]
          have hv_dvd : v ∣ L j + L' j := (ZMod.natCast_eq_zero_iff _ v).mp hsum
          have hg_sum : Nat.gcd (L' j) v ∣ L j + L' j := hg2.trans hv_dvd
          exact (Nat.dvd_add_left hg1).mp hg_sum
      have hdvd_both := Nat.dvd_gcd hdvd_L (Nat.gcd_dvd_right (L' j) v)
      rw [(hL j).gcd_eq_one] at hdvd_both
      exact Nat.eq_one_of_dvd_one hdvd_both
    refine ⟨?_, ?_, hcop, hpm⟩ <;> (rw [hL'_eq]; omega)
  obtain ⟨μ, hμ, hholes, hdbl⟩ := exists_near1Factor_units (n := n) (List.ofFn L') (by simp)
    (fun d hd => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      have hp := hL'_props j
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩)
  obtain ⟨pairs, hinj, hdiff⟩ := exists_pairs_of_near1Factor L'
    (fun j => ⟨(hL'_props j).1, (hL'_props j).2.1⟩) μ hμ hholes hdbl
  refine ⟨pairs, hinj, fun j => ?_⟩
  rcases (hL'_props j).2.2.2 with hpos | hneg
  · simpa only [hpos] using hdiff j
  · rcases hdiff j with h1 | h2
    · right; rw [hneg] at h1; linear_combination -h1
    · left; rw [hneg] at h2; linear_combination -h2

/-- **Theorem A (verbatim integer cyclic-distance form):**
Bacher's Conjecture / Pasotti–Pellegrini Conjecture 1.4 for all unit multisets at EVERY odd `v`. -/
theorem pasotti_pellegrini_units_all_odd {v n : ℕ} (hv : v = 2 * n + 1) (L : Fin n → ℕ)
    (hL_range : ∀ j : Fin n, 1 ≤ L j ∧ L j ≤ n)
    (hL_cop : ∀ j : Fin n, Nat.Coprime (L j) v) :
    ∃ (pairs : Fin n → Fin (2 * n) × Fin (2 * n)),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (v - diff) = L j := by
  obtain ⟨pairs, hinj, hdiff⟩ := bacher_all_odd hv L hL_cop
  exact ⟨pairs, hinj, cyclic_dist_of_zmod_matching_odd hv L hL_range pairs hdiff⟩

/-! ### Section 7: Coset Embedding and Theorem B+ (Divisibility Chains, Prime Powers, Single Divisor) -/

private lemma list_perm_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p ++ l.filter fun x => !p x).Perm l
  | [] => by simp
  | a :: l => by
    have ih := list_perm_filter_append_filter_not p l
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, List.cons_append]
      exact ih.cons a

private lemma finset_biUnion_val_eq_bind {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b)) :
    (s.biUnion f).val = s.val.bind (fun a => (f a).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hda : Disjoint (f a) (s.biUnion f) :=
      Finset.disjoint_left.mpr fun x hxa hxb => by
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxb
        exact Finset.disjoint_left.mp
          (hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb)))
          hxa hxb
    have hs_disj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (f x) (f y) := fun x hx y hy =>
      hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ hda, Finset.disjUnion_val,
      ih hs_disj, Finset.insert_val_of_notMem ha, Multiset.cons_bind]

/-- Embed `g` near `1`-factors `μs : Fin g → Equiv.Perm (ZMod w)` (each with unique hole `0`)
into the `g` cosets `r + g * y` of `ZMod (2 * n + 1)` (`g * w = 2 * n + 1`), then bridge the `g`
holes `{0, ..., g - 1}` by `(g - 1) / 2` length-`1` edges `{1, 2}, ..., {g - 2, g - 1}` to leave
unique hole `0`. -/
private lemma coset_embed_near1Factor {g w n : ℕ} [NeZero w] (hg_odd : g % 2 = 1) (hw_odd : w % 2 = 1)
    (hg_gt1 : 1 < g) (hw_gt1 : 1 < w) (hgw : g * w = 2 * n + 1)
    (Bs : Fin g → List ℕ)
    (μs : Fin g → Equiv.Perm (ZMod w))
    (hμs : ∀ r, μs r * μs r = 1)
    (hholes_s : ∀ r z, μs r z = z ↔ z = 0)
    (hdbl_s : ∀ r, doubleLengths w (μs r) = (Bs r : Multiset ℕ) + (Bs r : Multiset ℕ)) :
    ∃ (μ : Equiv.Perm (ZMod (2 * n + 1))),
      μ * μ = 1 ∧
      (∀ z, μ z = z ↔ z = 0) ∧
      doubleLengths (2 * n + 1) μ =
        (((Finset.univ.val.bind fun r : Fin g => ((Bs r).map (g * ·) : Multiset ℕ)) +
            (List.replicate ((g - 1) / 2) 1 : Multiset ℕ)) +
         ((Finset.univ.val.bind fun r : Fin g => ((Bs r).map (g * ·) : Multiset ℕ)) +
            (List.replicate ((g - 1) / 2) 1 : Multiset ℕ))) := by
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  -- Euclidean bijection `e : Fin g × ZMod w ≃ ZMod (2 * n + 1)`, `(r, y) ↦ (r.1 + g * y.val)`:
  let e_to : Fin g × ZMod w → ZMod (2 * n + 1) := fun ry => ((ry.1.1 + g * ry.2.val : ℕ) : ZMod (2 * n + 1))
  let e_inv : ZMod (2 * n + 1) → Fin g × ZMod w := fun z =>
    (⟨z.val % g, Nat.mod_lt _ (by omega)⟩, ((z.val / g : ℕ) : ZMod w))
  have he_left : ∀ ry : Fin g × ZMod w, e_inv (e_to ry) = ry := fun ⟨r, y⟩ => by
    have hlt : r.1 + g * y.val < 2 * n + 1 := by
      have hy := ZMod.val_lt y
      have hr := r.2
      nlinarith
    have hval : (e_to (r, y)).val = r.1 + g * y.val := by
      simp only [e_to, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    apply Prod.ext
    · ext; simp only [e_inv, hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    · simp only [e_inv, hval]
      have hdiv : (r.1 + g * y.val) / g = y.val := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.2, zero_add]
      rw [hdiv, ZMod.natCast_zmod_val]
  have he_right : ∀ z : ZMod (2 * n + 1), e_to (e_inv z) = z := fun z => by
    have hlt : z.val / g < w := by
      have hz : z.val < 2 * n + 1 := ZMod.val_lt z
      exact Nat.div_lt_of_lt_mul (by linarith)
    simp only [e_to, e_inv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  let e : Fin g × ZMod w ≃ ZMod (2 * n + 1) := ⟨e_to, e_inv, he_left, he_right⟩
  -- Key distance scaling lemma: `zmodDist (2 * n + 1) (e (r, y1)) (e (r, y2)) = g * zmodDist w y1 y2`!
  have hdist_scale : ∀ (r : Fin g) (y1 y2 : ZMod w),
      zmodDist (2 * n + 1) (e (r, y1)) (e (r, y2)) = g * zmodDist w y1 y2 := by
    intro r y1 y2
    have hsub_val : ∀ a b : ZMod w, (e (r, a) - e (r, b)).val = g * (a - b).val := fun a b => by
      set d := (a - b).val
      have hd_lt : d < w := ZMod.val_lt _
      have hab : a = ((b.val + d : ℕ) : ZMod w) := by
        have hd_cast : (d : ZMod w) = a - b := ZMod.natCast_zmod_val _
        rw [Nat.cast_add, ZMod.natCast_zmod_val, hd_cast]; ring
      have hval_eq := congrArg ZMod.val hab
      rw [ZMod.val_natCast] at hval_eq
      have hba_lt : b.val + d < 2 * w := by have := ZMod.val_lt b; omega
      have hcas : a.val = b.val + d ∨ a.val + w = b.val + d := by
        by_cases h1 : b.val + d < w
        · left; rw [Nat.mod_eq_of_lt h1] at hval_eq; exact hval_eq
        · right
          have h2 : (b.val + d) % w = b.val + d - w := by
            have heq : b.val + d = (b.val + d - w) + w * 1 := by omega
            conv_lhs => rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [h2] at hval_eq; omega
      have hdiff_zmod : e (r, a) - e (r, b) = ((g * d : ℕ) : ZMod (2 * n + 1)) := by
        simp only [e, Equiv.coe_fn_mk, e_to]
        rcases hcas with h1 | h2
        · have heq : r.1 + g * a.val = (r.1 + g * b.val) + g * d := by nlinarith
          rw [heq, Nat.cast_add]; ring
        · have heq : ((r.1 + g * a.val : ℕ) : ZMod (2 * n + 1)) + ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) =
              ((r.1 + g * b.val : ℕ) : ZMod (2 * n + 1)) + ((g * d : ℕ) : ZMod (2 * n + 1)) := by
            rw [← Nat.cast_add, ← Nat.cast_add]
            congr 1; nlinarith
          rw [ZMod.natCast_self, add_zero] at heq
          rw [heq]; ring
      rw [hdiff_zmod, ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith)]
    unfold zmodDist
    rw [hsub_val y1 y2, hsub_val y2 y1, Nat.mul_min_mul_left]
  -- Define embedded involution `μ0` on `ZMod (2 * n + 1)`:
  let μ_prod : Equiv.Perm (Fin g × ZMod w) :=
    { toFun := fun ry => (ry.1, μs ry.1 ry.2)
      invFun := fun ry => (ry.1, μs ry.1 ry.2)
      left_inv := fun ⟨r, y⟩ => by
        have h := Equiv.Perm.congr_fun (hμs r) y; simpa using h
      right_inv := fun ⟨r, y⟩ => by
        have h := Equiv.Perm.congr_fun (hμs r) y; simpa using h }
  let μ0 : Equiv.Perm (ZMod (2 * n + 1)) := e.symm.trans (μ_prod.trans e)
  have hμ0_apply : ∀ r y, μ0 (e (r, y)) = e (r, μs r y) := fun r y => by
    simp [μ0, μ_prod]
  have hμ0_inv : μ0 * μ0 = 1 := by
    ext z
    obtain ⟨⟨r, y⟩, rfl⟩ := e.surjective z
    have h := Equiv.Perm.congr_fun (hμs r) y
    simp only [Equiv.Perm.mul_apply, hμ0_apply, Equiv.Perm.one_apply]
    congr 1; exact Prod.ext rfl (by simpa using h)
  have hμ0_holes : ∀ z : ZMod (2 * n + 1), μ0 z = z ↔ z.val < g := fun z => by
    obtain ⟨⟨r, y⟩, rfl⟩ := e.surjective z
    have hlt : r.1 + g * y.val < 2 * n + 1 := by have := ZMod.val_lt y; have := r.2; nlinarith
    have hval : (e (r, y)).val = r.1 + g * y.val := by
      simp only [e, Equiv.coe_fn_mk, e_to, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hμ0_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, eq_self_iff_true, true_and, hholes_s r y, hval]
    constructor
    · rintro rfl; simp [r.2]
    · intro hltg
      have hy0 : y.val = 0 := by nlinarith [r.2]
      exact ZMod.val_injective w (by simp [hy0])
  -- Compute `doubleLengths (2 * n + 1) μ0`:
  have hμ0_dbl : doubleLengths (2 * n + 1) μ0 =
      (Finset.univ.val.bind fun r : Fin g => ((Bs r).map (g * ·) : Multiset ℕ)) +
      (Finset.univ.val.bind fun r : Fin g => ((Bs r).map (g * ·) : Multiset ℕ)) := by
    have hbind_add : ∀ (S : Multiset (Fin g)) (f1 f2 : Fin g → Multiset ℕ),
        S.bind (fun r => f1 r + f2 r) = S.bind f1 + S.bind f2 := fun S f1 f2 => by
      induction S using Multiset.induction with
      | empty => simp
      | cons a s ih => simp only [Multiset.cons_bind, ih]; ac_rfl
    rw [← hbind_add]
    have hmap_add : ∀ r : Fin g,
        ((Bs r).map (g * ·) : Multiset ℕ) + ((Bs r).map (g * ·) : Multiset ℕ) =
        (doubleLengths w (μs r)).map (g * ·) := fun r => by
      rw [hdbl_s r, Multiset.map_add, Multiset.map_coe]
    simp_rw [hmap_add]
    unfold doubleLengths
    let S := Finset.univ.filter fun z : ZMod (2 * n + 1) => μ0 z ≠ z
    let T : Finset (Fin g × ZMod w) :=
      Finset.univ.biUnion fun r : Fin g =>
        (Finset.univ.filter fun y : ZMod w => μs r y ≠ y).map
          ⟨fun y => (r, y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hS : S = T.map e.toEmbedding := by
      ext z
      obtain ⟨⟨r, y⟩, rfl⟩ := e.surjective z
      simp only [S, T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Function.Embedding.coeFn_mk]
      constructor
      · intro hne
        refine ⟨(r, y), ⟨r, ⟨y, ?_, rfl⟩⟩, rfl⟩
        intro hfix; apply hne; rw [hμ0_apply, hfix]
      · rintro ⟨⟨r', y'⟩, ⟨r'', ⟨y'', hne, heq1⟩⟩, heq2⟩
        have h1 := e.injective heq2
        cases h1; cases heq1
        intro hfix; apply hne
        rw [hμ0_apply] at hfix
        have h2 := e.injective hfix
        exact (Prod.mk.inj h2).2
    have hT_val : T.val = Finset.univ.val.bind fun r : Fin g =>
        (Finset.univ.filter fun y : ZMod w => μs r y ≠ y).val.map fun y => (r, y) := by
      have hdisj : ∀ r1 ∈ (Finset.univ : Finset (Fin g)), ∀ r2 ∈ (Finset.univ : Finset (Fin g)),
          r1 ≠ r2 → Disjoint
            ((Finset.univ.filter fun y : ZMod w => μs r1 y ≠ y).map
              ⟨fun y => (r1, y), fun _ _ h => (Prod.mk.inj h).2⟩)
            ((Finset.univ.filter fun y : ZMod w => μs r2 y ≠ y).map
              ⟨fun y => (r2, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro r1 _ r2 _ hne
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨y1, _, rfl⟩ := Finset.mem_map.mp hp1
        obtain ⟨y2, _, heq⟩ := Finset.mem_map.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
      rw [finset_biUnion_val_eq_bind _ _ hdisj]
      rfl
    change (S.val.map fun z => zmodDist (2 * n + 1) z (μ0 z)) = _
    rw [hS, Finset.map_val, hT_val, Multiset.map_map, Multiset.map_bind]
    refine Multiset.bind_congr fun r _ => ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_def, Equiv.coe_toEmbedding, hμ0_apply]
    exact hdist_scale r y (μs r y)
  set m0 := (g - 1) / 2
  have hg_eq : g = 2 * m0 + 1 := by omega
  have hbridge : ∀ m : ℕ, m ≤ m0 →
      ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
        μ * μ = 1 ∧
        (∀ z : ZMod (2 * n + 1), μ z = z ↔ (z.val = 0 ∨ (2 * m < z.val ∧ z.val < g))) ∧
        doubleLengths (2 * n + 1) μ =
          (List.replicate m 1 : Multiset ℕ) + (List.replicate m 1 : Multiset ℕ) + doubleLengths (2 * n + 1) μ0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨μ0, hμ0_inv, fun z => ?_, by simp⟩
      rw [hμ0_holes]; omega
    | succ m ih =>
      intro hm
      obtain ⟨μ, hμ, hholes, hdbl⟩ := ih (by omega)
      set u : ZMod (2 * n + 1) := ((2 * m + 1 : ℕ) : ZMod (2 * n + 1))
      set u2 : ZMod (2 * n + 1) := ((2 * m + 2 : ℕ) : ZMod (2 * n + 1))
      have hu_val : u.val = 2 * m + 1 := by
        simp only [u, ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * m + 1 < 2 * n + 1 by nlinarith)]
      have hu2_val : u2.val = 2 * m + 2 := by
        simp only [u2, ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * m + 2 < 2 * n + 1 by nlinarith)]
      have huw : u ≠ u2 := fun h => by have := congrArg ZMod.val h; omega
      have hu_fix : μ u = u := (hholes u).mpr (Or.inr ⟨by omega, by omega⟩)
      have hu2_fix : μ u2 = u2 := (hholes u2).mpr (Or.inr ⟨by omega, by omega⟩)
      obtain ⟨hμ', hlen', hfix'⟩ := add_edge_perm μ hμ huw hu_fix hu2_fix
      have hdist : zmodDist (2 * n + 1) u u2 = 1 :=
        zmodDist_eq_of_sub (show 1 ≤ n by nlinarith) (Or.inr (by simp [u, u2]; ring))
      rw [hdist, hdbl] at hlen'
      refine ⟨μ * Equiv.swap u u2, hμ', fun z => ?_, ?_⟩
      · rw [hfix', hholes]
        have hzu : z ≠ u ↔ z.val ≠ 2 * m + 1 :=
          ⟨fun h hv => h (ZMod.val_injective (2 * n + 1) (by omega)), fun h heq => h (by rw [heq, hu_val])⟩
        have hzu2 : z ≠ u2 ↔ z.val ≠ 2 * m + 2 :=
          ⟨fun h hv => h (ZMod.val_injective (2 * n + 1) (by omega)), fun h heq => h (by rw [heq, hu2_val])⟩
        rw [hzu, hzu2]; omega
      · rw [hlen']
        simp only [List.replicate_succ, ← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
  obtain ⟨μ, hμ, hholes, hdbl⟩ := hbridge m0 le_rfl
  refine ⟨μ, hμ, fun z => ?_, ?_⟩
  · rw [hholes]
    have hz0 : z.val = 0 ↔ z = 0 :=
      ⟨fun h => ZMod.val_injective (2 * n + 1) (by simp [h]), fun h => by simp [h]⟩
    rw [hz0]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · omega
    · intro h; exact Or.inl h
  · rw [hdbl, hμ0_dbl]
    ac_rfl

/-- Round-robin prefix admissibility: if a list `As` of length `g * nw` is sorted in descending
order of `Nat.gcd · w`, its gcds mod `w` form a divisibility chain, and `As` has at most
`g * ((w - e) / 2)` multiples of `e ∣ w`, then every mod-`g` residue slice `Bs r` has at most
`(w - e) / 2` multiples of `e`. -/
private lemma roundRobin_bucket_adm {g w nw e : ℕ} (_hg_pos : 0 < g) (hw_pos : 0 < w)
    (hew : e ∣ w) (As : List ℕ) (hAs_len : As.length = g * nw)
    (hAs_sorted : As.Pairwise (fun x y => decide (Nat.gcd y w ≤ Nat.gcd x w) = true))
    (hAs_chain : ∀ a ∈ As, ∀ b ∈ As, Nat.gcd a w ∣ Nat.gcd b w ∨ Nat.gcd b w ∣ Nat.gcd a w)
    (hM_le : (As.filter fun q => decide (e ∣ q)).length ≤ g * ((w - e) / 2))
    (r : Fin g) :
    ((List.ofFn fun t : Fin nw =>
        As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩).filter
      fun q => decide (e ∣ q)).length ≤ (w - e) / 2 := by
  -- Every `e`-multiple sits strictly before every non-`e`-multiple in `As`:
  have hprefix : ∀ i j : Fin As.length, e ∣ As.get j → ¬ (e ∣ As.get i) → j.1 < i.1 := by
    intro i j hej hni
    by_contra hge
    by_cases heq : i.1 = j.1
    · exact hni (by have : i = j := Fin.ext heq; rw [this]; exact hej)
    · have hlt : i.1 < j.1 := by omega
      have hpw := List.pairwise_iff_get.mp hAs_sorted i j hlt
      simp only [decide_eq_true_eq] at hpw
      have hed_j : e ∣ Nat.gcd (As.get j) w := Nat.dvd_gcd hej hew
      have hne_i : ¬ e ∣ Nat.gcd (As.get i) w := fun h => hni (h.trans (Nat.gcd_dvd_left _ _))
      rcases hAs_chain _ (List.get_mem As i) _ (List.get_mem As j) with h1 | h2
      · have hle2 : Nat.gcd (As.get i) w ≤ Nat.gcd (As.get j) w :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hw_pos) h1
        have heq_g : Nat.gcd (As.get i) w = Nat.gcd (As.get j) w := le_antisymm hle2 hpw
        exact hne_i (heq_g ▸ hed_j)
      · exact hne_i (hed_j.trans h2)
  -- Therefore every `t : Fin nw` with `e ∣ As.get (r + g * t)` satisfies `t < (w - e) / 2`:
  have ht_bound : ∀ t : Fin nw,
      e ∣ As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩ → t.1 < (w - e) / 2 := by
    intro t het
    let idx : Fin As.length := ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩
    have hall_le : ∀ i : Fin As.length, i.1 ≤ idx.1 → e ∣ As.get i := fun i hi => by
      by_contra hni
      have := hprefix i idx het hni
      omega
    have hfin_cnt : (As.filter fun q => decide (e ∣ q)).length =
        (Finset.univ.filter fun i : Fin As.length => e ∣ As.get i).card := by
      have hmap : As = (List.finRange As.length).map As.get := (List.map_get_finRange As).symm
      conv_lhs => rw [hmap, List.filter_map, List.length_map]
      rw [← Finset.length_toList]
      have hP : ((List.finRange As.length).filter (fun i => decide (e ∣ As.get i))).Perm
          (Finset.univ.filter fun i : Fin As.length => e ∣ As.get i).toList := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (Finset.nodup_toList _)).mpr fun i => ?_
        simp [List.mem_filter, Finset.mem_toList]
      exact hP.length_eq
    have hsub : (Finset.univ.filter fun i : Fin As.length => i.1 ≤ idx.1) ⊆
        (Finset.univ.filter fun i : Fin As.length => e ∣ As.get i) := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hall_le i hi
    have hcard_init : (Finset.univ.filter fun i : Fin As.length => i.1 ≤ idx.1).card = idx.1 + 1 := by
      have hbij : (Finset.univ.filter fun i : Fin As.length => i.1 ≤ idx.1) =
          (Finset.range (idx.1 + 1)).attach.image fun k =>
            ⟨k.1, by have hk := Finset.mem_range.mp k.2; have hi := idx.2; omega⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.1, by omega, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; dsimp only; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hcard_ge : idx.1 + 1 ≤ (As.filter fun q => decide (e ∣ q)).length := by
      rw [hfin_cnt, ← hcard_init]; exact Finset.card_le_card hsub
    have hlt_M : r.1 + g * t.1 < g * ((w - e) / 2) := by
      change idx.1 < g * ((w - e) / 2); omega
    nlinarith [r.2]
  -- Count filtered elements of the bucket via `Fin nw`:
  have hBs_cnt :
      ((List.ofFn fun t : Fin nw =>
          As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩).filter
        fun q => decide (e ∣ q)).length =
      (Finset.univ.filter fun t : Fin nw =>
        e ∣ As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩).card := by
    rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← Finset.length_toList]
    have hP : ((List.finRange nw).filter fun t : Fin nw =>
        decide (e ∣ As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩)).Perm
        (Finset.univ.filter fun t : Fin nw =>
          e ∣ As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩).toList := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (Finset.nodup_toList _)).mpr fun t => ?_
      simp [List.mem_filter, Finset.mem_toList]
    exact hP.length_eq
  rw [hBs_cnt]
  have hsub : (Finset.univ.filter fun t : Fin nw =>
      e ∣ As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩) ⊆
      (Finset.univ.filter fun t : Fin nw => t.1 < (w - e) / 2) := fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht_bound t ht
  refine (Finset.card_le_card hsub).trans ?_
  have hinj : Function.Injective (fun t : Fin nw => t.1) := fun a b h => Fin.ext h
  have himg : ((Finset.univ.filter fun t : Fin nw => t.1 < (w - e) / 2).image fun t => t.1) ⊆
      Finset.range ((w - e) / 2) := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  rw [← Finset.card_image_of_injective _ hinj]
  exact (Finset.card_le_card himg).trans (by rw [Finset.card_range])

/-- The multiset union of the `g` round-robin slices of a list `As` of length `g * nw` equals `As`. -/
private lemma roundRobin_bind_eq {g nw : ℕ} (hg_pos : 0 < g) (As : List ℕ)
    (hAs_len : As.length = g * nw) :
    (Finset.univ.val.bind fun r : Fin g =>
      ((List.ofFn fun t : Fin nw =>
          As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩) : Multiset ℕ)) =
      (As : Multiset ℕ) := by
  let f_idx : Fin g × Fin nw → Fin As.length := fun rt =>
    ⟨rt.1.1 + g * rt.2.1, by rw [hAs_len]; nlinarith [rt.1.2, rt.2.2]⟩
  have hf_bij : Function.Bijective f_idx := by
    constructor
    · intro ⟨r1, t1⟩ ⟨r2, t2⟩ h
      have hval : r1.1 + g * t1.1 = r2.1 + g * t2.1 := congrArg Fin.val h
      have hr : r1.1 = r2.1 := by
        have hmod := congrArg (· % g) hval
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r1.2, Nat.mod_eq_of_lt r2.2] at hmod
        exact hmod
      have ht : t1.1 = t2.1 := by nlinarith
      exact Prod.ext (Fin.ext hr) (Fin.ext ht)
    · intro i
      refine ⟨(⟨i.1 % g, Nat.mod_lt _ hg_pos⟩, ⟨i.1 / g, by
        have hi : i.1 < g * nw := hAs_len ▸ i.2
        exact Nat.div_lt_of_lt_mul (by linarith)⟩), Fin.ext ?_⟩
      exact Nat.mod_add_div i.1 g
  have h1 : (Finset.univ.val.bind fun r : Fin g =>
        ((List.ofFn fun t : Fin nw =>
            As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩) : Multiset ℕ)) =
      (Finset.univ : Finset (Fin g × Fin nw)).val.map (fun rt => As.get (f_idx rt)) := by
    have hprod_val : (Finset.univ : Finset (Fin g × Fin nw)).val =
        (Finset.univ : Finset (Fin g)).val.bind fun r =>
          (Finset.univ : Finset (Fin nw)).val.map fun t => (r, t) := rfl
    rw [hprod_val, Multiset.map_bind]
    refine Multiset.bind_congr fun r _ => ?_
    simp only [Multiset.map_map, Function.comp_def, f_idx]
    have hfin : (Finset.univ : Finset (Fin nw)).val = (List.finRange nw : Multiset (Fin nw)) := by
      rw [← Finset.coe_toList]
      exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
        (fun t => by simp))
    rw [hfin, Multiset.map_coe, ← List.ofFn_eq_map]
  rw [h1]
  have hmap_equiv : ((Finset.univ : Finset (Fin g × Fin nw)).val.map fun rt => As.get (f_idx rt)) =
      (Finset.univ : Finset (Fin As.length)).val.map As.get := by
    let eqv := Equiv.ofBijective f_idx hf_bij
    have huniv : (Finset.univ : Finset (Fin As.length)) =
        (Finset.univ : Finset (Fin g × Fin nw)).map eqv.toEmbedding := by
      ext i; simp only [Finset.mem_univ, Finset.mem_map, true_and, true_iff]
      exact ⟨eqv.symm i, by simp⟩
    rw [huniv, Finset.map_val, Multiset.map_map]
    rfl
  rw [hmap_equiv]
  have hfinA : (Finset.univ : Finset (Fin As.length)).val = (List.finRange As.length : Multiset (Fin As.length)) := by
    rw [← Finset.coe_toList]
    exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
      (fun i => by simp))
  rw [hfinA, Multiset.map_coe, List.map_get_finRange]

set_option maxHeartbeats 400000 in
/-- **Master Involution Form of Theorem B+ (Chain-of-Divisors Theorem):**
For every odd `v = 2 * n + 1` and every admissible list `L` of length `n` in `{1, ..., n}` whose
gcds `{Nat.gcd d v : d ∈ L}` form a divisibility chain, there exists a near `1`-factor `μ` of
`ZMod v` with unique hole `0` and `doubleLengths v μ = L + L`. -/
theorem exists_near1Factor_divisibility_chain :
    ∀ (v : ℕ) (n : ℕ), v = 2 * n + 1 → ∀ (L : List ℕ),
      L.length = n →
      (∀ d ∈ L, 1 ≤ d ∧ d ≤ n) →
      (∀ e : ℕ, e ∣ v → 1 < e → (L.filter fun d => decide (e ∣ d)).length ≤ (v - e) / 2) →
      (∀ a ∈ L, ∀ b ∈ L, Nat.gcd a v ∣ Nat.gcd b v ∨ Nat.gcd b v ∣ Nat.gcd a v) →
      ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
        μ * μ = 1 ∧
        (∀ z, μ z = z ↔ z = 0) ∧
        doubleLengths (2 * n + 1) μ = (L : Multiset ℕ) + (L : Multiset ℕ) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro n hv L hL_len hL_rng hL_adm hL_chain
    let nonUnits : List ℕ := L.filter fun d => decide (Nat.gcd d v ≠ 1)
    let units : List ℕ := L.filter fun d => decide (Nat.gcd d v = 1)
    by_cases hnu_nil : nonUnits = []
    · -- All entries are units: apply Theorem A directly!
      have hcop : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n ∧ Nat.Coprime d (2 * n + 1) := fun d hd => by
        have hne : Nat.gcd d v = 1 := by
          by_contra hne1
          have hmem : d ∈ nonUnits := List.mem_filter.mpr ⟨hd, by simp [hne1]⟩
          rw [hnu_nil] at hmem; cases hmem
        exact ⟨(hL_rng d hd).1, (hL_rng d hd).2, hv ▸ hne⟩
      exact exists_near1Factor_units L hL_len hcop
    · -- Nonempty `nonUnits`: let `g` be the minimum `gcd d v` over `d ∈ nonUnits`!
      have hnu_pos : nonUnits.length > 0 := List.length_pos_of_ne_nil hnu_nil
      let gset : Finset ℕ := (nonUnits.map fun d => Nat.gcd d v).toFinset
      have hgset_ne : gset.Nonempty := by
        cases hnu : nonUnits with
        | nil => exact absurd hnu hnu_nil
        | cons a _ => exact ⟨Nat.gcd a v, List.mem_toFinset.mpr (by simp [hnu])⟩
      let g : ℕ := gset.min' hgset_ne
      have hg_mem : g ∈ gset := Finset.min'_mem gset hgset_ne
      obtain ⟨d0, hd0_nu, hd0_g⟩ := List.mem_map.mp (List.mem_toFinset.mp hg_mem)
      have hd0_L : d0 ∈ L := (List.mem_filter.mp hd0_nu).1
      have hd0_ne1 : Nat.gcd d0 v ≠ 1 := of_decide_eq_true (List.mem_filter.mp hd0_nu).2
      have hg_dvd_v : g ∣ v := hd0_g ▸ Nat.gcd_dvd_right d0 v
      have hg_dvd_d0 : g ∣ d0 := hd0_g ▸ Nat.gcd_dvd_left d0 v
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_v (by omega)
      have hg_gt1 : 1 < g := by omega
      have hg_le_d0 : g ≤ d0 := Nat.le_of_dvd (hL_rng d0 hd0_L).1 hg_dvd_d0
      have hg_lt_v : g < v := by have := (hL_rng d0 hd0_L).2; omega
      -- Every `d ∈ nonUnits` has `g ∣ d` (by minimality of `g` + divisibility chain)!
      have hnu_dvd : ∀ d ∈ nonUnits, g ∣ d := fun d hd => by
        have hd_L : d ∈ L := (List.mem_filter.mp hd).1
        have hmem : Nat.gcd d v ∈ gset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
        have hgle : g ≤ Nat.gcd d v := Finset.min'_le gset _ hmem
        rcases hL_chain d0 hd0_L d hd_L with h1 | h2
        · rw [hd0_g] at h1; exact h1.trans (Nat.gcd_dvd_left d v)
        · rw [hd0_g] at h2
          have hle2 : Nat.gcd d v ≤ g := Nat.le_of_dvd hg_pos h2
          have heq : Nat.gcd d v = g := le_antisymm hle2 hgle
          exact heq ▸ Nat.gcd_dvd_left d v
      -- Therefore `nonUnits = L.filter (fun d => decide (g ∣ d))`!
      have hnu_eq_filt : nonUnits = L.filter fun d => decide (g ∣ d) := by
        refine List.filter_congr fun d hd => ?_
        by_cases hgd : g ∣ d
        · have hne1 : Nat.gcd d v ≠ 1 := fun h1 => by
            have := Nat.dvd_gcd hgd hg_dvd_v; rw [h1] at this; have := Nat.le_of_dvd (by omega) this; omega
          simp [hgd, hne1]
        · have h1 : Nat.gcd d v = 1 := by
            by_contra hne1
            exact hgd (hnu_dvd d (List.mem_filter.mpr ⟨hd, by simp [hne1]⟩))
          simp [hgd, h1]
      -- `v = g * w` with `g, w` odd, `1 < g`, `1 < w < v`:
      let w : ℕ := v / g
      have hgw : g * w = v := Nat.mul_div_cancel' hg_dvd_v
      have hg_odd : g % 2 = 1 := by
        by_contra hev
        have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
        have h2v : 2 ∣ v := h2g.trans hg_dvd_v
        omega
      have hw_odd : w % 2 = 1 := by
        by_contra hev
        have h2w : 2 ∣ w := Nat.dvd_of_mod_eq_zero (by omega)
        have h2v : 2 ∣ v := h2w.trans ⟨g, by linarith⟩
        omega
      have hw_gt1 : 1 < w := by nlinarith
      have hw_lt_v : w < v := by nlinarith
      set nw : ℕ := (w - 1) / 2
      have hw_eq : w = 2 * nw + 1 := by omega
      -- Admissibility at `g`: `nonUnits.length ≤ (v - g) / 2 = g * nw`:
      have hT_eq : (v - g) / 2 = g * nw := by
        have h1 : v - g = 2 * (g * nw) := by
          have hv_eq : v = g * (2 * nw + 1) := by rw [← hgw, hw_eq]
          have hmul : g * (2 * nw + 1) = 2 * (g * nw) + g := by ring
          omega
        rw [h1, Nat.mul_div_right _ (by omega)]
      have hnu_le : nonUnits.length ≤ g * nw := by
        rw [hnu_eq_filt, ← hT_eq]; exact hL_adm g hg_dvd_v hg_gt1
      -- Split `L` into `nonUnits ++ units` (up to permutation):
      have hL_split : (nonUnits ++ units).Perm L := by
        have hperm := list_perm_filter_append_filter_not (fun d => decide (Nat.gcd d v ≠ 1)) L
        have hnot : (L.filter fun d => !decide (Nat.gcd d v ≠ 1)) = units := by
          refine List.filter_congr fun d _ => ?_; simp
        simpa [nonUnits, hnot] using hperm
      have hlen_sum : nonUnits.length + units.length = n := by
        have := hL_split.length_eq; simpa [List.length_append, hL_len] using this
      set k : ℕ := g * nw - nonUnits.length
      have hk_le_u : k + (g - 1) / 2 = units.length := by
        have hg_2 : g = 2 * ((g - 1) / 2) + 1 := by omega
        have hn_eq : n = g * nw + (g - 1) / 2 := by
          have h1 : 2 * n + 1 = 2 * (g * nw + (g - 1) / 2) + 1 := by
            calc 2 * n + 1 = g * w := hv.symm.trans hgw.symm
              _ = g * (2 * nw + 1) := by rw [hw_eq]
              _ = 2 * (g * nw) + g := by ring
              _ = 2 * (g * nw + (g - 1) / 2) + 1 := by omega
          omega
        omega
      let outU : List ℕ := units.take k
      let keepU : List ℕ := units.drop k
      have hout_len : outU.length = k := by simp [outU]; omega
      have hkeep_len : keepU.length = (g - 1) / 2 := by simp [keepU]; omega
      have hu_cat : outU ++ keepU = units := List.take_append_drop k units
      -- Form `A = (nonUnits.map (· / g)) ++ replicate k 1` of exact length `g * nw`:
      let A : List ℕ := nonUnits.map (· / g) ++ List.replicate k 1
      have hA_len : A.length = g * nw := by simp [A]; omega
      have hA_rng : ∀ q ∈ A, 1 ≤ q ∧ q ≤ nw := fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · obtain ⟨d, hd_nu, rfl⟩ := List.mem_map.mp h1
          have hd_L := (List.mem_filter.mp hd_nu).1
          have hgd := hnu_dvd d hd_nu
          have hmul : g * (d / g) = d := Nat.mul_div_cancel' hgd
          have hd_lo := (hL_rng d hd_L).1
          have hd_hi := (hL_rng d hd_L).2
          constructor
          · exact Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hmul; omega
          · nlinarith
        · have h1 := (List.mem_replicate.mp h2).2
          subst h1; omega
      -- Divisibility chain on `A` modulo `w`:
      have hA_chain : ∀ a ∈ A, ∀ b ∈ A, Nat.gcd a w ∣ Nat.gcd b w ∨ Nat.gcd b w ∣ Nat.gcd a w := by
        intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_append.mp hb with hb1 | hb2
          · obtain ⟨da, hda, rfl⟩ := List.mem_map.mp ha1
            obtain ⟨db, hdb, rfl⟩ := List.mem_map.mp hb1
            have hda_L := (List.mem_filter.mp hda).1
            have hdb_L := (List.mem_filter.mp hdb).1
            have hga : g * (da / g) = da := Nat.mul_div_cancel' (hnu_dvd da hda)
            have hgb : g * (db / g) = db := Nat.mul_div_cancel' (hnu_dvd db hdb)
            have hgda : Nat.gcd da v = g * Nat.gcd (da / g) w := by
              conv_lhs => rw [← hga, ← hgw]
              exact Nat.gcd_mul_left g (da / g) w
            have hgdb : Nat.gcd db v = g * Nat.gcd (db / g) w := by
              conv_lhs => rw [← hgb, ← hgw]
              exact Nat.gcd_mul_left g (db / g) w
            rcases hL_chain da hda_L db hdb_L with h1 | h2
            · left; rw [hgda, hgdb] at h1; exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
            · right; rw [hgda, hgdb] at h2; exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h2
          · rw [(List.mem_replicate.mp hb2).2, Nat.gcd_one_left]; exact Or.inr (one_dvd _)
        · rw [(List.mem_replicate.mp ha2).2, Nat.gcd_one_left]; exact Or.inl (one_dvd _)
      -- Sort `A` in descending order of `Nat.gcd · w`:
      let leGcd : ℕ → ℕ → Bool := fun x y => decide (Nat.gcd y w ≤ Nat.gcd x w)
      let As : List ℕ := A.mergeSort leGcd
      have hAs_perm : As.Perm A := List.mergeSort_perm A leGcd
      have hAs_len : As.length = g * nw := hAs_perm.length_eq.trans hA_len
      have hAs_sorted : As.Pairwise (fun x y => leGcd x y = true) :=
        List.pairwise_mergeSort (le := leGcd)
          (fun a b c hab hbc => by
            simp only [leGcd, decide_eq_true_eq] at hab hbc ⊢; omega)
          (fun a b => by
            simp only [leGcd, Bool.or_eq_true, decide_eq_true_eq]; omega) A
      -- Deal `As` round-robin into `g` buckets `Bs r` of length `nw`:
      let Bs : Fin g → List ℕ := fun r =>
        List.ofFn fun t : Fin nw => As.get ⟨r.1 + g * t.1, by rw [hAs_len]; nlinarith [r.2, t.2]⟩
      -- Every element of `Bs r` is in `A`:
      have hBs_mem : ∀ r q, q ∈ Bs r → q ∈ A := fun r q hq => by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
        exact hAs_perm.subset (List.get_mem As _)
      -- Admissibility of each bucket `Bs r` at order `w`:
      have hBs_adm : ∀ r : Fin g, ∀ e : ℕ, e ∣ w → 1 < e →
          ((Bs r).filter fun q => decide (e ∣ q)).length ≤ (w - e) / 2 := by
        intro r e hew he1
        -- Total multiples of `e` in `A` is `≤ g * ((w - e) / 2)`:
        have hM_le : (As.filter fun q => decide (e ∣ q)).length ≤ g * ((w - e) / 2) := by
          rw [(hAs_perm.filter _).length_eq]
          simp only [A, List.filter_append, List.length_append]
          have hrep0 : ((List.replicate k 1).filter fun q => decide (e ∣ q)) = [] := by
            refine List.filter_eq_nil_iff.mpr fun q hq => ?_
            have h1 := (List.mem_replicate.mp hq).2
            subst h1; simp only [decide_eq_true_eq]
            intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
          rw [hrep0, List.length_nil, add_zero]
          have hge_dvd : g * e ∣ v := by rw [← hgw]; exact Nat.mul_dvd_mul_left g hew
          have hge_gt1 : 1 < g * e := by nlinarith
          have hmap_filt : ((nonUnits.map (· / g)).filter fun q => decide (e ∣ q)).length =
              (nonUnits.filter fun d => decide (g * e ∣ d)).length := by
            rw [List.filter_map, List.length_map]
            congr 1
            refine List.filter_congr fun d hd => ?_
            have hgd := hnu_dvd d hd
            simp only [Function.comp_def, decide_eq_decide]
            constructor
            · rintro ⟨c, hc⟩
              refine ⟨c, ?_⟩
              calc d = g * (d / g) := (Nat.mul_div_cancel' hgd).symm
                _ = g * (e * c) := by rw [hc]
                _ = g * e * c := (mul_assoc g e c).symm
            · rintro ⟨c, hc⟩
              refine ⟨c, ?_⟩
              have hmul : g * (d / g) = g * (e * c) := by
                rw [Nat.mul_div_cancel' hgd, hc, mul_assoc]
              exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
          have hsub_le : (nonUnits.filter fun d => decide (g * e ∣ d)).length ≤
              (L.filter fun d => decide (g * e ∣ d)).length := by
            rw [hnu_eq_filt, List.filter_filter]
            have heq : (L.filter fun d => decide (g * e ∣ d) && decide (g ∣ d)) =
                L.filter fun d => decide (g * e ∣ d) := by
              refine List.filter_congr fun d _ => ?_
              by_cases h1 : g * e ∣ d
              · have h2 : g ∣ d := (dvd_mul_right g e).trans h1
                simp [h1, h2]
              · simp [h1]
            rw [heq]
          have hadm_ge := hL_adm (g * e) hge_dvd hge_gt1
          have hdiv_eq : (v - g * e) / 2 = g * ((w - e) / 2) := by
            have he_odd : e % 2 = 1 := by
              by_contra hev
              have h2e : 2 ∣ e := Nat.dvd_of_mod_eq_zero (by omega)
              have h2w : 2 ∣ w := h2e.trans hew
              omega
            have hwe2 : w - e = 2 * ((w - e) / 2) := by omega
            have hgw_sub : v - g * e = 2 * (g * ((w - e) / 2)) := by
              calc v - g * e = g * w - g * e := by rw [hgw]
                _ = g * (w - e) := (Nat.mul_sub_left_distrib g w e).symm
                _ = g * (2 * ((w - e) / 2)) := by conv_lhs => rw [hwe2]
                _ = 2 * (g * ((w - e) / 2)) := by ring
            rw [hgw_sub, Nat.mul_div_right _ (by omega)]
          omega
        exact roundRobin_bucket_adm hg_pos (by omega) hew As hAs_len hAs_sorted
          (fun a ha b hb => hA_chain a (hAs_perm.subset ha) b (hAs_perm.subset hb)) hM_le r
      -- Apply strong induction hypothesis at `w < v` to every bucket `Bs r`!
      have hIH_r : ∀ r : Fin g, ∃ μr : Equiv.Perm (ZMod (2 * nw + 1)),
          μr * μr = 1 ∧
          (∀ z, μr z = z ↔ z = 0) ∧
          doubleLengths (2 * nw + 1) μr = (Bs r : Multiset ℕ) + (Bs r : Multiset ℕ) := fun r =>
        ih w hw_lt_v nw hw_eq (Bs r) (by simp [Bs])
          (fun q hq => hA_rng q (hBs_mem r q hq))
          (hBs_adm r)
          (fun a ha b hb => hA_chain a (hBs_mem r a ha) b (hBs_mem r b hb))
      choose μs hμs_inv hμs_holes hμs_dbl using hIH_r
      -- Embed the `g` cosets (order `2 * nw + 1 = w`) into `ZMod (2 * n + 1)` and bridge `{1, ..., g - 1}`!
      obtain ⟨μ_emb, hμe_inv, hμe_holes, hμe_dbl⟩ :=
        coset_embed_near1Factor hg_odd (show (2 * nw + 1) % 2 = 1 by omega) hg_gt1
          (show 1 < 2 * nw + 1 by omega) (show g * (2 * nw + 1) = 2 * n + 1 by rw [← hw_eq, hgw, hv])
          Bs μs hμs_inv hμs_holes hμs_dbl
      -- Show the bind of `Bs r` equals `As` (hence `A`!) as multisets:
      have hbind_Bs : (Finset.univ.val.bind fun r : Fin g => (Bs r : Multiset ℕ)) = (A : Multiset ℕ) :=
        (roundRobin_bind_eq hg_pos As hAs_len).trans (Multiset.coe_eq_coe.mpr hAs_perm)
      -- Multiply `hbind_Bs` by `g`: recovers `nonUnits + replicate k g`!
      have hbind_scaled : (Finset.univ.val.bind fun r : Fin g => ((Bs r).map (g * ·) : Multiset ℕ)) =
          (nonUnits : Multiset ℕ) + (List.replicate k g : Multiset ℕ) := by
        have hmb : (Finset.univ.val.bind fun r : Fin g => ((Bs r).map (g * ·) : Multiset ℕ)) =
            (Finset.univ.val.bind fun r : Fin g => (Bs r : Multiset ℕ)).map (g * ·) := by
          rw [Multiset.map_bind]
          refine Multiset.bind_congr fun r _ => ?_
          rw [Multiset.map_coe]
        rw [hmb, hbind_Bs]
        simp only [A, Multiset.map_coe, List.map_append, List.map_map, List.map_replicate, mul_one]
        have hmul_div : nonUnits.map ((g * ·) ∘ (· / g)) = nonUnits := by
          conv_rhs => rw [← List.map_id nonUnits]
          exact List.map_congr_left fun d hd => Nat.mul_div_cancel' (hnu_dvd d hd)
        rw [hmul_div, ← Multiset.coe_add]
      rw [hbind_scaled] at hμe_dbl
      -- Exchange `olds = replicate k g ++ replicate ((g-1)/2) 1` for `news = outU ++ keepU = units`!
      let olds : List ℕ := List.replicate k g ++ List.replicate ((g - 1) / 2) 1
      have hμe_re : doubleLengths (2 * n + 1) μ_emb =
          (olds : Multiset ℕ) + (olds : Multiset ℕ) + ((nonUnits : Multiset ℕ) + (nonUnits : Multiset ℕ)) := by
        rw [hμe_dbl]
        simp only [olds, ← Multiset.coe_add]
        ac_rfl
      have hunits_props : ∀ d ∈ units, 1 ≤ d ∧ d ≤ n ∧ Nat.Coprime d (2 * n + 1) := fun d hd => by
        have hd_L := (List.mem_filter.mp hd).1
        have hcop := of_decide_eq_true (List.mem_filter.mp hd).2
        exact ⟨(hL_rng d hd_L).1, (hL_rng d hd_L).2, hv ▸ hcop⟩
      have holds_len : olds.length = units.length := by
        simp only [olds, List.length_append, List.length_replicate]
        exact hk_le_u
      obtain ⟨h1, μ1, hμ1_inv, hμ1_holes, hμ1_dbl⟩ :=
        exchange_units_multiset olds units holds_len hunits_props μ_emb 0
          ((nonUnits : Multiset ℕ) + (nonUnits : Multiset ℕ)) hμe_inv hμe_holes hμe_re
      obtain ⟨μ, hμ_inv, hholes, hμ_dbl⟩ := center_near1Factor μ1 h1 hμ1_inv hμ1_holes
      have hdbl : doubleLengths (2 * n + 1) μ = (L : Multiset ℕ) + (L : Multiset ℕ) := by
        rw [hμ_dbl, hμ1_dbl]
        have hL_ms : (nonUnits : Multiset ℕ) + (units : Multiset ℕ) = (L : Multiset ℕ) := by
          rw [Multiset.coe_add]; exact Multiset.coe_eq_coe.mpr hL_split
        rw [← hL_ms, add_add_add_comm, add_comm (units : Multiset ℕ) (nonUnits : Multiset ℕ)]
      exact ⟨μ, hμ_inv, hholes, hdbl⟩

/-! ### Section 8: Public Exports of Theorems B+, B (Prime Powers), and C (Single Divisor) -/

/-- **Theorem B+ (Unified Chain-of-Divisors Theorem):**
Pasotti–Pellegrini Conjecture 1.4 holds for EVERY odd `v = 2 * n + 1` and EVERY admissible
multiset `L : Fin n → ℕ` whose gcds `{Nat.gcd (L j) v}` are totally ordered by divisibility. -/
theorem pasotti_pellegrini_divisibility_chain {v n : ℕ} (hv : v = 2 * n + 1) (L : Fin n → ℕ)
    (hL_range : ∀ j : Fin n, 1 ≤ L j ∧ L j ≤ n)
    (hL_adm : ∀ d : ℕ, d ∣ v → (Finset.univ.filter fun j : Fin n => d ∣ L j).card ≤ (v - d) / 2)
    (hL_chain : ∀ i j : Fin n, Nat.gcd (L i) v ∣ Nat.gcd (L j) v ∨ Nat.gcd (L j) v ∣ Nat.gcd (L i) v) :
    ∃ (pairs : Fin n → Fin (2 * n) × Fin (2 * n)),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (v - diff) = L j := by
  have hlist_adm : ∀ e : ℕ, e ∣ v → 1 < e →
      ((List.ofFn L).filter fun d => decide (e ∣ d)).length ≤ (v - e) / 2 := fun e he _ => by
    have hcnt : ((List.ofFn L).filter fun d => decide (e ∣ d)).length =
        (Finset.univ.filter fun j : Fin n => e ∣ L j).card := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← Finset.length_toList]
      have hP : ((List.finRange n).filter fun j => decide (e ∣ L j)).Perm
          (Finset.univ.filter fun j : Fin n => e ∣ L j).toList := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (Finset.nodup_toList _)).mpr fun j => ?_
        simp [List.mem_filter, Finset.mem_toList]
      exact hP.length_eq
    rw [hcnt]; exact hL_adm e he
  obtain ⟨μ, hμ, hholes, hdbl⟩ := exists_near1Factor_divisibility_chain v n hv (List.ofFn L)
    (by simp)
    (fun d hd => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd; exact hL_range j)
    hlist_adm
    (fun a ha b hb => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact hL_chain i j)
  obtain ⟨pairs, hinj, hdiff⟩ := exists_pairs_of_near1Factor L hL_range μ hμ hholes hdbl
  have hdiff' : ∀ j : Fin n,
      (((pairs j).2.succ : ℕ) : ZMod v) = (((pairs j).1.succ : ℕ) : ZMod v) + (L j : ZMod v) ∨
      (((pairs j).1.succ : ℕ) : ZMod v) = (((pairs j).2.succ : ℕ) : ZMod v) + (L j : ZMod v) := by
    subst hv; exact hdiff
  exact ⟨pairs, hinj, cyclic_dist_of_zmod_matching_odd hv L hL_range pairs hdiff'⟩

/-- **Theorem B (Full Pasotti–Pellegrini Conjecture 1.4 for ALL odd prime powers `v = p ^ r`):**
For EVERY odd prime `p`, EVERY `r ≥ 1` (`p ^ r = 2 * n + 1`), and EVERY admissible multiset
`L : Fin n → ℕ` (no unit restriction!), `K_{p ^ r}` admits a near `1`-factor with cyclic
edge-lengths `L`. -/
theorem pasotti_pellegrini_prime_power {p r n : ℕ} (hp : p.Prime)
    (hv : p ^ r = 2 * n + 1) (L : Fin n → ℕ)
    (hL_range : ∀ j : Fin n, 1 ≤ L j ∧ L j ≤ n)
    (hL_adm : ∀ d : ℕ, d ∣ p ^ r → (Finset.univ.filter fun j : Fin n => d ∣ L j).card ≤ (p ^ r - d) / 2) :
    ∃ (pairs : Fin n → Fin (2 * n) × Fin (2 * n)),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (p ^ r - diff) = L j := by
  refine pasotti_pellegrini_divisibility_chain hv L hL_range hL_adm fun i j => ?_
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (L i) (p ^ r))
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (L j) (p ^ r))
  rw [ha, hb]
  rcases le_total a b with hle | hle
  · exact Or.inl (Nat.pow_dvd_pow p hle)
  · exact Or.inr (Nat.pow_dvd_pow p hle)

/-- **Theorem C (Full Pasotti–Pellegrini Conjecture 1.4 for a single divisor `g ∣ v`):**
For EVERY odd `v = 2 * n + 1`, EVERY divisor `g ∣ v`, and EVERY admissible multiset `L : Fin n → ℕ`
whose entries all satisfy `Nat.gcd (L j) v = 1 ∨ Nat.gcd (L j) v = g`, `K_v` admits a near
`1`-factor with cyclic edge-lengths `L`. -/
theorem pasotti_pellegrini_single_divisor {v n g : ℕ} (hv : v = 2 * n + 1) (L : Fin n → ℕ)
    (hL_range : ∀ j : Fin n, 1 ≤ L j ∧ L j ≤ n)
    (hL_adm : ∀ d : ℕ, d ∣ v → (Finset.univ.filter fun j : Fin n => d ∣ L j).card ≤ (v - d) / 2)
    (hL_gcd : ∀ j : Fin n, Nat.gcd (L j) v = 1 ∨ Nat.gcd (L j) v = g) :
    ∃ (pairs : Fin n → Fin (2 * n) × Fin (2 * n)),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (v - diff) = L j := by
  refine pasotti_pellegrini_divisibility_chain hv L hL_range hL_adm fun i j => ?_
  rcases hL_gcd i with hi | hi <;> rcases hL_gcd j with hj | hj
  · rw [hi, hj]; exact Or.inl (dvd_refl 1)
  · rw [hi]; exact Or.inl (one_dvd _)
  · rw [hj]; exact Or.inr (one_dvd _)
  · rw [hi, hj]; exact Or.inl (dvd_refl g)

end BacherPrimePower
