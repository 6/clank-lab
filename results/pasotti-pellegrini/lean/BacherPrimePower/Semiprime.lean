import BacherPrimePower.ReflectionSwitch
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Full Pasotti–Pellegrini Conjecture (Sufficiency) for All Odd Semiprimes `v = p * q`

This file proves the sufficiency direction (the open direction) of the Pasotti–Pellegrini (2016)
odd-order near `1`-factor conjecture (Conjecture 1.4 in Kovács, *Ars Math. Contemp.* 26 (2026),
#P1.05; Conjecture 2 in Meszka–Pasotti–Pellegrini, *Discrete Math.* 347 (2024)) for **every**
odd semiprime `v = p * q` (`p, q` odd primes, equal or distinct — including all mixed-gcd
multisets containing multiples of both `p` and `q`!).

## Main Theorems

1. **`component_reflect_switch`:** General component reflection along the `τ = ρ * μ` orbit of
   any hole `t` with `ρ t ≠ t`, moving either `{t} ↦ {c - t}` (odd orbit) or `{t, w} ↦ {c - t, c - w}`
   (even orbit) while preserving `doubleLengths`.
2. **`matching_interval_holes` (FSML / Undirected Matching Interval-Hole Theorem):**
   Adapts Hou–Hu–Wang (`arXiv:2612.18393`, Lemmas 3.2–3.3) to undirected partial matchings on
   `ZMod (2 * h + 1)`: any partial matching with `s` holes can be transformed (preserving all edge
   lengths) so its hole set contains the cyclic interval `{0, 1, ..., (s - 1) / 2}`.
3. **`exists_near1Factor_of_partial_nonunits` (Complete Unit-Elimination Reduction):**
   For every odd `v = 2 * n + 1`, a multiset `L` of size `n` admits a near `1`-factor iff its
   non-unit submultiset admits a partial matching in `ZMod v`.
4. **`pasotti_pellegrini_semiprime` (Theorem SP):**
   For every pair of odd primes `p, q` (`p * q = 2 * n + 1`) and every admissible multiset
   `L : Fin n → ℕ`, `K_{p * q}` admits a near `1`-factor with cyclic edge-lengths `L`.

## Attribution

- Reflection switching on directed partial permutations and the quadratic interval-hole potential
  `Φ(j, f) = 2 F(T) + j^2` are due to J. Hou, C. Hu, and H. Wang (`arXiv:2612.18393`, Lemmas
  3.1–3.3); see also Di–Peng (`arXiv:2612.26628`).
-/

namespace BacherPrimePower

/-! ### Section 1: Component Reflection Switch from Any Hole `t` -/

/-- General component reflection switch starting from a hole `t` of an involution `μ` on
`ZMod (2 * h + 1)` with `c - t ≠ t` and `c - t` not a hole of `μ`. Reflecting the `⟨ρ, μ⟩`-orbit
`K` of `t` preserves `doubleLengths` and either:
- (Case 1, odd orbit) replaces `{t}` by `{c - t}`, leaving all other holes unchanged; or
- (Case 2, even orbit) replaces `{t, w}` by `{c - t, c - w}` for a unique second hole `w ≠ t` in `K`,
  with `c - w ≠ t`, `c - w ≠ w`, `c - w ≠ c - t`, and `μ (c - w) ≠ c - w`. -/
theorem component_reflect_switch {h : ℕ} (μ : Equiv.Perm (ZMod (2 * h + 1))) (hμ : μ * μ = 1)
    (c t : ZMod (2 * h + 1)) (ht_fix : μ t = t) (hct_ne : c - t ≠ t)
    (hct_not_hole : μ (c - t) ≠ c - t) :
    ∃ μ' : Equiv.Perm (ZMod (2 * h + 1)),
      μ' * μ' = 1 ∧
      doubleLengths (2 * h + 1) μ' = doubleLengths (2 * h + 1) μ ∧
      ((∀ x, μ' x = x ↔ x = c - t ∨ (x ≠ t ∧ μ x = x)) ∨
       (∃ w : ZMod (2 * h + 1),
         w ≠ t ∧ μ w = w ∧
         c - w ≠ t ∧ c - w ≠ w ∧ c - w ≠ c - t ∧ μ (c - w) ≠ c - w ∧
         (∀ x, μ' x = x ↔ x = c - t ∨ x = c - w ∨ (x ≠ t ∧ x ≠ w ∧ μ x = x)))) := by
  let v := 2 * h + 1
  let ρ : Equiv.Perm (ZMod v) := reflectPerm v c
  have hρ : ρ * ρ = 1 := reflectPerm_mul_self v c
  have hρ_inv : ∀ x, ρ (ρ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hρ x; simpa using this
  have hμ_inv : ∀ x, μ (μ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hμ x; simpa using this
  let τ : Equiv.Perm (ZMod v) := ρ * μ
  have hτ_inv : τ⁻¹ = μ * ρ := by
    rw [inv_eq_iff_mul_eq_one]
    calc (ρ * μ) * (μ * ρ) = ρ * (μ * μ) * ρ := by group
      _ = ρ * 1 * ρ := by rw [hμ]
      _ = 1 := by simp [hρ]
  have hτ_t : τ t = ρ t := by simp [τ, Equiv.Perm.mul_apply, ht_fix]
  have hconj : ∀ k : ℕ, ρ ((τ ^ k) t) = (τ⁻¹ ^ k) (ρ t) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : ∀ y, ρ (τ y) = τ⁻¹ (ρ y) := fun y => by
        simp [τ, hτ_inv, Equiv.Perm.mul_apply, hρ_inv]
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, pow_succ', Equiv.Perm.mul_apply]
  have hexL : ∃ m : ℕ, 0 < m ∧ (τ ^ m) t = t := by
    refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
    rw [pow_orderOf_eq_one]; rfl
  classical
  let L : ℕ := Nat.find hexL
  have hL_pos : 0 < L := (Nat.find_spec hexL).1
  have hL_fix : (τ ^ L) t = t := (Nat.find_spec hexL).2
  have hL_min : ∀ m : ℕ, 0 < m → m < L → (τ ^ m) t ≠ t := fun m hm hlt h =>
    Nat.find_min hexL hlt ⟨hm, h⟩
  have hL_gt1 : 1 < L := by
    by_contra hle
    have hL1 : L = 1 := by omega
    rw [hL1, pow_one, hτ_t] at hL_fix
    exact hct_ne hL_fix
  have hL_gt2 : 2 < L := by
    by_contra hle
    have hL2 : L = 2 := by omega
    have h2 : (τ ^ 2) t = t := hL2 ▸ hL_fix
    have hstep : (τ ^ 2) t = ρ (μ (ρ t)) := by
      rw [pow_two, Equiv.Perm.mul_apply, hτ_t]; rfl
    rw [hstep] at h2
    have h3 : μ (ρ t) = ρ t := by
      have := congrArg ρ h2
      simpa [hρ_inv] using this
    exact hct_not_hole h3
  have hinv_eq : ∀ k : ℕ, k ≤ L → (τ⁻¹ ^ k) t = (τ ^ (L - k)) t := fun k hk => by
    apply (τ ^ k).injective
    have h1 : (τ ^ k) ((τ⁻¹ ^ k) t) = t := by
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
    have h2 : (τ ^ k) ((τ ^ (L - k)) t) = t := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hL_fix]
    rw [h1, h2]
  have hρ_pow : ∀ k : ℕ, k < L → ρ ((τ ^ k) t) = (τ ^ (if k = 0 then 1 else L + 1 - k)) t := by
    intro k hk
    rw [hconj k, ← hτ_t]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]
      have hk1 : k = (k - 1) + 1 := by omega
      have h1 : (τ⁻¹ ^ k) (τ t) = (τ⁻¹ ^ (k - 1)) t := by
        have hinv_t : τ⁻¹ (τ t) = t := by
          change (τ⁻¹ * τ) t = t; rw [inv_mul_cancel, Equiv.Perm.one_apply]
        conv_lhs => rw [hk1, pow_succ, Equiv.Perm.mul_apply, hinv_t]
      rw [h1, hinv_eq (k - 1) (by omega)]
      congr 2; omega
  have hτ_inj : ∀ k₁ k₂ : ℕ, k₁ < L → k₂ < L → (τ ^ k₁) t = (τ ^ k₂) t → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h0 : (τ ^ (k₂ - k₁)) t = t := by
        apply (τ ^ k₁).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
      exact hL_min (k₂ - k₁) (by omega) (by omega) h0
    · have h0 : (τ ^ (k₁ - k₂)) t = t := by
        apply (τ ^ k₂).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq.symm]
      exact hL_min (k₁ - k₂) (by omega) (by omega) h0
  let K : Finset (ZMod v) := (Finset.range L).image fun k => (τ ^ k) t
  have hρ_K : ∀ x ∈ K, ρ x ∈ K := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    rw [hρ_pow k hk]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hk1 : k = 1
      · subst hk1; simp only [one_ne_zero, ↓reduceIte, show L + 1 - 1 = L by omega, hL_fix]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, by simp⟩
      · simp only [hk0, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨L + 1 - k, Finset.mem_range.mpr (by omega), rfl⟩
  have hμ_K : ∀ x ∈ K, μ x ∈ K := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    have hμ_eq : μ ((τ ^ k) t) = ρ ((τ ^ (k + 1)) t) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp [τ, Equiv.Perm.mul_apply, hρ_inv]
    rw [hμ_eq]
    by_cases hk1 : k + 1 = L
    · rw [hk1, hL_fix]
      exact hρ_K t (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, by simp⟩)
    · exact hρ_K _ (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩)
  -- Characterize fixed points of `μ` inside `K`:
  have hμ_fix_K : ∀ k : ℕ, k < L → (μ ((τ ^ k) t) = (τ ^ k) t ↔ k = 0 ∨ 2 * k = L) := by
    intro k hk
    have hμ_eq : μ ((τ ^ k) t) = ρ ((τ ^ (k + 1)) t) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp [τ, Equiv.Perm.mul_apply, hρ_inv]
    rw [hμ_eq]
    by_cases hk1 : k + 1 = L
    · rw [hk1, hL_fix, ← hτ_t]
      constructor
      · intro h
        have := hτ_inj 1 k (by omega) hk (by simpa using h)
        omega
      · intro h; omega
    · rw [hρ_pow (k + 1) (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hlt2 : L + 1 - (k + 1) = L - k := by omega
      rw [hlt2]
      by_cases hk0 : k = 0
      · subst hk0; simp [hL_fix]
      · constructor
        · intro h
          have heq := hτ_inj (L - k) k (by omega) hk h
          right; omega
        · rintro (rfl | h2k)
          · exact absurd rfl hk0
          · congr 2; omega
  -- Define `φ = ρ` on `K`, `id` outside `K`, and `μ' = φ * μ * φ`:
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
  have hfix_iff : ∀ x, μ' x = x ↔ μ (φ x) = φ x := fun x => by
    constructor
    · intro h1
      have h2 := congrArg φ h1
      change φ (φ (μ (φ x))) = φ x at h2
      rwa [hφ_apply] at h2
    · intro h1
      change φ (μ (φ x)) = x
      rw [h1, hφ_apply]
  have ht_mem : t ∈ K := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, by simp⟩
  have hct_mem : c - t ∈ K := hρ_K t ht_mem
  refine ⟨μ', hμ'_inv, hlen_eq, ?_⟩
  rcases Nat.even_or_odd L with ⟨m, hm⟩ | ⟨r, hr⟩
  · -- EVEN `L = 2 * m`: second hole `w = (τ ^ m) t`!
    right
    let w : ZMod v := (τ ^ m) t
    have hm_gt1 : 1 < m := by omega
    have hw_mem : w ∈ K := Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
    have hcw_mem : c - w ∈ K := hρ_K w hw_mem
    have hw_ne_t : w ≠ t := fun h => by
      have := hτ_inj m 0 (by omega) hL_pos (by simpa [w] using h); omega
    have hw_fix : μ w = w := (hμ_fix_K m (by omega)).mpr (Or.inr (by omega))
    have hcw_eq : c - w = (τ ^ (m + 1)) t := by
      have h1 := hρ_pow m (by omega)
      simp only [show m ≠ 0 by omega, ↓reduceIte, show L + 1 - m = m + 1 by omega] at h1
      exact h1
    have hcw_ne_t : c - w ≠ t := by
      rw [hcw_eq]; intro h
      have := hτ_inj (m + 1) 0 (by omega) hL_pos (by simpa using h); omega
    have hcw_ne_w : c - w ≠ w := by
      rw [hcw_eq]; intro h
      have := hτ_inj (m + 1) m (by omega) (by omega) h; omega
    have hcw_ne_ct : c - w ≠ c - t := fun h => hw_ne_t (by linear_combination -h)
    have hcw_not_hole : μ (c - w) ≠ c - w := by
      intro h
      rw [hcw_eq, hμ_fix_K (m + 1) (by omega)] at h; omega
    refine ⟨w, hw_ne_t, hw_fix, hcw_ne_t, hcw_ne_w, hcw_ne_ct, hcw_not_hole, fun x => ?_⟩
    rw [hfix_iff]
    by_cases hx : x ∈ K
    · have hφx : φ x = c - x := by simp [φ, φ_fn, hx, ρ]
      rw [hφx]
      have hcx_K : c - x ∈ K := hρ_K x hx
      obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hcx_K
      rw [Finset.mem_range] at hk
      rw [← hkeq, hμ_fix_K k hk]
      constructor
      · rintro (rfl | h2k)
        · left; simp only [pow_zero, Equiv.Perm.one_apply] at hkeq; linear_combination hkeq
        · right; left
          have hkm : k = m := by omega
          subst hkm; linear_combination hkeq
      · rintro (rfl | rfl | ⟨hxt, hxw, hμx⟩)
        · left; apply hτ_inj k 0 hk hL_pos; simp [hkeq]
        · right
          have : k = m := hτ_inj k m hk (by omega) (by simpa [w] using hkeq)
          omega
        · exfalso
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hj
          rcases (hμ_fix_K j hj).mp hμx with rfl | h2j
          · exact hxt (by simp)
          · exact hxw (by simp [w, show j = m by omega])
    · have hφx : φ x = x := by simp [φ, φ_fn, hx]
      rw [hφx]
      have hx1 : x ≠ t := fun h => hx (h ▸ ht_mem)
      have hx2 : x ≠ w := fun h => hx (h ▸ hw_mem)
      have hx3 : x ≠ c - t := fun h => hx (h ▸ hct_mem)
      have hx4 : x ≠ c - w := fun h => hx (h ▸ hcw_mem)
      simp [hx1, hx2, hx3, hx4]
  · -- ODD `L = 2 * r + 1`: `t` is the UNIQUE hole in `K`!
    left
    intro x
    rw [hfix_iff]
    by_cases hx : x ∈ K
    · have hφx : φ x = c - x := by simp [φ, φ_fn, hx, ρ]
      rw [hφx]
      have hcx_K : c - x ∈ K := hρ_K x hx
      obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hcx_K
      rw [Finset.mem_range] at hk
      rw [← hkeq, hμ_fix_K k hk]
      constructor
      · rintro (rfl | h2k)
        · left; simp only [pow_zero, Equiv.Perm.one_apply] at hkeq; linear_combination hkeq
        · omega
      · rintro (rfl | ⟨hxt, hμx⟩)
        · left; apply hτ_inj k 0 hk hL_pos; simp [hkeq]
        · exfalso
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hj
          rcases (hμ_fix_K j hj).mp hμx with rfl | h2j
          · exact hxt (by simp)
          · omega
    · have hφx : φ x = x := by simp [φ, φ_fn, hx]
      rw [hφx]
      have hx1 : x ≠ t := fun h => hx (h ▸ ht_mem)
      have hx2 : x ≠ c - t := fun h => hx (h ▸ hct_mem)
      simp [hx1, hx2]

/-! ### Section 2: Hou–Hu–Wang Lemma 3.2 and Matching Interval-Hole Theorem (FSML) -/

/-- Twice the Hou–Hu–Wang weighted sum `2 F(T) = 2 ∑_{u ∈ T} u + ∑_{u ≠ v ∈ T} min(u, v)`
on a finite set `T : Finset ℕ`. -/
def twoWeightedSum (T : Finset ℕ) : ℕ :=
  2 * T.sum id + T.offDiag.sum fun p => min p.1 p.2

/-- **Hou–Hu–Wang Lemma 3.2 (in integer form on `twoWeightedSum`):**
Replacing `x ∈ T` (which has `j - 1` elements of `T` strictly larger than `x`, so `j = 1 + #{u ∈ T : x < u}`)
by `y ∉ T` with `d = (y : ℤ) - x` satisfies
`(twoWeightedSum ((T.erase x).insert y) : ℤ) - twoWeightedSum T ≥ 2 * j * d - |d| * (|d| - 1)`. -/
lemma twoWeightedSum_replace_ge (T : Finset ℕ) {x y : ℕ} (hx : x ∈ T) (hy : y ∉ T) :
    let j : ℤ := 1 + ((T.filter (x < ·)).card : ℤ)
    let d : ℤ := (y : ℤ) - (x : ℤ)
    (twoWeightedSum (insert y (T.erase x)) : ℤ) - (twoWeightedSum T : ℤ) ≥
      2 * j * d - |d| * (|d| - 1) := by
  intro j d
  let S := T.erase x
  have hxS : x ∉ S := Finset.notMem_erase x T
  have hyS : y ∉ S := fun h => hy (Finset.mem_of_mem_erase h)
  have hT_eq : T = insert x S := (Finset.insert_erase hx).symm
  -- Helper: `twoWeightedSum (insert a S) = twoWeightedSum S + 2 * a + 2 * ∑_{u ∈ S} min(a, u)` for `a ∉ S`:
  have h_ins : ∀ (a : ℕ), a ∉ S →
      twoWeightedSum (insert a S) = twoWeightedSum S + 2 * a + 2 * S.sum (fun u => min a u) := by
    intro a ha
    unfold twoWeightedSum
    have hsum1 : (insert a S).sum id = a + S.sum id := Finset.sum_insert ha
    have hoff : (insert a S).offDiag =
        S.offDiag ∪ (S.image fun u => (a, u)) ∪ (S.image fun u => (u, a)) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hq, hne⟩
        rcases hp with rfl | hpS
        · rcases hq with rfl | hqS
          · exact absurd rfl hne
          · left; right; exact ⟨q, hqS, rfl, rfl⟩
        · rcases hq with rfl | hqS
          · right; exact ⟨p, hpS, rfl, rfl⟩
          · left; left; exact ⟨hpS, hqS, hne⟩
      · rintro ((⟨hpS, hqS, hne⟩ | ⟨u, huS, rfl, rfl⟩) | ⟨u, huS, rfl, rfl⟩)
        · exact ⟨Or.inr hpS, Or.inr hqS, hne⟩
        · exact ⟨Or.inl rfl, Or.inr huS, fun h => ha (h ▸ huS)⟩
        · exact ⟨Or.inr huS, Or.inl rfl, fun h => ha (h ▸ huS)⟩
    have hdisj1 : Disjoint S.offDiag (S.image fun u => (a, u)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp2
      exact ha (Finset.mem_offDiag.mp hp1).1
    have hdisj2 : Disjoint (S.offDiag ∪ S.image fun u => (a, u)) (S.image fun u => (u, a)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hp2
      rcases Finset.mem_union.mp hp1 with h1 | h2
      · exact ha (Finset.mem_offDiag.mp h1).2.1
      · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h2
        have : u = a := (Prod.mk.inj hv).1.symm
        exact ha (this ▸ huS)
    have hsum2 : (insert a S).offDiag.sum (fun p => min p.1 p.2) =
        S.offDiag.sum (fun p => min p.1 p.2) + 2 * S.sum (fun u => min a u) := by
      rw [hoff, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
        Finset.sum_image (fun u1 _ u2 _ h => (Prod.mk.inj h).2),
        Finset.sum_image (fun u1 _ u2 _ h => (Prod.mk.inj h).1)]
      have hcomm : S.sum (fun u => min u a) = S.sum (fun u => min a u) :=
        Finset.sum_congr rfl fun u _ => min_comm u a
      dsimp only; rw [hcomm]; omega
    rw [hsum1, hsum2]; omega
  rw [h_ins y hyS]
  conv_lhs => rw [hT_eq, h_ins x hxS]
  -- Cancel `twoWeightedSum S`:
  have hdiff : ((twoWeightedSum S + 2 * y + 2 * S.sum (fun u => min y u) : ℕ) : ℤ) -
      ((twoWeightedSum S + 2 * x + 2 * S.sum (fun u => min x u) : ℕ) : ℤ) =
      2 * d + 2 * S.sum (fun u => ((min y u : ℕ) : ℤ) - ((min x u : ℕ) : ℤ)) := by
    push_cast
    rw [Finset.sum_sub_distrib]
    dsimp only [d]; ring
  rw [hdiff]
  -- Partition `S` into `{u > x}`, `{u < x}`, and compare termwise!
  let U := S.filter fun u => min x y < u ∧ u < max x y
  have hfilter_eq : (T.filter (x < ·)) = S.filter (x < ·) := by
    ext u; simp only [S, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨huT, hlt⟩; exact ⟨⟨by omega, huT⟩, hlt⟩
    · rintro ⟨⟨_, huT⟩, hlt⟩; exact ⟨huT, hlt⟩
  have hterm : ∀ u ∈ S,
      ((min y u : ℕ) : ℤ) - ((min x u : ℕ) : ℤ) =
        (if x < u then d else 0) - (if u ∈ U then (|((y : ℤ) - (u : ℤ))| : ℤ) else 0) := by
    intro u huS
    have hux : u ≠ x := fun h => hxS (h ▸ huS)
    have huy : u ≠ y := fun h => hyS (h ▸ huS)
    simp only [U, Finset.mem_filter, huS, true_and]
    by_cases hxy : x ≤ y
    · have hmin : min x y = x := min_eq_left hxy
      have hmax : max x y = y := max_eq_right hxy
      rw [hmin, hmax]
      by_cases h1 : y ≤ u
      · rw [min_eq_left h1, min_eq_left (show x ≤ u by omega)]
        split_ifs <;> omega
      · by_cases h2 : x < u
        · rw [min_eq_right (show u ≤ y by omega), min_eq_left (show x ≤ u by omega)]
          have habs : |((y : ℤ) - (u : ℤ))| = (y : ℤ) - (u : ℤ) := abs_of_nonneg (by omega)
          rw [habs]
          split_ifs <;> omega
        · rw [min_eq_right (show u ≤ y by omega), min_eq_right (show u ≤ x by omega)]
          split_ifs <;> omega
    · have hyx : y ≤ x := by omega
      have hmin : min x y = y := min_eq_right hyx
      have hmax : max x y = x := max_eq_left hyx
      rw [hmin, hmax]
      by_cases h1 : x < u
      · rw [min_eq_left (show y ≤ u by omega), min_eq_left (show x ≤ u by omega)]
        split_ifs <;> omega
      · by_cases h2 : y < u
        · rw [min_eq_left (show y ≤ u by omega), min_eq_right (show u ≤ x by omega)]
          have habs : |((y : ℤ) - (u : ℤ))| = (u : ℤ) - (y : ℤ) := by
            rw [abs_of_neg (by omega)]; ring
          rw [habs]
          split_ifs <;> omega
        · rw [min_eq_right (show u ≤ y by omega), min_eq_right (show u ≤ x by omega)]
          split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hsum_d : S.sum (fun u => if x < u then d else 0) = ((S.filter (x < ·)).card : ℤ) * d := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsum_z : S.sum (fun u => if u ∈ U then |((y : ℤ) - (u : ℤ))| else 0) =
      U.sum (fun u => |((y : ℤ) - (u : ℤ))|) := by
    rw [← Finset.sum_filter]
    congr 1; ext u; simp [U]
  rw [hsum_d, hsum_z, ← hfilter_eq]
  -- Bound `2 * U.sum (fun u => |y - u|) ≤ |d| * (|d| - 1)`:
  let m : ℕ := Int.natAbs d
  have hm_cast : (m : ℤ) = |d| := Int.natCast_natAbs d
  have hz_bound : 2 * U.sum (fun u => |((y : ℤ) - (u : ℤ))|) ≤ |d| * (|d| - 1) := by
    -- Inject `U` into `Finset.Ico 1 m` via `u ↦ Int.natAbs ((y : ℤ) - u)`!
    let f : ℕ → ℕ := fun u => Int.natAbs ((y : ℤ) - (u : ℤ))
    have hf_inj : Set.InjOn f U := by
      intro u1 hu1 u2 hu2 hfeq
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      dsimp only [f] at hfeq
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy] at h1 h2
        omega
      · rw [min_eq_right hyx, max_eq_left hyx] at h1 h2
        omega
    have hf_sub : U.image f ⊆ Finset.range m := by
      intro k hk
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
      have h1 := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_range]
      dsimp only [f, m, d]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy] at h1; omega
      · rw [min_eq_right hyx, max_eq_left hyx] at h1; omega
    have hsum_nat : U.sum f ≤ (Finset.range m).sum id := by
      have himg : (U.image f).sum id = U.sum f := by rw [Finset.sum_image hf_inj]; rfl
      rw [← himg]
      exact Finset.sum_le_sum_of_subset hf_sub
    have hrange_sum : 2 * (Finset.range m).sum id = m * (m - 1) := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases k with
        | zero => simp
        | succ k' => simp only [Nat.add_sub_cancel, id_eq]; ring
    have hU_eq : U.sum (fun u => |((y : ℤ) - (u : ℤ))|) = ((U.sum f : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => (Int.natCast_natAbs _).symm
    rw [hU_eq, ← hm_cast]
    have hnat : 2 * U.sum f ≤ m * (m - 1) := by omega
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0] at hnat ⊢
      have hU0 : U.sum f = 0 := by omega
      rw [hU0]; simp
    · have hcast : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hmpos, Nat.cast_one]
      have hnat_z : (2 : ℤ) * ((U.sum f : ℕ) : ℤ) ≤ ((m * (m - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
      linarith
  have hj_def : j = 1 + ((T.filter (x < ·)).card : ℤ) := rfl
  linarith

/-- Helper: given a `Finset ℕ` `T` and `1 ≤ j ≤ T.card`, there exists `x ∈ T` with
`1 + (T.filter (x < ·)).card = j` (the `j`-th largest element of `T`). -/
private lemma exists_jth_largest (T : Finset ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ T.card) :
    ∃ x ∈ T, 1 + (T.filter (x < ·)).card = j := by
  let emb := T.orderEmbOfFin rfl
  let idx : Fin T.card := ⟨T.card - j, by omega⟩
  refine ⟨emb idx, Finset.orderEmbOfFin_mem T rfl idx, ?_⟩
  have hbij : (T.filter (emb idx < ·)) =
      (Finset.univ.filter fun k : Fin T.card => idx < k).image emb := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyT, hlt⟩
      have hy_range : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hyT
      obtain ⟨k, rfl⟩ := hy_range
      exact ⟨k, emb.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem T rfl k, emb.lt_iff_lt.mpr hk⟩
  rw [hbij, Finset.card_image_of_injective _ emb.injective]
  have hcard : (Finset.univ.filter fun k : Fin T.card => idx < k).card = j - 1 := by
    have hbij2 : (Finset.univ.filter fun k : Fin T.card => idx < k) =
        (Finset.range (j - 1)).attach.image fun r =>
          ⟨T.card - j + 1 + r.1, by have := Finset.mem_range.mp r.2; omega⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.lt_def, idx]
      constructor
      · intro hk
        have hk_lt : k.1 < T.card := k.2
        exact ⟨k.1 - (T.card - j + 1), by omega, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨r, hr, rfl⟩; dsimp only; omega
    rw [hbij2, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)),
      Finset.card_attach, Finset.card_range]
  omega

/-- **Theorem FSML (Undirected Matching Interval-Hole Theorem):**
Let `q = 2 * h + 1` be odd, let `μ₀` be ANY partial matching (`μ₀ * μ₀ = 1`) on `ZMod q` with
`s` holes (`s = (Finset.univ.filter (fun z => μ₀ z = z)).card`), and let `L : ℕ` satisfy
`2 * L - 1 ≤ s` (i.e. `L ≤ (s + 1) / 2`). Then there exists a partial matching `μ` on `ZMod q`
with `doubleLengths q μ = doubleLengths q μ₀` whose fixed points contain `{0, 1, ..., L - 1}`. -/
theorem matching_interval_holes {h L : ℕ} (μ₀ : Equiv.Perm (ZMod (2 * h + 1))) (hμ₀ : μ₀ * μ₀ = 1)
    (hL_bound : 2 * L ≤ (Finset.univ.filter fun z : ZMod (2 * h + 1) => μ₀ z = z).card + 1) :
    ∃ μ : Equiv.Perm (ZMod (2 * h + 1)),
      μ * μ = 1 ∧
      doubleLengths (2 * h + 1) μ = doubleLengths (2 * h + 1) μ₀ ∧
      ∀ i : ℕ, i < L → μ (i : ZMod (2 * h + 1)) = (i : ZMod (2 * h + 1)) := by
  let q := 2 * h + 1
  have hcard_split : ∀ {α : Type} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p],
      (S.filter p).card + (S.filter fun x => ¬ p x).card = S.card := fun S p _ => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  -- Hole finset of a permutation `μ` (both in `ZMod q` and as `ℕ` values in `{0, ..., q - 1}`):
  let holesZ : Equiv.Perm (ZMod q) → Finset (ZMod q) := fun μ => Finset.univ.filter fun z => μ z = z
  let holesN : Equiv.Perm (ZMod q) → Finset ℕ := fun μ => (holesZ μ).image ZMod.val
  let s : ℕ := (holesZ μ₀).card
  have hL_bound' : 2 * L ≤ s + 1 := hL_bound
  -- Every `μ` with `doubleLengths q μ = doubleLengths q μ₀` has the exact same number `s` of holes:
  have hcard_holes : ∀ μ : Equiv.Perm (ZMod q), doubleLengths q μ = doubleLengths q μ₀ →
      (holesZ μ).card = s := fun μ hdbl => by
    have hnon : (Finset.univ.filter fun z : ZMod q => μ z ≠ z).card =
        (Finset.univ.filter fun z : ZMod q => μ₀ z ≠ z).card := by
      have h1 := congrArg Multiset.card hdbl
      simp only [doubleLengths, Multiset.card_map, Finset.card_val] at h1
      exact h1
    have h1 := hcard_split (Finset.univ : Finset (ZMod q)) (fun z : ZMod q => μ z = z)
    have h2 := hcard_split (Finset.univ : Finset (ZMod q)) (fun z : ZMod q => μ₀ z = z)
    change (holesZ μ).card + (Finset.univ.filter fun z : ZMod q => μ z ≠ z).card = _ at h1
    change s + (Finset.univ.filter fun z : ZMod q => μ₀ z ≠ z).card = _ at h2
    omega
  have hcard_holesN : ∀ μ : Equiv.Perm (ZMod q), (holesN μ).card = (holesZ μ).card := fun μ =>
    Finset.card_image_of_injective _ (ZMod.val_injective q)
  -- Finite universe `Ω` of all involutions with the same `doubleLengths`:
  let Ω : Finset (Equiv.Perm (ZMod q)) :=
    Finset.univ.filter fun μ => μ * μ = 1 ∧ doubleLengths q μ = doubleLengths q μ₀
  have hμ₀_Ω : μ₀ ∈ Ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ₀, rfl⟩
  -- Translation preserves `Ω`!
  have htrans_Ω : ∀ μ ∈ Ω, ∀ t : ZMod q,
      translatePerm q t * μ * translatePerm q (-t) ∈ Ω := fun μ hμ t => by
    obtain ⟨_, hinv, hdbl⟩ := Finset.mem_filter.mp hμ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h1 : translatePerm q (-t) * translatePerm q t = 1 := by ext x; simp [translatePerm]
      have h2 : translatePerm q t * translatePerm q (-t) = 1 := by ext x; simp [translatePerm]
      calc (translatePerm q t * μ * translatePerm q (-t)) *
            (translatePerm q t * μ * translatePerm q (-t))
          = translatePerm q t * μ * (translatePerm q (-t) * translatePerm q t) *
            μ * translatePerm q (-t) := by group
        _ = translatePerm q t * (μ * μ) * translatePerm q (-t) := by rw [h1]; group
        _ = 1 := by rw [hinv, mul_one, h2]
    · rw [doubleLengths_translate, hdbl]
  -- Initial interval length function `initLen μ`: largest `b ≤ q` with `{0, ..., b-1} ⊆ holesZ μ`:
  let hasInit (μ : Equiv.Perm (ZMod q)) (b : ℕ) : Prop :=
    ∀ i : ℕ, i < b → μ (i : ZMod q) = (i : ZMod q)
  -- If `L = 0`, `μ₀` works trivially!
  by_cases hL0 : L = 0
  · subst hL0; exact ⟨μ₀, hμ₀, rfl, fun i hi => by omega⟩
  -- Note `s ≥ 2 * L - 1 ≥ 1`, so `μ₀` has at least one hole `h₀`, and translating puts `0` in holes!
  have hs_pos : 0 < s := by omega
  have hex_b1 : ∃ μ ∈ Ω, hasInit μ 1 := by
    obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp hs_pos
    refine ⟨translatePerm q (-h₀) * μ₀ * translatePerm q (-(-h₀)), htrans_Ω μ₀ hμ₀_Ω (-h₀), ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.cast_zero, Equiv.Perm.mul_apply, translatePerm, Equiv.coe_fn_mk, neg_neg, zero_add]
    have hfix : μ₀ h₀ = h₀ := (Finset.mem_filter.mp hh₀).2
    rw [hfix]; ring
  -- Maximize `b ≤ q` such that `∃ μ ∈ Ω, hasInit μ b`:
  let Bset : Finset ℕ := (Finset.range (q + 1)).filter fun b => ∃ μ ∈ Ω, hasInit μ b
  have hBset_ne : Bset.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex_b1⟩⟩
  let b : ℕ := Bset.max' hBset_ne
  have hb_mem : b ∈ Bset := Finset.max'_mem Bset hBset_ne
  have hb_ge1 : 1 ≤ b := Finset.le_max' Bset 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex_b1⟩)
  have hb_le_q : b ≤ q := by have := (Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1); omega
  obtain ⟨μ_init, hμ_init_Ω, hμ_init_b⟩ := (Finset.mem_filter.mp hb_mem).2
  -- If `L ≤ b`, we are DONE!
  by_cases hLb : L ≤ b
  · obtain ⟨_, hinv, hdbl⟩ := Finset.mem_filter.mp hμ_init_Ω
    exact ⟨μ_init, hinv, hdbl, fun i hi => hμ_init_b i (by omega)⟩
  -- Otherwise `b < L`, hence `2 * b + 1 ≤ s` and `b < q`!
  exfalso
  have hb_lt_L : b < L := by omega
  have h2b_lt_s : 2 * b < s := by omega
  have hs_le_q : s ≤ q := by
    have : (holesZ μ₀).card ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
    simpa [ZMod.card] using this
  have hb_lt_q : b < q := by omega
  have hb_max : ∀ μ ∈ Ω, ¬ hasInit μ (b + 1) := fun μ hμ hinit => by
    have hmem : b + 1 ∈ Bset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), μ, hμ, hinit⟩
    have := Finset.le_max' Bset (b + 1) hmem
    omega
  -- Minimize `s₀ := (holesN μ).sum id` over `Ω_b := {μ ∈ Ω : hasInit μ b}`:
  let Ωb : Finset (Equiv.Perm (ZMod q)) := Ω.filter fun μ => hasInit μ b
  have hΩb_ne : Ωb.Nonempty := ⟨μ_init, Finset.mem_filter.mpr ⟨hμ_init_Ω, hμ_init_b⟩⟩
  obtain ⟨μ_star, hμ_star_mem, hμ_star_min⟩ := Finset.exists_min_image Ωb (fun μ => (holesN μ).sum id) hΩb_ne
  let s₀ : ℕ := (holesN μ_star).sum id
  have hμ_star_Ω : μ_star ∈ Ω := (Finset.mem_filter.mp hμ_star_mem).1
  have hμ_star_b : hasInit μ_star b := (Finset.mem_filter.mp hμ_star_mem).2
  -- Define `𝒫` = all pairs `(j, μ)` with `1 ≤ j ≤ b`, `μ ∈ Ω`, `{0..b} \ {j} ⊆ holesZ μ`, and `sum = s₀ + 2*(b - j)`:
  let Pset : Finset (ℕ × Equiv.Perm (ZMod q)) :=
    ((Finset.Icc 1 b) ×ˢ Ω).filter fun p =>
      (∀ i : ℕ, i ≤ b → i ≠ p.1 → p.2 (i : ZMod q) = (i : ZMod q)) ∧
      (holesN p.2).sum id = s₀ + 2 * (b - p.1)
  have hPset_ne : Pset.Nonempty := by
    refine ⟨(b, μ_star), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb_ge1, le_rfl⟩, hμ_star_Ω⟩, ?_, ?_⟩⟩
    · intro i hi hne; exact hμ_star_b i (by omega)
    · simp [s₀]
  -- Define `T μ := (holesN μ).filter (b < ·)` and `Φ (j, μ) := twoWeightedSum (T μ) + j * j`:
  let Tof : Equiv.Perm (ZMod q) → Finset ℕ := fun μ => (holesN μ).filter (b < ·)
  let Φ : ℕ × Equiv.Perm (ZMod q) → ℕ := fun p => twoWeightedSum (Tof p.2) + p.1 * p.1
  obtain ⟨⟨j, μ⟩, hjm_mem, hjm_max⟩ := Finset.exists_max_image Pset Φ hPset_ne
  obtain ⟨hjm_prod, hjm_holes, hjm_sum⟩ := Finset.mem_filter.mp hjm_mem
  obtain ⟨hj_Icc, hμ_Ω⟩ := Finset.mem_product.mp hjm_prod
  obtain ⟨hj1, hjb⟩ := Finset.mem_Icc.mp hj_Icc
  obtain ⟨_, hμ_inv, hμ_dbl⟩ := Finset.mem_filter.mp hμ_Ω
  -- Note `j` is NOT a hole of `μ` (else `hasInit μ (b + 1)` contradicts `hb_max`!):
  have hj_not_hole : μ (j : ZMod q) ≠ (j : ZMod q) := fun hj_fix => by
    apply hb_max μ hμ_Ω
    intro i hi
    by_cases hij : i = j
    · subst hij; exact hj_fix
    · exact hjm_holes i (by omega) hij
  -- Compute `(Tof μ).card = s - b`:
  have hholesN_mem_iff : ∀ k : ℕ, k < q → (k ∈ holesN μ ↔ μ (k : ZMod q) = (k : ZMod q)) := by
    intro k hk
    simp only [holesN, holesZ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hfix, rfl⟩; rw [ZMod.natCast_zmod_val]; exact hfix
    · intro hfix
      refine ⟨(k : ZMod q), hfix, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have hlow_eq : (holesN μ).filter (· ≤ b) = (Finset.range (b + 1)).erase j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨hk_h, hkb⟩
      have hkq : k < q := by omega
      have hfix := (hholesN_mem_iff k hkq).mp hk_h
      exact ⟨fun hkj => hj_not_hole (hkj ▸ hfix), by omega⟩
    · rintro ⟨hkj, hkb⟩
      exact ⟨(hholesN_mem_iff k (by omega)).mpr (hjm_holes k (by omega) hkj), by omega⟩
  have hT_card : (Tof μ).card = s - b := by
    have hsplit := hcard_split (holesN μ) (· ≤ b)
    have hneg : (holesN μ).filter (fun k => ¬ k ≤ b) = Tof μ := by
      ext k; simp only [Tof, Finset.mem_filter, not_le]
    have hlow_card : ((holesN μ).filter (· ≤ b)).card = b := by
      rw [hlow_eq, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]; omega
    have htot : (holesN μ).card = s := (hcard_holesN μ).trans (hcard_holes μ hμ_dbl)
    rw [hneg, hlow_card, htot] at hsplit
    omega
  -- Pick `tj` = the `j`-th largest element of `Tof μ`:
  obtain ⟨tj, htj_T, htj_rank⟩ := exists_jth_largest (Tof μ) hj1 (by omega)
  have htj_gt_b : b < tj := (Finset.mem_filter.mp htj_T).2
  have htj_hN : tj ∈ holesN μ := (Finset.mem_filter.mp htj_T).1
  have htj_lt_q : tj < q := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp htj_hN
    exact ZMod.val_lt z
  have htj_fix : μ (tj : ZMod q) = (tj : ZMod q) := (hholesN_mem_iff tj htj_lt_q).mp htj_hN
  -- Bounds on `tj`: `s + 1 - j ≤ tj` and `tj ≤ q - j`!
  have htj_le : tj + j ≤ q := by
    have hsub : (Tof μ).filter (tj < ·) ⊆ Finset.Ioo tj q := by
      intro u hu
      have huT := (Finset.mem_filter.mp hu).1
      have hult := (Finset.mem_filter.mp hu).2
      have huq : u < q := by
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huT).1
        exact ZMod.val_lt z
      exact Finset.mem_Ioo.mpr ⟨hult, huq⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at hle
    omega
  have htj_ge : s + 1 ≤ tj + j := by
    have hsub : (Tof μ).filter (· < tj) ⊆ Finset.Ioo b tj := by
      intro u hu
      have huT := (Finset.mem_filter.mp hu).1
      exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp huT).2, (Finset.mem_filter.mp hu).2⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at hle
    have hlt_card : ((Tof μ).filter (· < tj)).card + ((Tof μ).filter (tj < ·)).card + 1 = (Tof μ).card := by
      have h1 := hcard_split ((Tof μ).erase tj) (· < tj)
      have hA : ((Tof μ).erase tj).filter (· < tj) = (Tof μ).filter (· < tj) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
        · rintro ⟨⟨_, hu⟩, h⟩; exact ⟨hu, h⟩
        · rintro ⟨hu, h⟩; exact ⟨⟨by omega, hu⟩, h⟩
      have hB : ((Tof μ).erase tj).filter (fun u => ¬ u < tj) = (Tof μ).filter (tj < ·) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
        · rintro ⟨⟨hne, hu⟩, h⟩; exact ⟨hu, by omega⟩
        · rintro ⟨hu, h⟩; exact ⟨⟨by omega, hu⟩, by omega⟩
      rw [hA, hB, Finset.card_erase_of_mem htj_T] at h1
      have : 1 ≤ (Tof μ).card := Finset.card_pos.mpr ⟨tj, htj_T⟩
      omega
    omega
  -- Apply `component_reflect_switch` at `c := (j : ZMod q) + (tj : ZMod q)` and hole `t := (tj : ZMod q)`!
  let c : ZMod q := (j : ZMod q) + (tj : ZMod q)
  have hct_eq : c - (tj : ZMod q) = (j : ZMod q) := by simp only [c]; ring
  have hct_ne : c - (tj : ZMod q) ≠ (tj : ZMod q) := by
    rw [hct_eq]; intro heq
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt htj_lt_q] at this
    omega
  have hct_not_hole : μ (c - (tj : ZMod q)) ≠ c - (tj : ZMod q) := by
    rw [hct_eq]; exact hj_not_hole
  obtain ⟨μ', hμ'_inv, hμ'_dbl, hcases⟩ :=
    component_reflect_switch μ hμ_inv c (tj : ZMod q) htj_fix hct_ne hct_not_hole
  have hμ'_Ω : μ' ∈ Ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ'_inv, hμ'_dbl.trans hμ_dbl⟩
  rcases hcases with hcase1 | ⟨wZ, hw_ne_t, hw_fix, hcw_ne_t, hcw_ne_w, hcw_ne_ct, hcw_not_hole, hcase2⟩
  · -- **CASE 1:** `H(μ') = (H(μ) \ {tj}) ∪ {j}` contains `{0, ..., b}` — contradicts `hb_max`!
    apply hb_max μ' hμ'_Ω
    intro i hi
    rw [hcase1, hct_eq]
    by_cases hij : i = j
    · subst hij; left; rfl
    · right
      refine ⟨?_, hjm_holes i (by omega) hij⟩
      intro heq
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt htj_lt_q] at this
      omega
  · -- **CASE 2/3/4:** Second hole `w := wZ.val`!
    set w : ℕ := wZ.val
    have hw_lt_q : w < q := ZMod.val_lt wZ
    have hwZ_cast : (w : ZMod q) = wZ := ZMod.natCast_zmod_val wZ
    have hw_ne_j : w ≠ j := fun h => hj_not_hole (by rw [← h, hwZ_cast]; exact hw_fix)
    by_cases hwb : b < w
    · -- **CASE 2 (`w > b`):** `{0, ..., b} ⊆ H(μ')` — contradicts `hb_max`!
      apply hb_max μ' hμ'_Ω
      intro i hi
      rw [hcase2, hct_eq]
      by_cases hij : i = j
      · subst hij; left; rfl
      · right; right
        refine ⟨?_, ?_, hjm_holes i (by omega) hij⟩
        · intro heq
          have := congrArg ZMod.val heq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt htj_lt_q] at this
          omega
        · intro heq
          have := congrArg ZMod.val heq
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
          omega
    · by_cases hw0 : w = 0
      · -- **CASE 3 (`w = 0`):**
        have hwZ0 : wZ = 0 := by rw [← hwZ_cast, hw0, Nat.cast_zero]
        by_cases hwrap : tj + j = q
        · -- `c - 0 = tj + j = 0 (mod q)`, so `0 ∈ H(μ')` AND `{0, ..., b} ⊆ H(μ')`!
          apply hb_max μ' hμ'_Ω
          intro i hi
          rw [hcase2, hct_eq, hwZ0, sub_zero]
          by_cases hij : i = j
          · subst hij; left; rfl
          · by_cases hi0 : i = 0
            · subst hi0; right; left
              simp only [c, Nat.cast_zero, ← Nat.cast_add, show j + tj = q by omega, ZMod.natCast_self]
            · right; right
              refine ⟨?_, ?_, hjm_holes i (by omega) hij⟩
              · intro heq
                have := congrArg ZMod.val heq
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt htj_lt_q] at this
                omega
              · intro heq
                have := congrArg ZMod.val heq
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
                omega
        · -- `tj + j < q` (NO wraparound!), `0 ∉ H(μ')`, `{1, ..., b} ⊆ H(μ')`!
          have hy_lt_q : tj + j < q := by omega
          have hcw_eq : c - wZ = ((tj + j : ℕ) : ZMod q) := by
            rw [hwZ0, sub_zero]; simp only [c]; push_cast; ring
          have hμ'_holesN : holesN μ' = insert j (insert (tj + j) ((holesN μ).erase tj |>.erase 0)) := by
            ext k
            simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hkq : k < q
            · have hk_iff : k ∈ holesN μ' ↔ μ' (k : ZMod q) = (k : ZMod q) := by
                simp only [holesN, holesZ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨z, hfix, rfl⟩; rw [ZMod.natCast_zmod_val]; exact hfix
                · intro hfix; exact ⟨(k : ZMod q), hfix, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkq]⟩
              rw [hk_iff, hcase2, hct_eq, hcw_eq, hwZ0, hholesN_mem_iff k hkq]
              have heq_iff : ∀ a : ℕ, a < q → ((k : ZMod q) = (a : ZMod q) ↔ k = a) := fun a ha =>
                ⟨fun h => by
                  have := congrArg ZMod.val h
                  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkq, Nat.mod_eq_of_lt ha] at this
                  exact this,
                 fun h => by subst h; rfl⟩
              simp only [ne_eq]
              rw [heq_iff j (by omega), heq_iff (tj + j) hy_lt_q, heq_iff tj htj_lt_q]
              have h0_iff : (k : ZMod q) = 0 ↔ k = 0 := by
                simpa using heq_iff 0 (by omega)
              rw [h0_iff]
              exact ⟨fun h => by rcases h with h | h | ⟨h1, h2, h3⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h2, h1, h3⟩),
                fun h => by rcases h with h | h | ⟨h1, h2, h3⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h2, h1, h3⟩)⟩
            · have hk1 : k ∉ holesN μ' := fun h => by
                obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h; exact hkq (ZMod.val_lt z)
              have hk2 : k ∉ holesN μ := fun h => by
                obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h; exact hkq (ZMod.val_lt z)
              simp only [hk1, hk2, false_iff, not_or, not_and]
              exact ⟨by omega, by omega, fun _ _ => not_false⟩
          -- Compute `(holesN μ').sum id = s₀ + 2 * b`:
          have h0_in_hN : 0 ∈ holesN μ := (hholesN_mem_iff 0 (by omega)).mpr (by simp only [Nat.cast_zero, ← hwZ0]; exact hw_fix)
          have htj_j_not_hN : tj + j ∉ holesN μ := fun h =>
            hcw_not_hole (by rw [hcw_eq]; exact (hholesN_mem_iff (tj + j) hy_lt_q).mp h)
          have hj_not_hN : j ∉ holesN μ := fun h =>
            hj_not_hole ((hholesN_mem_iff j (by omega)).mp h)
          have hsum_μ' : (holesN μ').sum id = s₀ + 2 * b := by
            rw [hμ'_holesN]
            have h1 : j ∉ insert (tj + j) (((holesN μ).erase tj).erase 0) := by
              simp only [Finset.mem_insert, Finset.mem_erase, not_or]
              exact ⟨by omega, fun ⟨_, _, h⟩ => hj_not_hN h⟩
            have h2 : tj + j ∉ ((holesN μ).erase tj).erase 0 := by
              simp only [Finset.mem_erase]; rintro ⟨_, _, h⟩; exact htj_j_not_hN h
            have h3 : 0 ∈ (holesN μ).erase tj := Finset.mem_erase.mpr ⟨by omega, h0_in_hN⟩
            rw [Finset.sum_insert h1, Finset.sum_insert h2]
            have he1 := Finset.sum_erase_add ((holesN μ).erase tj) id h3
            have he2 := Finset.sum_erase_add (holesN μ) id htj_hN
            have hjm_s : ∑ x ∈ holesN μ, x = s₀ + 2 * (b - j) := hjm_sum
            simp only [id_eq] at he1 he2 ⊢
            omega
          -- Translate `μ'` by `-1` to get `μ'' ∈ Ωb` with sum `s₀ + 2 * b - s < s₀`!
          let μ'' := translatePerm q (-1) * μ' * translatePerm q (-(-1))
          have hμ''_Ω : μ'' ∈ Ω := htrans_Ω μ' hμ'_Ω (-1)
          have h0_not_hN' : 0 ∉ holesN μ' := by
            rw [hμ'_holesN]; simp only [Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨by omega, by omega, fun ⟨h, _⟩ => h rfl⟩
          have hμ''_fix : ∀ z : ZMod q, μ'' z = z ↔ μ' (z + 1) = z + 1 := fun z => by
            simp only [μ'', Equiv.Perm.mul_apply, translatePerm, Equiv.coe_fn_mk, neg_neg]
            constructor
            · intro h; linear_combination h
            · intro h; rw [h]; ring
          have hμ''_b : hasInit μ'' b := by
            intro i hi
            rw [hμ''_fix, show (i : ZMod q) + 1 = ((i + 1 : ℕ) : ZMod q) by push_cast; ring]
            have hmem : i + 1 ∈ holesN μ' := by
              rw [hμ'_holesN]
              by_cases hij : i + 1 = j
              · rw [hij]; exact Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
                exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
                  (hholesN_mem_iff (i + 1) (by omega)).mpr (hjm_holes (i + 1) (by omega) hij)⟩⟩
            obtain ⟨z, hz_mem, hz_val⟩ := Finset.mem_image.mp hmem
            have hz_fix : μ' z = z := (Finset.mem_filter.mp hz_mem).2
            have hz_eq : z = ((i + 1 : ℕ) : ZMod q) := by
              apply ZMod.val_injective q
              rw [hz_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            exact hz_eq ▸ hz_fix
          have hμ''_Ωb : μ'' ∈ Ωb := Finset.mem_filter.mpr ⟨hμ''_Ω, hμ''_b⟩
          have hholesN_μ'' : holesN μ'' = (holesN μ').image (· - 1) := by
            ext k
            simp only [holesN, Finset.mem_image]
            constructor
            · rintro ⟨z, hz_mem, rfl⟩
              have hz_fix : μ'' z = z := (Finset.mem_filter.mp hz_mem).2
              have hz1_fix : μ' (z + 1) = z + 1 := (hμ''_fix z).mp hz_fix
              have hz1_mem : (z + 1).val ∈ holesN μ' :=
                Finset.mem_image.mpr ⟨z + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_fix⟩, rfl⟩
              have hz1_pos : 0 < (z + 1).val := Nat.pos_of_ne_zero fun h0 => h0_not_hN' (h0 ▸ hz1_mem)
              refine ⟨(z + 1).val, ⟨z + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_fix⟩, rfl⟩, ?_⟩
              have : Fact (1 < q) := ⟨by omega⟩
              have hval_add : (z + 1).val = (z.val + 1) % q := by
                rw [ZMod.val_add, ZMod.val_one]
              have hz_lt : z.val < q := ZMod.val_lt z
              by_cases hlast : z.val + 1 = q
              · rw [hlast, Nat.mod_self] at hval_add; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hval_add; omega
            · rintro ⟨m, ⟨z, hz_mem, rfl⟩, rfl⟩
              have hz_fix : μ' z = z := (Finset.mem_filter.mp hz_mem).2
              have hz_in : z.val ∈ holesN μ' := Finset.mem_image.mpr ⟨z, hz_mem, rfl⟩
              have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => h0_not_hN' (h0 ▸ hz_in)
              have hz_lt : z.val < q := ZMod.val_lt z
              have hfix' : μ'' (z - 1) = z - 1 := by
                rw [hμ''_fix]; simp [hz_fix]
              refine ⟨z - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix'⟩, ?_⟩
              have hval_sub : (z - 1).val = z.val - 1 := by
                have heq : z = ((z.val - 1 : ℕ) : ZMod q) + 1 := by
                  have : ((z.val - 1 + 1 : ℕ) : ZMod q) = z := by
                    rw [Nat.sub_add_cancel hz_pos, ZMod.natCast_zmod_val]
                  simpa [Nat.cast_add] using this.symm
                have : z - 1 = ((z.val - 1 : ℕ) : ZMod q) := by linear_combination heq
                rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
              exact hval_sub
          have hsum_μ'' : (holesN μ'').sum id + s = (holesN μ').sum id := by
            rw [hholesN_μ'']
            have hinj : Set.InjOn (· - 1) (holesN μ') := by
              intro a ha b' hb' heq
              have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => h0_not_hN' (h ▸ ha)
              have hb0 : 0 < b' := Nat.pos_of_ne_zero fun h => h0_not_hN' (h ▸ hb')
              dsimp only at heq; omega
            rw [Finset.sum_image hinj]
            have hcard' : (holesN μ').card = s :=
              (hcard_holesN μ').trans (hcard_holes μ' (hμ'_dbl.trans hμ_dbl))
            have hcard1 : (holesN μ').card = (holesN μ').sum (fun _ => 1) := by simp
            rw [← hcard', hcard1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => h0_not_hN' (h ▸ ha)
            simp only [id_eq]; omega
          have hle_min := hμ_star_min μ'' hμ''_Ωb
          change s₀ ≤ (holesN μ'').sum id at hle_min
          omega
      · -- **CASE 4 (`1 ≤ w ≤ b`, `w ≠ j`):** `(w, μ') ∈ Pset` and `Φ (w, μ') > Φ (j, μ)`!
        have hw1 : 1 ≤ w := by omega
        have hwb_le : w ≤ b := by omega
        -- Compute `y := tj + j - w` (exact in `ℕ`, NO wraparound, `b < y < q`!):
        let y : ℕ := tj + j - w
        have hy_gt_b : b < y := by omega
        have hy_lt_q : y < q := by omega
        have hcw_eq : c - wZ = (y : ZMod q) := by
          rw [← hwZ_cast]; simp only [c]
          have heq : y + w = j + tj := by omega
          have hcast := congrArg (Nat.cast (R := ZMod q)) heq
          simp only [Nat.cast_add] at hcast
          linear_combination hcast.symm
        have hy_not_hN : y ∉ holesN μ := fun h =>
          hcw_not_hole (by rw [hcw_eq]; exact (hholesN_mem_iff y hy_lt_q).mp h)
        have hw_in_hN : w ∈ holesN μ := (hholesN_mem_iff w hw_lt_q).mpr (by rw [hwZ_cast]; exact hw_fix)
        have hj_not_hN : j ∉ holesN μ := fun h =>
          hj_not_hole ((hholesN_mem_iff j (by omega)).mp h)
        -- Exact characterization of `holesN μ'`:
        have hμ'_holesN : holesN μ' = insert j (insert y (((holesN μ).erase tj).erase w)) := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hkq : k < q
          · have hk_iff : k ∈ holesN μ' ↔ μ' (k : ZMod q) = (k : ZMod q) := by
              simp only [holesN, holesZ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨z, hfix, rfl⟩; rw [ZMod.natCast_zmod_val]; exact hfix
              · intro hfix; exact ⟨(k : ZMod q), hfix, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkq]⟩
            rw [hk_iff, hcase2, hct_eq, hcw_eq, ← hwZ_cast, hholesN_mem_iff k hkq]
            have heq_iff : ∀ a : ℕ, a < q → ((k : ZMod q) = (a : ZMod q) ↔ k = a) := fun a ha =>
              ⟨fun h => by
                have := congrArg ZMod.val h
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkq, Nat.mod_eq_of_lt ha] at this
                exact this,
               fun h => by subst h; rfl⟩
            simp only [ne_eq]
            rw [heq_iff j (by omega), heq_iff y hy_lt_q, heq_iff tj htj_lt_q, heq_iff w hw_lt_q]
            exact ⟨fun h => by rcases h with h | h | ⟨h1, h2, h3⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h2, h1, h3⟩),
              fun h => by rcases h with h | h | ⟨h1, h2, h3⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h2, h1, h3⟩)⟩
          · have hk1 : k ∉ holesN μ' := fun h => by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h; exact hkq (ZMod.val_lt z)
            have hk2 : k ∉ holesN μ := fun h => by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h; exact hkq (ZMod.val_lt z)
            simp only [hk1, hk2, false_iff, not_or, not_and]
            exact ⟨by omega, by omega, fun _ _ => not_false⟩
        -- Verify `(w, μ') ∈ Pset`:
        have hwμ'_P : (w, μ') ∈ Pset := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hw1, hwb_le⟩, hμ'_Ω⟩, ?_, ?_⟩
          · intro i hi hiw
            rw [hcase2, hct_eq]
            by_cases hij : i = j
            · subst hij; left; rfl
            · right; right
              refine ⟨?_, ?_, hjm_holes i hi hij⟩
              · intro heq
                have := congrArg ZMod.val heq
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt htj_lt_q] at this
                omega
              · intro heq
                have := congrArg ZMod.val heq
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
                exact hiw this
          · rw [hμ'_holesN]
            have h1 : j ∉ insert y (((holesN μ).erase tj).erase w) := by
              simp only [Finset.mem_insert, Finset.mem_erase, not_or]
              exact ⟨by omega, fun ⟨_, _, h⟩ => hj_not_hN h⟩
            have h2 : y ∉ ((holesN μ).erase tj).erase w := by
              simp only [Finset.mem_erase]; rintro ⟨_, _, h⟩; exact hy_not_hN h
            have h3 : w ∈ (holesN μ).erase tj := Finset.mem_erase.mpr ⟨by omega, hw_in_hN⟩
            rw [Finset.sum_insert h1, Finset.sum_insert h2]
            have he1 := Finset.sum_erase_add ((holesN μ).erase tj) id h3
            have he2 := Finset.sum_erase_add (holesN μ) id htj_hN
            have hjm_s : ∑ x ∈ holesN μ, x = s₀ + 2 * (b - j) := hjm_sum
            simp only [id_eq] at he1 he2 ⊢
            omega
        -- Show `Tof μ' = insert y ((Tof μ).erase tj)`:
        have hT'_eq : Tof μ' = insert y ((Tof μ).erase tj) := by
          ext k
          simp only [Tof, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, hμ'_holesN]
          constructor
          · rintro ⟨hk | hk | ⟨hkw, hkt, hkh⟩, hkb⟩
            · omega
            · left; exact hk
            · right; exact ⟨hkt, hkh, hkb⟩
          · rintro (rfl | ⟨hkt, hkh, hkb⟩)
            · exact ⟨Or.inr (Or.inl rfl), hy_gt_b⟩
            · exact ⟨Or.inr (Or.inr ⟨by omega, hkt, hkh⟩), hkb⟩
        have hy_not_T : y ∉ Tof μ := fun h => hy_not_hN (Finset.mem_filter.mp h).1
        -- Apply Hou–Hu–Wang Lemma 3.2 (`twoWeightedSum_replace_ge`)!
        have hL32 := twoWeightedSum_replace_ge (Tof μ) htj_T hy_not_T
        rw [← hT'_eq] at hL32
        have hj_rank_z : (1 : ℤ) + (((Tof μ).filter (tj < ·)).card : ℤ) = (j : ℤ) := by
          exact_mod_cast htj_rank
        have hd_eq : (y : ℤ) - (tj : ℤ) = (j : ℤ) - (w : ℤ) := by omega
        have hmax_ineq : Φ (w, μ') ≤ Φ (j, μ) := hjm_max (w, μ') hwμ'_P
        have hmax_z : (twoWeightedSum (Tof μ') : ℤ) + (w : ℤ) * (w : ℤ) ≤
            (twoWeightedSum (Tof μ) : ℤ) + (j : ℤ) * (j : ℤ) := by
          exact_mod_cast hmax_ineq
        set d : ℤ := (j : ℤ) - (w : ℤ)
        have hd_ne0 : d ≠ 0 := by omega
        have hd_abs_pos : 1 ≤ |d| := by
          rcases le_total 0 d with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_nonpos h0]; omega
        have hsq : |d| * |d| = d * d := by
          rcases le_total 0 d with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_nonpos h0]; ring
        rw [hj_rank_z, hd_eq] at hL32
        -- `(twoWeightedSum T' + w^2) - (twoWeightedSum T + j^2) ≥ 2*j*d - |d|*(|d|-1) + (j-d)^2 - j^2 = |d| ≥ 1`!
        have hw_sub : (w : ℤ) = (j : ℤ) - d := by omega
        have hcalc : (twoWeightedSum (Tof μ') : ℤ) + (w : ℤ) * (w : ℤ) -
            ((twoWeightedSum (Tof μ) : ℤ) + (j : ℤ) * (j : ℤ)) ≥ |d| := by
          rw [hw_sub]
          nlinarith [hL32, hsq]
        omega

/-! ### Section 3: Unit-Elimination, Parity Pair-Extraction, and Interval Bin-Packing -/

/-- **Theorem D (Complete Unit-Elimination Reduction):**
For every odd `v = 2 * n + 1` and every list `L` of length `n` in `{1, ..., n}`, if the non-unit
sublist `nonUnits = L.filter (fun d => decide (Nat.gcd d v ≠ 1))` admits ANY partial matching
`μ₀` in `ZMod v`, then `L` admits a near `1`-factor `μ` of `ZMod v` with unique hole `0`. -/
theorem exists_near1Factor_of_partial_nonunits {n : ℕ} (L : List ℕ) (hL_len : L.length = n)
    (hL_rng : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n)
    (μ₀ : Equiv.Perm (ZMod (2 * n + 1))) (hμ₀ : μ₀ * μ₀ = 1)
    (hμ₀_dbl : doubleLengths (2 * n + 1) μ₀ =
      ((L.filter fun d => decide (Nat.gcd d (2 * n + 1) ≠ 1)) : Multiset ℕ) +
      ((L.filter fun d => decide (Nat.gcd d (2 * n + 1) ≠ 1)) : Multiset ℕ)) :
    ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
      μ * μ = 1 ∧
      (∀ z, μ z = z ↔ z = 0) ∧
      doubleLengths (2 * n + 1) μ = (L : Multiset ℕ) + (L : Multiset ℕ) := by
  let v := 2 * n + 1
  let nonUnits := L.filter fun d => decide (Nat.gcd d v ≠ 1)
  let units := L.filter fun d => decide (Nat.gcd d v = 1)
  -- Split `L` into `nonUnits ++ units` (up to permutation):
  have hsplit : (nonUnits ++ units).Perm L := by
    have haux : ∀ l : List ℕ,
        ((l.filter fun d => decide (Nat.gcd d v ≠ 1)) ++
         (l.filter fun d => decide (Nat.gcd d v = 1))).Perm l := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        by_cases h1 : Nat.gcd a v = 1
        · simp only [List.filter_cons, h1, ne_eq, not_true_eq_false, decide_false, decide_true,
            Bool.false_eq_true, ↓reduceIte]
          exact List.perm_middle.trans (ih.cons a)
        · simp only [List.filter_cons, h1, ne_eq, not_false_eq_true, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.cons_append]
          exact ih.cons a
    exact haux L
  have hlen_sum : nonUnits.length + units.length = n := by
    have := hsplit.length_eq; simpa [List.length_append, hL_len] using this
  -- Count holes of `μ₀`: `2 * units.length + 1`!
  have hholes_card : (Finset.univ.filter fun z : ZMod v => μ₀ z = z).card = 2 * units.length + 1 := by
    have hnon : (Finset.univ.filter fun z : ZMod v => μ₀ z ≠ z).card = 2 * nonUnits.length := by
      have h1 := congrArg Multiset.card hμ₀_dbl
      simp only [doubleLengths, Multiset.card_map, Finset.card_val, Multiset.card_add,
        Multiset.coe_card] at h1
      dsimp only [nonUnits, v] at h1 ⊢; omega
    have htot : (Finset.univ.filter fun z : ZMod v => μ₀ z = z).card +
        (Finset.univ.filter fun z : ZMod v => μ₀ z ≠ z).card = (Finset.univ : Finset (ZMod v)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hcard_u : (Finset.univ : Finset (ZMod v)).card = 2 * n + 1 := ZMod.card v
    rw [hcard_u] at htot
    omega
  -- Inductively pair `2 * k` of the `2 * k + 1` holes into `k` arbitrary filler edges!
  have hfill : ∀ (k : ℕ) (μ_cur : Equiv.Perm (ZMod v)),
      μ_cur * μ_cur = 1 →
      (Finset.univ.filter fun z : ZMod v => μ_cur z = z).card = 2 * k + 1 →
      ∃ (h0 : ZMod v) (μ_full : Equiv.Perm (ZMod v)) (fillers : List ℕ),
        fillers.length = k ∧
        μ_full * μ_full = 1 ∧
        (∀ z, μ_full z = z ↔ z = h0) ∧
        doubleLengths v μ_full =
          (fillers : Multiset ℕ) + (fillers : Multiset ℕ) + doubleLengths v μ_cur := by
    intro k
    induction k with
    | zero =>
      intro μ_cur hinv hcard
      obtain ⟨h0, hh0⟩ := Finset.card_eq_one.mp hcard
      refine ⟨h0, μ_cur, [], rfl, hinv, fun z => ?_, by simp⟩
      have : z ∈ Finset.univ.filter (fun z : ZMod v => μ_cur z = z) ↔ z = h0 := by
        rw [hh0, Finset.mem_singleton]
      simpa using this
    | succ k ih =>
      intro μ_cur hinv hcard
      let H := Finset.univ.filter fun z : ZMod v => μ_cur z = z
      have hH_card : H.card = 2 * (k + 1) + 1 := hcard
      have hH_gt1 : 1 < H.card := by omega
      obtain ⟨a, haH, b, hbH, hab⟩ := Finset.one_lt_card.mp hH_gt1
      have ha_fix : μ_cur a = a := (Finset.mem_filter.mp haH).2
      have hb_fix : μ_cur b = b := (Finset.mem_filter.mp hbH).2
      obtain ⟨hinv1, hdbl1, hfix1⟩ := add_edge_perm μ_cur hinv hab ha_fix hb_fix
      have hcard1 : (Finset.univ.filter fun z : ZMod v => (μ_cur * Equiv.swap a b) z = z).card =
          2 * k + 1 := by
        have hset : (Finset.univ.filter fun z : ZMod v => (μ_cur * Equiv.swap a b) z = z) =
            (H.erase a).erase b := by
          ext z; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hfix1]
          tauto
        rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbH⟩),
          Finset.card_erase_of_mem haH, hH_card]
        omega
      obtain ⟨h0, μ_full, fillers, hflen, hf_inv, hf_holes, hf_dbl⟩ := ih _ hinv1 hcard1
      refine ⟨h0, μ_full, zmodDist v a b :: fillers, by simp [hflen], hf_inv, hf_holes, ?_⟩
      rw [hf_dbl, hdbl1]
      simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
      ac_rfl
  obtain ⟨h0, μ_full, fillers, hflen, hf_inv, hf_holes, hf_dbl⟩ := hfill units.length μ₀ hμ₀ hholes_card
  rw [hμ₀_dbl] at hf_dbl
  have hunits_props : ∀ d ∈ units, 1 ≤ d ∧ d ≤ n ∧ Nat.Coprime d v := fun d hd => by
    have hdL := (List.mem_filter.mp hd).1
    have hcop := of_decide_eq_true (List.mem_filter.mp hd).2
    exact ⟨(hL_rng d hdL).1, (hL_rng d hdL).2, hcop⟩
  obtain ⟨h1, μ1, hμ1_inv, hμ1_holes, hμ1_dbl⟩ :=
    exchange_units_multiset fillers units hflen hunits_props μ_full h0
      ((nonUnits : Multiset ℕ) + (nonUnits : Multiset ℕ)) hf_inv hf_holes hf_dbl
  -- Translate unique hole `h1` to `0`:
  let μ := translatePerm v (-h1) * μ1 * translatePerm v (-(-h1))
  have hμ_inv : μ * μ = 1 := by
    have htr1 : translatePerm v (-(-h1)) * translatePerm v (-h1) = 1 := by ext x; simp [translatePerm]
    have htr2 : translatePerm v (-h1) * translatePerm v (-(-h1)) = 1 := by ext x; simp [translatePerm]
    calc μ * μ = translatePerm v (-h1) * μ1 * (translatePerm v (-(-h1)) * translatePerm v (-h1)) *
          μ1 * translatePerm v (-(-h1)) := by simp only [μ]; group
      _ = translatePerm v (-h1) * (μ1 * μ1) * translatePerm v (-(-h1)) := by rw [htr1]; group
      _ = 1 := by rw [hμ1_inv, mul_one, htr2]
  have hμ_holes : ∀ z, μ z = z ↔ z = 0 := fun z => by
    simp only [μ, Equiv.Perm.mul_apply, translatePerm, Equiv.coe_fn_mk, neg_neg]
    constructor
    · intro h
      have h1' : μ1 (z + h1) = z + h1 := by linear_combination h
      have h2 := (hμ1_holes (z + h1)).mp h1'
      linear_combination h2
    · rintro rfl; simp [(hμ1_holes h1).mpr rfl]
  have hμ_dbl : doubleLengths v μ = (L : Multiset ℕ) + (L : Multiset ℕ) := by
    rw [doubleLengths_translate, hμ1_dbl]
    have hL_ms : (nonUnits : Multiset ℕ) + (units : Multiset ℕ) = (L : Multiset ℕ) := by
      rw [Multiset.coe_add]; exact Multiset.coe_eq_coe.mpr hsplit
    rw [← hL_ms, add_add_add_comm, add_comm (units : Multiset ℕ) (nonUnits : Multiset ℕ)]
  exact ⟨μ, hμ_inv, hμ_holes, hμ_dbl⟩

/-- **Parity Pigeonhole Pair-Extraction Lemma:**
Every list `A` of length `h + 2 * X - δ` (`δ ∈ {0, 1}`, `2 * X ≥ δ`) with all entries in
`{1, ..., h}` decomposes (as a multiset) into `X` equal pairs `P ++ P` plus a remainder `rem`
of length `h - δ`. -/
lemma extract_equal_pairs {h X δ : ℕ} (hδ : δ ≤ 1) (_hX : δ ≤ 2 * X) (A : List ℕ)
    (hA_len : A.length + δ = h + 2 * X) (hA_rng : ∀ a ∈ A, 1 ≤ a ∧ a ≤ h) :
    ∃ (P rem : List ℕ),
      P.length = X ∧
      rem.length + δ = h ∧
      (∀ a ∈ P, 1 ≤ a ∧ a ≤ h) ∧
      (∀ a ∈ rem, 1 ≤ a ∧ a ≤ h) ∧
      ((P : Multiset ℕ) + (P : Multiset ℕ) + (rem : Multiset ℕ)) = (A : Multiset ℕ) := by
  let c : ℕ → ℕ := fun d => A.count d
  -- Sum of `c d` over `d ∈ Icc 1 h` equals `A.length`:
  have hsum_c : (Finset.Icc 1 h).sum c = A.length := by
    have h1 : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a ∧ a ≤ h) →
        (Finset.Icc 1 h).sum (fun d => l.count d) = l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha : a ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr (hl a (List.mem_cons_self ..))
        have hstep : (Finset.Icc 1 h).sum (fun d => (a :: l).count d) =
            (Finset.Icc 1 h).sum (fun d => l.count d) + 1 := by
          have : (fun d => (a :: l).count d) = fun d => l.count d + if d = a then 1 else 0 := by
            funext d; simp only [List.count_cons, beq_iff_eq]; by_cases h : a = d <;> simp [h, eq_comm]
          rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [ha, ↓reduceIte]
        rw [hstep, ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), List.length_cons]
    exact h1 A hA_rng
  -- Total available equal pairs `∑ c d / 2 ≥ X`!
  have hpairs_ge : X ≤ (Finset.Icc 1 h).sum (fun d => c d / 2) := by
    have hdiv_mod : (Finset.Icc 1 h).sum (fun d => 2 * (c d / 2) + c d % 2) = A.length := by
      rw [← hsum_c]
      exact Finset.sum_congr rfl fun d _ => Nat.div_add_mod (c d) 2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hdiv_mod
    have hmod_le : (Finset.Icc 1 h).sum (fun d => c d % 2) ≤ h := by
      calc (Finset.Icc 1 h).sum (fun d => c d % 2)
          ≤ (Finset.Icc 1 h).sum (fun _ => 1) := Finset.sum_le_sum fun d _ => by omega
        _ = h := by simp [Nat.card_Icc]
    by_cases hδ0 : δ = 0
    · omega
    · have hδ1 : δ = 1 := by omega
      -- Parity: `∑ (c d % 2) ≡ A.length = h + 2*X - 1 ≡ h - 1 (mod 2)`, so `∑ (c d % 2) ≠ h`!
      have hne_h : (Finset.Icc 1 h).sum (fun d => c d % 2) ≠ h := by omega
      omega
  -- Pick `0 ≤ p d ≤ c d / 2` summing to `X`:
  have hex_p : ∀ (S : Finset ℕ) (cap : ℕ → ℕ) (target : ℕ), target ≤ ∑ d ∈ S, cap d →
      ∃ p : ℕ → ℕ, (∀ d ∈ S, p d ≤ cap d) ∧ ∑ d ∈ S, p d = target := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro cap target ht; exact ⟨fun _ => 0, by simp, by simp at ht ⊢; omega⟩
    | insert a s ha ih =>
      intro cap target ht
      rw [Finset.sum_insert ha] at ht
      let take := min (cap a) target
      obtain ⟨p', hp'_le, hp'_sum⟩ := ih cap (target - take) (by dsimp only [take]; omega)
      refine ⟨fun d => if d = a then take else p' d, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hds
        · simp [take]
        · simp [show d ≠ a from fun h => ha (by rwa [← h]), hp'_le d hds]
      · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        have hcongr : ∑ d ∈ s, (if d = a then take else p' d) = ∑ d ∈ s, p' d :=
          Finset.sum_congr rfl fun d hd => ite_eq_right_iff.mpr fun h => absurd (by rwa [← h]) ha
        rw [hcongr, hp'_sum]; dsimp only [take]; omega
  obtain ⟨p, hp_le, hp_sum⟩ := hex_p (Finset.Icc 1 h) (fun d => c d / 2) X hpairs_ge
  let P : List ℕ := ((Finset.Icc 1 h).toList.map fun d => List.replicate (p d) d).flatten
  let rem : List ℕ := ((Finset.Icc 1 h).toList.map fun d => List.replicate (c d - 2 * p d) d).flatten
  have hflat_len : ∀ f : ℕ → ℕ,
      (((Finset.Icc 1 h).toList.map fun d => List.replicate (f d) d).flatten).length =
        (Finset.Icc 1 h).sum f := fun f => by
    rw [List.length_flatten, List.map_map]
    simp only [Function.comp_def, List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hflat_cnt : ∀ (f : ℕ → ℕ) (d : ℕ),
      (((Finset.Icc 1 h).toList.map fun a => List.replicate (f a) a).flatten).count d =
        if d ∈ Finset.Icc 1 h then f d else 0 := fun f d => by
    have haux : ∀ (l : List ℕ), l.Nodup →
        ((l.map fun a => List.replicate (f a) a).flatten).count d = if d ∈ l then f d else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.flatten_cons, List.count_append, ih hl', List.mem_cons]
        by_cases hda : d = a
        · subst hda; simp [ha]
        · simp [hda, List.count_replicate, Ne.symm hda]
    simpa [Finset.mem_toList] using haux (Finset.Icc 1 h).toList (Finset.nodup_toList _)
  have hflat_mem : ∀ (f : ℕ → ℕ) (a : ℕ),
      a ∈ ((Finset.Icc 1 h).toList.map fun d => List.replicate (f d) d).flatten → 1 ≤ a ∧ a ≤ h := by
    intro f a ha
    rw [List.mem_flatten] at ha
    obtain ⟨l, hl, hal⟩ := ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    have hda := (List.mem_replicate.mp hal).2
    subst hda
    exact Finset.mem_Icc.mp (Finset.mem_toList.mp hd)
  refine ⟨P, rem, ?_, ?_, hflat_mem p, hflat_mem _, ?_⟩
  · rw [hflat_len, hp_sum]
  · rw [hflat_len]
    have hsum_rem : (Finset.Icc 1 h).sum (fun d => c d - 2 * p d) + 2 * X = A.length := by
      rw [← hp_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum_c]
      refine Finset.sum_congr rfl fun d hd => ?_
      have := hp_le d hd; omega
    omega
  · rw [Multiset.coe_add, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr fun d => by
      dsimp only [P, rem]
      simp only [List.count_append, hflat_cnt]
      by_cases hd : d ∈ Finset.Icc 1 h
      · simp only [hd, ↓reduceIte]
        have := hp_le d hd; dsimp only [c] at this ⊢; omega
      · simp only [hd, ↓reduceIte, add_zero]
        exact (List.count_eq_zero.mpr fun hmem => hd (Finset.mem_Icc.mpr (hA_rng d hmem))).symm)

/-- Helper: given `lo ≤ hi` on `S` and `∑ lo ≤ target ≤ ∑ hi`, choose `f` between `lo` and `hi`
summing to `target`. -/
private lemma exists_between_finset {α : Type*} [DecidableEq α] (S : Finset α)
    (lo hi : α → ℕ) (target : ℕ)
    (hle : ∀ b ∈ S, lo b ≤ hi b) (h1 : ∑ b ∈ S, lo b ≤ target) (h2 : target ≤ ∑ b ∈ S, hi b) :
    ∃ f : α → ℕ, (∀ b ∈ S, lo b ≤ f b ∧ f b ≤ hi b) ∧ ∑ b ∈ S, f b = target := by
  induction S using Finset.induction_on generalizing target with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp only [Finset.sum_empty] at h1 h2 ⊢; omega
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h1 h2
    let extra := min (hi a - lo a) (target - (lo a + ∑ b ∈ s, lo b))
    let val := lo a + extra
    have hlo_a := hle a (Finset.mem_insert_self a s)
    have hle_sum : ∑ b ∈ s, lo b ≤ ∑ b ∈ s, hi b :=
      Finset.sum_le_sum fun b hb => hle b (Finset.mem_insert_of_mem hb)
    obtain ⟨f', hf'_b, hf'_s⟩ := ih (target - val)
      (fun b hb => hle b (Finset.mem_insert_of_mem hb))
      (by simp only [val, extra, min_def]; split_ifs <;> omega)
      (by simp only [val, extra, min_def]; split_ifs <;> omega)
    refine ⟨fun b => if b = a then val else f' b, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · simp only [↓reduceIte, val, extra]; omega
      · have hne : b ≠ a := fun h => ha (by rwa [← h])
        simp only [hne, ↓reduceIte]; exact hf'_b b hbs
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hc : ∑ b ∈ s, (if b = a then val else f' b) = ∑ b ∈ s, f' b :=
        Finset.sum_congr rfl fun b hb => by
          have hne : b ≠ a := fun h => ha (by rwa [← h])
          simp only [hne, ↓reduceIte]
      rw [hc, hf'_s]; dsimp only [val, extra]; omega

private lemma build_bins_from_m {hp hq R δ k : ℕ} (PB : List ℕ)
    (hPB_rng : ∀ b ∈ PB, 1 ≤ b ∧ b ≤ hp)
    (hsum_c : Finset.univ.sum (fun b : Fin hp => PB.count (b.1 + 1)) = R)
    (m : Fin hp → ℕ)
    (hkhp : k * hp ≤ R) (h2k : 2 * k * hp + δ ≤ R ∨ k = 0)
    (h2khq : 2 * k ≤ hq)
    (hm_sum : Finset.univ.sum m = hp)
    (hm_lo : ∀ b : Fin hp, m b * k ≤ PB.count (b.1 + 1))
    (hcap_hi : R - k * hp ≤ Finset.univ.sum (fun b : Fin hp => min (PB.count (b.1 + 1)) (m b * (hq - k)))) :
    ∃ (removed : List ℕ) (bins : Fin hp → ℕ × ℕ),
      removed.length = k * hp ∧
      (∀ b ∈ removed, 1 ≤ b ∧ b ≤ hp) ∧
      (∀ i : Fin hp, 1 ≤ (bins i).1 ∧ (bins i).1 ≤ hp ∧ k ≤ (bins i).2 ∧ (bins i).2 ≤ hq - k) ∧
      (Finset.univ.sum (fun i : Fin hp => (bins i).2) = R - k * hp) ∧
      ((removed : Multiset ℕ) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) =
        (PB : Multiset ℕ)) := by
  let c : Fin hp → ℕ := fun b => PB.count (b.1 + 1)
  have hsum_toList : ∀ (f : Fin hp → ℕ), ((Finset.univ : Finset (Fin hp)).toList.map f).sum = Finset.univ.sum f := fun f => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hsum_lo : Finset.univ.sum (fun b : Fin hp => m b * k) = k * hp := by
    rw [← Finset.sum_mul, hm_sum, mul_comm]
  have hlo_le_hi : ∀ b ∈ (Finset.univ : Finset (Fin hp)),
      m b * k ≤ min (c b) (m b * (hq - k)) := fun b _ =>
    le_min (hm_lo b) (Nat.mul_le_mul_left _ (by omega))
  have hlo_le_target : Finset.univ.sum (fun b : Fin hp => m b * k) ≤ R - k * hp := by
    rw [hsum_lo]
    rcases h2k with h | rfl
    · have : 2 * k * hp = k * hp + k * hp := by ring
      omega
    · simp
  obtain ⟨keep, hkeep_b, hkeep_sum⟩ :=
    exists_between_finset Finset.univ (fun b => m b * k) (fun b => min (c b) (m b * (hq - k))) (R - k * hp)
      hlo_le_hi hlo_le_target hcap_hi
  let removed : List ℕ :=
    ((Finset.univ : Finset (Fin hp)).toList.map fun b => List.replicate (c b - keep b) (b.1 + 1)).flatten
  let splitOne (b : Fin hp) : List (ℕ × ℕ) :=
    if hm0 : m b = 0 then []
    else
      List.ofFn fun j : Fin (m b) =>
        (b.1 + 1, keep b / m b + if j.1 < keep b % m b then 1 else 0)
  let binsList : List (ℕ × ℕ) := ((Finset.univ : Finset (Fin hp)).toList.map splitOne).flatten
  have hsplit_len : ∀ b : Fin hp, (splitOne b).length = m b := fun b => by
    dsimp only [splitOne]; split_ifs with h0
    · simp [h0]
    · simp
  have hbinsList_len : binsList.length = hp := by
    simp only [binsList, List.length_flatten, List.map_map, Function.comp_def, hsplit_len]
    rw [hsum_toList, hm_sum]
  have hsplit_props : ∀ (b : Fin hp) (x : ℕ × ℕ), x ∈ splitOne b →
      x.1 = b.1 + 1 ∧ k ≤ x.2 ∧ x.2 ≤ hq - k := by
    intro b x hx
    dsimp only [splitOne] at hx
    split_ifs at hx with h0
    · simp at hx
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have hkb := hkeep_b b (Finset.mem_univ b)
      have hlo := hkb.1
      have hhi : keep b ≤ m b * (hq - k) := (le_min_iff.mp hkb.2).2
      have hmb_pos : 0 < m b := Nat.pos_of_ne_zero h0
      have hdiv_ge : k ≤ keep b / m b := (Nat.le_div_iff_mul_le hmb_pos).mpr (by linarith)
      have hdiv_le : keep b / m b ≤ hq - k := Nat.div_le_of_le_mul (by linarith)
      have hrem_lt : keep b % m b < m b := Nat.mod_lt _ hmb_pos
      refine ⟨rfl, by omega, ?_⟩
      split_ifs with hj
      · have : keep b / m b < hq - k := by
          by_contra hge
          have heq : keep b / m b = hq - k := by omega
          have hdm := Nat.div_add_mod (keep b) (m b)
          rw [heq] at hdm
          have : keep b % m b = 0 := by nlinarith
          omega
        omega
      · exact hdiv_le
  have hsplit_sum : ∀ b : Fin hp, ((splitOne b).map Prod.snd).sum = keep b := fun b => by
    dsimp only [splitOne]
    split_ifs with h0
    · have hkb := hkeep_b b (Finset.mem_univ b)
      have hhi : keep b ≤ m b * (hq - k) := (le_min_iff.mp hkb.2).2
      simp [h0] at hhi ⊢; omega
    · rw [List.map_ofFn]
      have hmb_pos : 0 < m b := Nat.pos_of_ne_zero h0
      have hsum_ofFn : ∀ (n : ℕ) (f : Fin n → ℕ), (List.ofFn f).sum = Finset.univ.sum f := by
        intro n f
        rw [List.ofFn_eq_map, ← Multiset.sum_coe, ← Multiset.map_coe]
        have hfin : (List.finRange n : Multiset (Fin n)) = (Finset.univ : Finset (Fin n)).val := by
          rw [← Finset.coe_toList]
          exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup (List.nodup_finRange _)
            (Finset.nodup_toList _)).mpr fun i => by simp)
        rw [hfin]; rfl
      rw [hsum_ofFn]
      simp only [Function.comp_def]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hite_sum : Finset.univ.sum (fun j : Fin (m b) => if j.1 < keep b % m b then 1 else 0) =
          keep b % m b := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hmod_lt : keep b % m b < m b := Nat.mod_lt _ hmb_pos
        have hbij : (Finset.univ.filter fun j : Fin (m b) => j.1 < keep b % m b) =
            (Finset.range (keep b % m b)).attach.image fun r =>
              ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj => ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨r, hr, h⟩ => by subst h; exact hr⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b' h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      rw [hite_sum, Nat.div_add_mod]
  let bins : Fin hp → ℕ × ℕ := fun i => binsList.get (i.cast hbinsList_len.symm)
  have hrem_len : removed.length = k * hp := by
    simp only [removed, List.length_flatten, List.map_map, Function.comp_def, List.length_replicate]
    rw [hsum_toList]
    have h1 : Finset.univ.sum (fun b : Fin hp => c b - keep b) + Finset.univ.sum keep =
        Finset.univ.sum c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hle : keep b ≤ c b := (le_min_iff.mp (hkeep_b b (Finset.mem_univ b)).2).1
      omega
    rw [hkeep_sum, hsum_c] at h1; omega
  have hrem_rng : ∀ b ∈ removed, 1 ≤ b ∧ b ≤ hp := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
    have := (List.mem_replicate.mp hxl).2; subst this; omega
  have hbins_props : ∀ i : Fin hp, 1 ≤ (bins i).1 ∧ (bins i).1 ≤ hp ∧ k ≤ (bins i).2 ∧ (bins i).2 ≤ hq - k := by
    intro i
    have hmem : bins i ∈ binsList := List.get_mem binsList _
    rw [List.mem_flatten] at hmem
    obtain ⟨l, hl, hxl⟩ := hmem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
    have hp' := hsplit_props b (bins i) hxl
    exact ⟨by omega, by omega, hp'.2.1, hp'.2.2⟩
  have hbins_list_eq : List.ofFn bins = binsList := by
    refine List.ext_get (by simp [hbinsList_len]) fun i hi1 hi2 => ?_
    simp [bins]
  have hbins_sum : Finset.univ.sum (fun i : Fin hp => (bins i).2) = R - k * hp := by
    have h1 : Finset.univ.sum (fun i : Fin hp => (bins i).2) = (binsList.map Prod.snd).sum := by
      rw [← hbins_list_eq, List.map_ofFn, List.ofFn_eq_map, ← Multiset.sum_coe, ← Multiset.map_coe]
      have hfin : (List.finRange hp : Multiset (Fin hp)) = (Finset.univ : Finset (Fin hp)).val := by
        rw [← Finset.coe_toList]
        exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup (List.nodup_finRange _)
          (Finset.nodup_toList _)).mpr fun i => by simp)
      rw [hfin]; rfl
    rw [h1]
    simp only [binsList, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def,
      hsplit_sum]
    rw [hsum_toList, hkeep_sum]
  have hms_eq : (removed : Multiset ℕ) +
      Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) =
      (PB : Multiset ℕ) := by
    have hbind_eq : Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) =
        ((binsList.map fun x => List.replicate x.2 x.1).flatten : Multiset ℕ) := by
      have hfin : (Finset.univ : Finset (Fin hp)).val = (List.finRange hp : Multiset (Fin hp)) := by
        rw [← Finset.coe_toList]
        exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          (List.nodup_finRange _)).mpr fun i => by simp)
      rw [hfin]
      have hbind_coe : ∀ (l : List (Fin hp)) (g : Fin hp → List ℕ),
          (l : Multiset (Fin hp)).bind (fun i => (g i : Multiset ℕ)) = ((l.map g).flatten : Multiset ℕ) := by
        intro l g
        induction l with
        | nil => simp
        | cons a l ih => simp [← Multiset.cons_coe, ih, Multiset.coe_add]
      rw [hbind_coe, ← hbins_list_eq, List.ofFn_eq_map, List.map_map]
      rfl
    rw [hbind_eq, Multiset.coe_add]
    refine Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr fun d => ?_)
    rw [List.count_append]
    have hcnt_rem : removed.count d = if hd : 1 ≤ d ∧ d ≤ hp then c ⟨d - 1, by omega⟩ - keep ⟨d - 1, by omega⟩ else 0 := by
      have hflat_cnt_rep : ∀ (l : List (Fin hp)),
          ((l.map fun b => List.replicate (c b - keep b) (b.1 + 1)).flatten).count d =
          (l.map fun b => if b.1 + 1 = d then c b - keep b else 0).sum := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.flatten_cons, List.count_append, ih, List.sum_cons,
            List.count_replicate, beq_iff_eq]
      dsimp only [removed]
      rw [hflat_cnt_rep, hsum_toList]
      split_ifs with hd
      · rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
        · simp [show d - 1 + 1 = d by omega]
        · intro b _ hne; simp only [ite_eq_right_iff]; intro h
          exact absurd (Fin.ext (by dsimp only; omega)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun b _ => ?_
        simp only [ite_eq_right_iff]; intro h; exact absurd ⟨by omega, by omega⟩ hd
    have hcnt_bins : ((binsList.map fun x => List.replicate x.2 x.1).flatten).count d =
        if hd : 1 ≤ d ∧ d ≤ hp then keep ⟨d - 1, by omega⟩ else 0 := by
      have hflat_cnt_gen : ∀ (L : List (ℕ × ℕ)),
          ((L.map fun x => List.replicate x.2 x.1).flatten).count d =
          (L.map fun x => if x.1 = d then x.2 else 0).sum := by
        intro L; induction L with
        | nil => simp
        | cons x L ih =>
          simp only [List.map_cons, List.flatten_cons, List.count_append, ih, List.sum_cons,
            List.count_replicate, beq_iff_eq]
      rw [hflat_cnt_gen]
      simp only [binsList, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
      have hinner : ∀ b : Fin hp,
          ((splitOne b).map fun x => if x.1 = d then x.2 else 0).sum =
            if b.1 + 1 = d then keep b else 0 := fun b => by
        by_cases hbd : b.1 + 1 = d
        · simp only [hbd, ↓reduceIte]
          have hmap : (splitOne b).map (fun x => if x.1 = d then x.2 else 0) =
              (splitOne b).map Prod.snd :=
            List.map_congr_left fun x hx => by rw [(hsplit_props b x hx).1]; simp only [hbd, ↓reduceIte]
          rw [hmap, hsplit_sum b]
        · simp only [hbd, ↓reduceIte]
          have hmap : (splitOne b).map (fun x => if x.1 = d then x.2 else 0) =
              List.replicate (splitOne b).length 0 := by
            refine List.ext_get (by simp) fun i hi1 hi2 => ?_
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_replicate]
            rw [(hsplit_props b _ (List.getElem_mem _)).1]; simp only [hbd, ↓reduceIte]
          rw [hmap, List.sum_replicate, smul_zero]
      simp_rw [hinner]
      rw [hsum_toList]
      split_ifs with hd
      · rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
        · simp [show d - 1 + 1 = d by omega]
        · intro b _ hne; simp only [ite_eq_right_iff]; intro h
          exact absurd (Fin.ext (by dsimp only; omega)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun b _ => ?_
        simp only [ite_eq_right_iff]; intro h; exact absurd ⟨by omega, by omega⟩ hd
    rw [hcnt_rem, hcnt_bins]
    split_ifs with hd
    · have hle : keep ⟨d - 1, by omega⟩ ≤ c ⟨d - 1, by omega⟩ :=
        (le_min_iff.mp (hkeep_b ⟨d - 1, by omega⟩ (Finset.mem_univ _)).2).1
      have hce : c ⟨d - 1, by omega⟩ = PB.count d := by
        dsimp only [c]; congr 1; omega
      omega
    · exact (List.count_eq_zero.mpr fun hmem => hd (hPB_rng d hmem)).symm
  exact ⟨removed, bins, hrem_len, hrem_rng, hbins_props, hbins_sum, hms_eq⟩

private lemma sum_add_indicator {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (S : Finset α) :
    Finset.univ.sum (fun b => f b + if b ∈ S then 1 else 0) = Finset.univ.sum f + S.card := by
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1; ext b; simp

private lemma exists_interval_bin_packing_k0 {hp hq R δ : ℕ} (hhp : 1 ≤ hp) (hhq : 1 ≤ hq)
    (hR_small : R < hp + hq)
    (PB : List ℕ) (hPB_len : PB.length = R) (hPB_rng : ∀ b ∈ PB, 1 ≤ b ∧ b ≤ hp) :
    ∃ (removed : List ℕ) (bins : Fin hp → ℕ × ℕ),
      removed.length = 0 ∧
      (∀ b ∈ removed, 1 ≤ b ∧ b ≤ hp) ∧
      (∀ i : Fin hp, 1 ≤ (bins i).1 ∧ (bins i).1 ≤ hp ∧ 0 ≤ (bins i).2 ∧ (bins i).2 ≤ hq) ∧
      (Finset.univ.sum (fun i : Fin hp => (bins i).2) = R) ∧
      ((removed : Multiset ℕ) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) =
        (PB : Multiset ℕ)) := by
  let c : Fin hp → ℕ := fun b => PB.count (b.1 + 1)
  have hsum_c : Finset.univ.sum c = R := by
    have haux : ∀ l : List ℕ, (∀ b ∈ l, 1 ≤ b ∧ b ≤ hp) →
        Finset.univ.sum (fun b : Fin hp => l.count (b.1 + 1)) = l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hl a (List.mem_cons_self ..)
        let aF : Fin hp := ⟨a - 1, by omega⟩
        have hstep : Finset.univ.sum (fun b : Fin hp => (a :: l).count (b.1 + 1)) =
            Finset.univ.sum (fun b : Fin hp => l.count (b.1 + 1)) + 1 := by
          have : (fun b : Fin hp => (a :: l).count (b.1 + 1)) =
              fun b => l.count (b.1 + 1) + if b = aF then 1 else 0 := by
            funext b
            simp only [List.count_cons, beq_iff_eq, aF, Fin.ext_iff]
            split_ifs <;> omega
          rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        rw [hstep, ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), List.length_cons]
    exact (haux PB hPB_rng).trans hPB_len
  let m0 : Fin hp → ℕ := fun b => (c b + hq - 1) / hq
  have hm0_sum_le : Finset.univ.sum m0 ≤ hp := by
    by_contra hgt
    let P := Finset.univ.filter fun b : Fin hp => 0 < c b
    have hzero : ∀ b : Fin hp, c b = 0 → m0 b = 0 := fun b hb => by
      dsimp only [m0]; rw [hb, zero_add]; exact Nat.div_eq_of_lt (by omega)
    have hpos_bound : ∀ b ∈ P, c b ≥ (m0 b - 1) * hq + 1 := fun b hb => by
      have hpos : 0 < c b := (Finset.mem_filter.mp hb).2
      have hm0_eq : m0 b = (c b - 1) / hq + 1 := by
        dsimp only [m0]
        have hsub : c b + hq - 1 = (c b - 1) + hq := by omega
        rw [hsub, Nat.add_div_right _ (by omega)]
      have h1 : m0 b - 1 ≤ (c b - 1) / hq := by rw [hm0_eq, Nat.add_sub_cancel]
      have h2 : (m0 b - 1) * hq ≤ ((c b - 1) / hq) * hq := Nat.mul_le_mul_right hq h1
      have h3 : ((c b - 1) / hq) * hq ≤ c b - 1 := Nat.div_mul_le_self (c b - 1) hq
      omega
    have hsum_P : Finset.univ.sum m0 = P.sum m0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin hp => 0 < c b) m0]
      have h0 : (Finset.univ.filter fun b : Fin hp => ¬ 0 < c b).sum m0 = 0 :=
        Finset.sum_eq_zero fun b hb => hzero b (by have := (Finset.mem_filter.mp hb).2; omega)
      rw [h0, add_zero]
    have hR_ge : P.sum (fun b => (m0 b - 1) * hq + 1) ≤ R := by
      rw [← hsum_c]
      calc P.sum (fun b => (m0 b - 1) * hq + 1) ≤ P.sum c := Finset.sum_le_sum hpos_bound
        _ ≤ Finset.univ.sum c := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hP_pos : ∀ b ∈ P, 1 ≤ m0 b := fun b hb => by
      have hpos : 0 < c b := (Finset.mem_filter.mp hb).2
      dsimp only [m0]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hP_card_le : P.card ≤ P.sum m0 := by
      calc P.card = P.sum (fun _ => 1) := by simp
        _ ≤ P.sum m0 := Finset.sum_le_sum hP_pos
    have hcalc : P.sum (fun b => (m0 b - 1) * hq + 1) = (P.sum m0 - P.card) * hq + P.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_mul]
      congr 1; congr 1
      have h1 : P.sum (fun b => m0 b - 1) + P.card = P.sum m0 := by
        have hcard1 : P.card = P.sum (fun _ => 1) := by simp
        rw [hcard1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have := hP_pos b hb; omega
      omega
    have hP_le : P.card ≤ hp := by
      calc P.card ≤ (Finset.univ : Finset (Fin hp)).card := Finset.card_le_univ _
        _ = hp := Fintype.card_fin hp
    rw [hcalc, ← hsum_P] at hR_ge
    have hdiff : Finset.univ.sum m0 - P.card ≥ 1 + (hp - P.card) := by omega
    have hge1 : (1 + (hp - P.card)) * hq ≤ (Finset.univ.sum m0 - P.card) * hq :=
      Nat.mul_le_mul_right hq hdiff
    have hge2 : hp - P.card ≤ (hp - P.card) * hq := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hge1
    omega
  let m : Fin hp → ℕ := fun b => if b.1 = 0 then m0 b + (hp - Finset.univ.sum m0) else m0 b
  have hm_sum : Finset.univ.sum m = hp := by
    have h1 : Finset.univ.sum m = Finset.univ.sum m0 + (hp - Finset.univ.sum m0) := by
      have : m = fun b => m0 b + if b = ⟨0, hhp⟩ then hp - Finset.univ.sum m0 else 0 := by
        funext b; simp only [m, Fin.ext_iff]; split_ifs <;> omega
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    omega
  have hcap_hi : R ≤ Finset.univ.sum (fun b : Fin hp => min (c b) (m b * hq)) := by
    rw [← hsum_c]
    refine Finset.sum_le_sum fun b _ => le_min le_rfl ?_
    have hm_ge : m0 b ≤ m b := by dsimp only [m]; split_ifs <;> omega
    have hc_le : c b ≤ m0 b * hq := by
      dsimp only [m0]
      by_cases hc0 : c b = 0
      · simp [hc0]
      · have hdm := Nat.div_add_mod (c b + hq - 1) hq
        have hmlt := Nat.mod_lt (c b + hq - 1) (show 0 < hq by omega)
        have hmul : hq * ((c b + hq - 1) / hq) = ((c b + hq - 1) / hq) * hq := mul_comm _ _
        omega
    exact hc_le.trans (Nat.mul_le_mul_right hq hm_ge)
  obtain ⟨removed, bins, h1, h2, h3, h4, h5⟩ :=
    build_bins_from_m PB hPB_rng hsum_c m (k := 0) (hq := hq) (δ := δ)
      (by simp) (Or.inr rfl) (by omega) hm_sum (by simp) (by simpa using hcap_hi)
  exact ⟨removed, bins, by simpa using h1, h2, by simpa using h3, by simpa using h4, h5⟩

/-- **Unified Interval Bin-Packing Lemma (both `k = 0` when `R < hp + hq`, and `k = (R - δ) / (2 * hp) ≥ 1`
when `R ≥ hp + hq` and `S ≥ hp + hq`):** -/
lemma exists_interval_bin_packing {hp hq R δ : ℕ} (hhp : 1 ≤ hp) (hlt : hp < hq)
    (hδ : δ ≤ 1) (hS_cond : R < hp + hq ∨ R + hp + hq ≤ hp * hq + δ)
    (PB : List ℕ) (hPB_len : PB.length = R) (hPB_rng : ∀ b ∈ PB, 1 ≤ b ∧ b ≤ hp) :
    ∃ (k : ℕ) (removed : List ℕ) (bins : Fin hp → ℕ × ℕ),
      removed.length = k * hp ∧
      (∀ b ∈ removed, 1 ≤ b ∧ b ≤ hp) ∧
      (∀ i : Fin hp, 1 ≤ (bins i).1 ∧ (bins i).1 ≤ hp ∧ k ≤ (bins i).2 ∧ (bins i).2 ≤ hq - k) ∧
      (Finset.univ.sum (fun i : Fin hp => (bins i).2) = R - k * hp) ∧
      (k * hp ≤ R) ∧
      (2 * k * hp + δ ≤ R ∨ k = 0) ∧
      ((removed : Multiset ℕ) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) =
        (PB : Multiset ℕ)) := by
  by_cases hR_small : R < hp + hq
  · obtain ⟨removed, bins, h1, h2, h3, h4, h5⟩ :=
      exists_interval_bin_packing_k0 (δ := δ) hhp (by omega) hR_small PB hPB_len hPB_rng
    exact ⟨0, removed, bins, by simpa using h1, h2, by simpa using h3, by simpa using h4, by simp, Or.inr rfl, h5⟩
  · -- **Subcase 2 (`R ≥ hp + hq` and `R + hp + hq ≤ hp * hq + δ`):** `k = (R - δ) / (2 * hp) ≥ 1`!
    let c : Fin hp → ℕ := fun b => PB.count (b.1 + 1)
    have hsum_c : Finset.univ.sum c = R := by
      have haux : ∀ l : List ℕ, (∀ b ∈ l, 1 ≤ b ∧ b ≤ hp) →
          Finset.univ.sum (fun b : Fin hp => l.count (b.1 + 1)) = l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ih =>
          have ha := hl a (List.mem_cons_self ..)
          let aF : Fin hp := ⟨a - 1, by omega⟩
          have hstep : Finset.univ.sum (fun b : Fin hp => (a :: l).count (b.1 + 1)) =
              Finset.univ.sum (fun b : Fin hp => l.count (b.1 + 1)) + 1 := by
            have : (fun b : Fin hp => (a :: l).count (b.1 + 1)) =
                fun b => l.count (b.1 + 1) + if b = aF then 1 else 0 := by
              funext b
              simp only [List.count_cons, beq_iff_eq, aF, Fin.ext_iff]
              split_ifs <;> omega
            rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
          rw [hstep, ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), List.length_cons]
      exact (haux PB hPB_rng).trans hPB_len
    have hR_ge : hp + hq ≤ R := by omega
    have hS_large : R + hp + hq ≤ hp * hq + δ := hS_cond.resolve_left hR_small
    let k : ℕ := (R - δ) / (2 * hp)
    let C : ℕ := hq - k
    have hk_pos : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2k_le : 2 * k * hp + δ ≤ R := by
      have h1 : k * (2 * hp) ≤ R - δ := Nat.div_mul_le_self (R - δ) (2 * hp)
      have h2 : 2 * k * hp = k * (2 * hp) := by ring
      omega
    have hR_lt_2kp1 : R - δ < 2 * (k + 1) * hp := by
      have h1 : R - δ < k * (2 * hp) + 2 * hp := Nat.lt_div_mul_add (a := R - δ) (b := 2 * hp) (by omega)
      have h2 : k * (2 * hp) + 2 * hp = 2 * (k + 1) * hp := by ring
      omega
    have h2k_le_hqm2 : 2 * k + 2 ≤ hq := by
      have h1 : 2 * k * hp + hp < hp * hq := by omega
      have h2 : (2 * k + 1) * hp < hq * hp := by linarith
      have h3 : 2 * k + 1 < hq := Nat.lt_of_mul_lt_mul_right h2
      omega
    have hC_ge : k + 2 ≤ C := by dsimp only [C]; omega
    have hC_pos : 0 < C := by omega
    have hhp_ge3 : 3 ≤ hp := by nlinarith
    have hhq_ge5 : 5 ≤ hq := by nlinarith
    have hR2_bound : R * R ≤ 4 * k * C * hp * hp := by
      by_cases hk1 : k = 1
      · have hC4 : 4 ≤ C := by dsimp only [C]; omega
        have hR4 : R ≤ 4 * hp := by
          have : R - δ < 4 * hp := by rw [hk1] at hR_lt_2kp1; linarith
          omega
        calc R * R ≤ (4 * hp) * (4 * hp) := Nat.mul_le_mul hR4 hR4
          _ = 4 * 1 * 4 * hp * hp := by ring
          _ ≤ 4 * 1 * C * hp * hp := by
              have h1 := Nat.mul_le_mul_left (4 * 1) hC4
              have h2 := Nat.mul_le_mul_right (hp * hp) h1
              linarith
          _ = 4 * k * C * hp * hp := by rw [hk1]
      · have hk2 : 2 ≤ k := by omega
        by_cases hC3 : k + 3 ≤ C
        · have hR_le : R ≤ 2 * (k + 1) * hp := by omega
          have h1 : (k + 1) * (k + 1) ≤ k * C := by nlinarith
          calc R * R ≤ (2 * (k + 1) * hp) * (2 * (k + 1) * hp) := Nat.mul_le_mul hR_le hR_le
            _ = 4 * ((k + 1) * (k + 1)) * (hp * hp) := by ring
            _ ≤ 4 * (k * C) * (hp * hp) :=
                Nat.mul_le_mul_right (hp * hp) (Nat.mul_le_mul_left 4 h1)
            _ = 4 * k * C * hp * hp := by ring
        · have hCeq : C = k + 2 := by omega
          have hhqeq : hq = 2 * k + 2 := by dsimp only [C] at hCeq; omega
          have hR_le : R ≤ (2 * k + 1) * hp := by
            have : R + hp + (2 * k + 2) ≤ hp * (2 * k + 2) + δ := by rw [← hhqeq]; exact hS_large
            linarith
          have h1 : (2 * k + 1) * (2 * k + 1) ≤ 4 * k * C := by rw [hCeq]; nlinarith
          calc R * R ≤ ((2 * k + 1) * hp) * ((2 * k + 1) * hp) := Nat.mul_le_mul hR_le hR_le
            _ = ((2 * k + 1) * (2 * k + 1)) * (hp * hp) := by ring
            _ ≤ (4 * k * C) * (hp * hp) := Nat.mul_le_mul_right (hp * hp) h1
            _ = 4 * k * C * hp * hp := by ring
    let qb : Fin hp → ℕ := fun b => c b / C
    let rb : Fin hp → ℕ := fun b => c b % C
    let Q : ℕ := Finset.univ.sum qb
    have hcb_eq : ∀ b : Fin hp, c b = qb b * C + rb b := fun b => by
      dsimp only [qb, rb]; rw [mul_comm]; exact (Nat.div_add_mod (c b) C).symm
    have hrb_lt : ∀ b : Fin hp, rb b < C := fun b => Nat.mod_lt (c b) hC_pos
    have hQ_rem : Q * C + Finset.univ.sum rb = R := by
      rw [← hsum_c, show Q * C = Finset.univ.sum (fun b => qb b * C) by rw [← Finset.sum_mul]]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => (hcb_eq b).symm
    by_cases hQ_ge : hp ≤ Q
    · -- **Case I (`Q ≥ hp`):** choose `0 ≤ m b ≤ qb b` with `∑ m = hp`!
      obtain ⟨m, hm_b, hm_sum⟩ :=
        exists_between_finset Finset.univ (fun _ => 0) qb hp (fun _ _ => Nat.zero_le _) (by simp) hQ_ge
      have hm_lo : ∀ b : Fin hp, m b * k ≤ c b := fun b => by
        have h1 : m b ≤ qb b := (hm_b b (Finset.mem_univ b)).2
        have h2 := hcb_eq b
        nlinarith
      have hcap_hi : R - k * hp ≤ Finset.univ.sum (fun b : Fin hp => min (c b) (m b * C)) := by
        have heq : Finset.univ.sum (fun b : Fin hp => min (c b) (m b * C)) = hp * C := by
          have h1 : ∀ b ∈ (Finset.univ : Finset (Fin hp)), min (c b) (m b * C) = m b * C := fun b _ => by
            apply min_eq_right
            have hle : m b ≤ qb b := (hm_b b (Finset.mem_univ b)).2
            have h2 := hcb_eq b
            nlinarith
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hm_sum]
        rw [heq]
        have hhpC : hp * C + k * hp = hp * hq := by
          dsimp only [C]
          have : hp * (hq - k) + hp * k = hp * hq := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          linarith
        omega
      have hkhp_le : k * hp ≤ R := by
        have : 2 * k * hp = k * hp + k * hp := by ring
        omega
      obtain ⟨removed, bins, h1, h2, h3, h4, h5⟩ :=
        build_bins_from_m PB hPB_rng hsum_c m (k := k) (hq := hq) (δ := δ)
          hkhp_le (Or.inl h2k_le) (by omega) hm_sum hm_lo hcap_hi
      exact ⟨k, removed, bins, h1, h2, h3, h4, hkhp_le, Or.inl h2k_le, h5⟩
    · -- **Case II (`Q < hp`):** let `t := hp - Q ≥ 1`, `A := {b | k ≤ rb b}`!
      have hkhp_le : k * hp ≤ R := by
        have : 2 * k * hp = k * hp + k * hp := by ring
        omega
      let t : ℕ := hp - Q
      have ht_pos : 1 ≤ t := by omega
      have ht_le : t ≤ hp := by omega
      let A : Finset (Fin hp) := Finset.univ.filter fun b => k ≤ rb b
      by_cases hA_ge : t ≤ A.card
      · -- **Case IIa (`A.card ≥ t`):** choose `T` of card `t` maximizing `∑ b ∈ T, rb b`!
        let Pcards := (Finset.univ : Finset (Fin hp)).powersetCard t
        have hPcards_ne : Pcards.Nonempty := by
          obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hA_ge
          exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩⟩
        obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image Pcards (fun S => ∑ b ∈ S, rb b) hPcards_ne
        have hT_card : T.card = t := (Finset.mem_powersetCard.mp hT_mem).2
        -- Maximality implies `rb y ≤ rb x` for all `x ∈ T, y ∉ T`!
        have hT_dom : ∀ x ∈ T, ∀ y : Fin hp, y ∉ T → rb y ≤ rb x := by
          intro x hx y hy
          by_contra hlt
          let T' := insert y (T.erase x)
          have hy_not_er : y ∉ T.erase x := fun h => hy (Finset.mem_of_mem_erase h)
          have hT'_card : T'.card = t := by
            rw [Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hx, hT_card]; omega
          have hT'_mem : T' ∈ Pcards := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'_card⟩
          have hT'_sum : (∑ b ∈ T', rb b) + rb x = (∑ b ∈ T, rb b) + rb y := by
            dsimp only [T']
            rw [Finset.sum_insert hy_not_er]
            have h1 := Finset.sum_erase_add T rb hx
            omega
          have hle : ∑ b ∈ T', rb b ≤ ∑ b ∈ T, rb b := hT_max T' hT'_mem
          omega
        -- Every `x ∈ T` has `k ≤ rb x` (since `A.card ≥ t = T.card`)!
        have hT_ge_k : ∀ x ∈ T, k ≤ rb x := by
          intro x hx
          by_cases hxA : x ∈ A
          · exact (Finset.mem_filter.mp hxA).2
          · exfalso
            have hnot_sub : ¬ A ⊆ T := fun hsub => by
              exact hxA ((Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hx)
            obtain ⟨y, hyA, hyT⟩ := Finset.not_subset.mp hnot_sub
            have h1 := hT_dom x hx y hyT
            have h2 := (Finset.mem_filter.mp hyA).2
            have h3 : rb x < k := by
              by_contra hge
              exact hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            omega
        let m : Fin hp → ℕ := fun b => qb b + if b ∈ T then 1 else 0
        have hm_sum : Finset.univ.sum m = hp := by
          rw [show Finset.univ.sum m = Q + T.card from sum_add_indicator qb T, hT_card]
          dsimp only [t]; omega
        have hm_lo : ∀ b : Fin hp, m b * k ≤ c b := fun b => by
          dsimp only [m]; have hcb := hcb_eq b
          have hqbk : qb b * k ≤ qb b * C := Nat.mul_le_mul_left _ (by omega)
          split_ifs with hbT
          · have h1 := hT_ge_k b hbT; rw [Nat.add_mul, one_mul]; omega
          · rw [add_zero]; omega
        let Tc := Finset.univ \ T
        have hTc_card : Tc.card = Q := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hT_card]
          omega
        have hsum_split : Tc.sum rb + T.sum rb = Finset.univ.sum rb :=
          Finset.sum_sdiff (Finset.subset_univ T)
        have hcross : t * Tc.sum rb ≤ Q * T.sum rb := by
          have h1 : (T ×ˢ Tc).sum (fun p : Fin hp × Fin hp => rb p.2) ≤
              (T ×ˢ Tc).sum (fun p : Fin hp × Fin hp => rb p.1) := by
            refine Finset.sum_le_sum fun p hp' => ?_
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp'
            exact hT_dom p.1 hp1 p.2 (Finset.mem_sdiff.mp hp2).2
          rw [Finset.sum_product] at h1
          dsimp only at h1
          rw [Finset.sum_const, smul_eq_mul, hT_card] at h1
          have h2 : (T ×ˢ Tc).sum (fun p : Fin hp × Fin hp => rb p.1) = Q * T.sum rb := by
            rw [Finset.sum_product]
            dsimp only
            simp_rw [Finset.sum_const, smul_eq_mul, hTc_card]
            rw [← Finset.mul_sum]
          rw [h2] at h1; exact h1
        have hloss_bound : Tc.sum rb ≤ k * hp := by
          have h1 : hp * Tc.sum rb ≤ Q * Finset.univ.sum rb := by
            have hL : (t + Q) * Tc.sum rb = t * Tc.sum rb + Q * Tc.sum rb := by ring
            have hR : Q * (Tc.sum rb + T.sum rb) = Q * Tc.sum rb + Q * T.sum rb := by ring
            have hle : (t + Q) * Tc.sum rb ≤ Q * (Tc.sum rb + T.sum rb) := by omega
            rw [hsum_split] at hle
            have htQ : t + Q = hp := by omega
            rwa [htQ] at hle
          have hQrem_le : 4 * C * Q * Finset.univ.sum rb ≤ R * R := by
            have hsq : ∀ a b : ℕ, 4 * a * b ≤ (a + b) * (a + b) := fun a b => by
              rcases le_total a b with h | h
              · have heq : (a + b) * (a + b) = 4 * a * b + (b - a) * (b - a) := by zify [h]; ring
                omega
              · have heq : (a + b) * (a + b) = 4 * a * b + (a - b) * (a - b) := by zify [h]; ring
                omega
            have := hsq (Q * C) (Finset.univ.sum rb)
            rw [hQ_rem] at this
            linarith
          have hQrem_le2 : Q * Finset.univ.sum rb ≤ k * hp * hp := by
            have h4C : 4 * C * (Q * Finset.univ.sum rb) ≤ 4 * C * (k * hp * hp) := by linarith
            exact Nat.le_of_mul_le_mul_left h4C (by omega)
          have h3 : hp * Tc.sum rb ≤ hp * (k * hp) := by linarith
          exact Nat.le_of_mul_le_mul_left h3 (by omega)
        have hcap_hi : R - k * hp ≤ Finset.univ.sum (fun b : Fin hp => min (c b) (m b * C)) := by
          have hstep : Finset.univ.sum (fun b : Fin hp => min (c b) (m b * C)) + Tc.sum rb ≥ R := by
            rw [← hsum_c]
            have hT_part : T.sum (fun b => min (c b) (m b * C)) = T.sum c := by
              refine Finset.sum_congr rfl fun b hb => ?_
              apply min_eq_left
              dsimp only [m]; simp only [hb, ↓reduceIte]
              have hcb := hcb_eq b; have hrb := hrb_lt b
              rw [Nat.add_mul, one_mul]; omega
            have hTc_part : Tc.sum (fun b => min (c b) (m b * C)) + Tc.sum rb = Tc.sum c := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b hb => ?_
              have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
              dsimp only [m]; simp only [hbT, ↓reduceIte, add_zero]
              have hmin : min (c b) (qb b * C) = qb b * C :=
                min_eq_right (by rw [hcb_eq b]; exact Nat.le_add_right _ _)
              rw [hmin, ← hcb_eq b]
            have hfull1 : Tc.sum (fun b => min (c b) (m b * C)) + T.sum (fun b => min (c b) (m b * C)) =
                Finset.univ.sum (fun b => min (c b) (m b * C)) :=
              Finset.sum_sdiff (Finset.subset_univ T)
            have hfull2 : Tc.sum c + T.sum c = Finset.univ.sum c :=
              Finset.sum_sdiff (Finset.subset_univ T)
            omega
          omega
        obtain ⟨removed, bins, h1, h2, h3, h4, h5⟩ :=
          build_bins_from_m PB hPB_rng hsum_c m (k := k) (hq := hq) (δ := δ)
            hkhp_le (Or.inl h2k_le) (by omega) hm_sum hm_lo hcap_hi
        exact ⟨k, removed, bins, h1, h2, h3, h4, hkhp_le, Or.inl h2k_le, h5⟩
      · -- **Case IIb (`A.card < t`):** lift `m_base b = qb b + (b ∈ A)` up to `c b / k`!
        let m_base : Fin hp → ℕ := fun b => qb b + if b ∈ A then 1 else 0
        have hmbase_le : ∀ b ∈ (Finset.univ : Finset (Fin hp)), m_base b ≤ c b / k := fun b _ => by
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          dsimp only [m_base]; have hcb := hcb_eq b
          have hqbk : qb b * k ≤ qb b * C := Nat.mul_le_mul_left _ (by omega)
          split_ifs with hbA
          · have h1 := (Finset.mem_filter.mp hbA).2; rw [Nat.add_mul, one_mul]; omega
          · rw [add_zero]; omega
        have hmbase_sum : Finset.univ.sum m_base ≤ hp := by
          rw [show Finset.univ.sum m_base = Q + A.card from sum_add_indicator qb A]; omega
        have hdiv_sum : hp ≤ Finset.univ.sum (fun b : Fin hp => c b / k) := by
          have h1 : R ≤ Finset.univ.sum (fun b : Fin hp => k * (c b / k) + (k - 1)) := by
            rw [← hsum_c]
            refine Finset.sum_le_sum fun b _ => ?_
            have hmlt := Nat.mod_lt (c b) (show 0 < k by omega)
            calc c b = k * (c b / k) + c b % k := (Nat.div_add_mod (c b) k).symm
              _ ≤ k * (c b / k) + (k - 1) := by omega
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul] at h1
          have h2 : k * hp ≤ k * Finset.univ.sum (fun b : Fin hp => c b / k) := by
            have hk1 : hp * (k - 1) + hp = k * hp := by
              have : hp * (k - 1) + hp * 1 = hp * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hk_pos]
              linarith
            have h2k' : 2 * k * hp = k * hp + k * hp := by ring
            omega
          exact Nat.le_of_mul_le_mul_left h2 (by omega)
        obtain ⟨m, hm_b, hm_sum⟩ := exists_between_finset Finset.univ m_base (fun b => c b / k) hp
          hmbase_le hmbase_sum hdiv_sum
        have hm_lo : ∀ b : Fin hp, m b * k ≤ c b := fun b => by
          have h1 : m b ≤ c b / k := (hm_b b (Finset.mem_univ b)).2
          have h2 : (c b / k) * k ≤ c b := Nat.div_mul_le_self (c b) k
          exact (Nat.mul_le_mul_right k h1).trans h2
        have hcap_hi : R - k * hp ≤ Finset.univ.sum (fun b : Fin hp => min (c b) (m b * C)) := by
          have h1 : R ≤ Finset.univ.sum (fun b : Fin hp => min (c b) (m b * C) + k) := by
            rw [← hsum_c]
            refine Finset.sum_le_sum fun b _ => ?_
            have hlo : m_base b ≤ m b := (hm_b b (Finset.mem_univ b)).1
            have hcb := hcb_eq b
            have hrb := hrb_lt b
            change c b ≤ min (c b) (m b * C) + k
            by_cases hbA : b ∈ A
            · dsimp only [m_base] at hlo; simp only [hbA, ↓reduceIte] at hlo
              have hmul : (qb b + 1) * C ≤ m b * C := Nat.mul_le_mul_right C hlo
              rw [Nat.add_mul, one_mul] at hmul
              have hle : c b ≤ m b * C := by rw [hcb]; omega
              rw [min_eq_left hle]; omega
            · dsimp only [m_base] at hlo; simp only [hbA, ↓reduceIte, add_zero] at hlo
              have hrb_lt_k : rb b < k := by
                by_contra hge; exact hbA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              have hmul : qb b * C ≤ m b * C := Nat.mul_le_mul_right C hlo
              have hge : qb b * C ≤ min (c b) (m b * C) := le_min (by rw [hcb]; exact Nat.le_add_right _ _) hmul
              calc c b = qb b * C + rb b := hcb
                _ ≤ min (c b) (m b * C) + k := by omega
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul] at h1
          have hcomm : hp * k = k * hp := mul_comm _ _
          omega
        obtain ⟨removed, bins, h1, h2, h3, h4, h5⟩ :=
          build_bins_from_m PB hPB_rng hsum_c m (k := k) (hq := hq) (δ := δ)
            hkhp_le (Or.inl h2k_le) (by omega) hm_sum hm_lo hcap_hi
        exact ⟨k, removed, bins, h1, h2, h3, h4, hkhp_le, Or.inl h2k_le, h5⟩

/-! ## Section 4: CRT Grid Bijection, Edge-List Matchings, and Unified Even/Odd Grid Constructors -/

/-- Helper: in `Multiset ℕ`, `A + A = B + B` implies `A = B`. -/
private lemma multiset_eq_of_double_eq {A B : Multiset ℕ} (h : A + A = B + B) : A = B := by
  ext d
  have hc := congrArg (Multiset.count d) h
  simp only [Multiset.count_add] at hc
  omega

/-- Extract the canonical list of unordered edges `(x, μ x)` (with `x.val < (μ x).val`) from
any involution `μ : Equiv.Perm (ZMod v)`. -/
private noncomputable def matchingEdges (v : ℕ) [NeZero v] (μ : Equiv.Perm (ZMod v)) : List (ZMod v × ZMod v) :=
  ((Finset.univ.filter fun x : ZMod v => x.val < (μ x).val).toList).map fun x => (x, μ x)

/-- Endpoints of an edge list. -/
private def edgeEndpoints {α : Type*} (E : List (α × α)) : List α :=
  E.flatMap fun e => [e.1, e.2]

private lemma edgeEndpoints_append {α : Type*} (E₁ E₂ : List (α × α)) :
    edgeEndpoints (E₁ ++ E₂) = edgeEndpoints E₁ ++ edgeEndpoints E₂ := by
  simp [edgeEndpoints]

private lemma edgeEndpoints_map {α β : Type*} (f : α → β) (E : List (α × α)) :
    edgeEndpoints (E.map fun e => (f e.1, f e.2)) = (edgeEndpoints E).map f := by
  induction E with
  | nil => simp [edgeEndpoints]
  | cons e E ih =>
    simp only [edgeEndpoints, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

private lemma mem_edgeEndpoints {α : Type*} {E : List (α × α)} {z : α} :
    z ∈ edgeEndpoints E ↔ ∃ e ∈ E, z = e.1 ∨ z = e.2 := by
  simp [edgeEndpoints, List.mem_flatMap]

private lemma matchingEdges_props {v : ℕ} [NeZero v] (μ : Equiv.Perm (ZMod v)) (hμ : μ * μ = 1) :
    (edgeEndpoints (matchingEdges v μ)).Nodup ∧
    (∀ z : ZMod v, z ∈ edgeEndpoints (matchingEdges v μ) ↔ μ z ≠ z) ∧
    (∀ e ∈ matchingEdges v μ, e.2 = μ e.1) ∧
    (((matchingEdges v μ).map fun e => zmodDist v e.1 e.2 : Multiset ℕ) +
     ((matchingEdges v μ).map fun e => zmodDist v e.1 e.2 : Multiset ℕ) = doubleLengths v μ) := by
  have hμ_inv : ∀ x, μ (μ x) = x := fun x => by
    have := Equiv.Perm.congr_fun hμ x; simpa using this
  let S : Finset (ZMod v) := Finset.univ.filter fun x : ZMod v => x.val < (μ x).val
  have hS_disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ μ y := by
    intro x hx y hy hxy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    rw [hxy, hμ_inv] at h1; omega
  have hnodup : (edgeEndpoints (matchingEdges v μ)).Nodup := by
    have haux : ∀ (l : List (ZMod v)), l.Nodup → (∀ x ∈ l, x ∈ S) →
        (edgeEndpoints (l.map fun x => (x, μ x))).Nodup := by
      intro l hl hsub
      induction l with
      | nil => simp [edgeEndpoints]
      | cons a l ih =>
        obtain ⟨ha_not, hl'⟩ := List.nodup_cons.mp hl
        have haS : a ∈ S := hsub a (List.mem_cons_self ..)
        have hsub' : ∀ x ∈ l, x ∈ S := fun x hx => hsub x (List.mem_cons_of_mem a hx)
        simp only [List.map_cons, edgeEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨fun h => hS_disj a haS a haS h, ?_⟩, ?_, ih hl' hsub'⟩
        · intro hmem
          rw [List.mem_flatMap] at hmem
          obtain ⟨e, he, hae⟩ := hmem
          obtain ⟨x, hxl, rfl⟩ := List.mem_map.mp he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hae
          rcases hae with h1 | h1
          · exact ha_not (h1 ▸ hxl)
          · exact hS_disj a haS x (hsub' x hxl) h1
        · intro hmem
          rw [List.mem_flatMap] at hmem
          obtain ⟨e, he, hae⟩ := hmem
          obtain ⟨x, hxl, rfl⟩ := List.mem_map.mp he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hae
          rcases hae with h1 | h1
          · exact hS_disj x (hsub' x hxl) a haS h1.symm
          · exact ha_not (μ.injective h1 ▸ hxl)
    exact haux S.toList (Finset.nodup_toList _) (fun x hx => Finset.mem_toList.mp hx)
  have hmem : ∀ z : ZMod v, z ∈ edgeEndpoints (matchingEdges v μ) ↔ μ z ≠ z := fun z => by
    rw [mem_edgeEndpoints]
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        have hxS := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
        intro hfix; rw [hfix] at hxS; exact lt_irrefl _ hxS
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        have hxS := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
        intro hfix; dsimp only at hfix; rw [hμ_inv] at hfix; rw [← hfix] at hxS; exact lt_irrefl _ hxS
    · intro hne
      have hval_ne : z.val ≠ (μ z).val := fun h => hne (ZMod.val_injective v h).symm
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨(z, μ z), List.mem_map.mpr ⟨z, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩), rfl⟩, Or.inl rfl⟩
      · refine ⟨(μ z, μ (μ z)), List.mem_map.mpr ⟨μ z, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hμ_inv]; exact hgt⟩), rfl⟩,
          Or.inr (hμ_inv z).symm⟩
  have hpair : ∀ e ∈ matchingEdges v μ, e.2 = μ e.1 := fun e he => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; rfl
  have hdbl : (((matchingEdges v μ).map fun e => zmodDist v e.1 e.2 : Multiset ℕ) +
      ((matchingEdges v μ).map fun e => zmodDist v e.1 e.2 : Multiset ℕ) = doubleLengths v μ) := by
    have hmap_eq : (((matchingEdges v μ).map fun e => zmodDist v e.1 e.2 : List ℕ) : Multiset ℕ) =
        S.val.map fun x => zmodDist v x (μ x) := by
      dsimp only [matchingEdges]; rw [List.map_map, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hmap_eq]
    have hpart : (Finset.univ.filter fun x : ZMod v => μ x ≠ x) = S ∪ S.image μ := by
      ext x
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hne
        have hval_ne : x.val ≠ (μ x).val := fun h => hne (ZMod.val_injective v h).symm
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr ⟨μ x, by rw [hμ_inv]; exact hgt, hμ_inv x⟩
      · rintro (hlt | ⟨y, hy, rfl⟩)
        · intro h; rw [h] at hlt; exact lt_irrefl _ hlt
        · intro h; rw [hμ_inv] at h; rw [← h] at hy; exact lt_irrefl _ hy
    have hdisj : Disjoint S (S.image μ) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
      exact hS_disj (μ y) hx y hy rfl
    have hval_union : (S ∪ S.image μ).val = S.val + (S.image μ).val := by
      rw [← Finset.disjUnion_eq_union S (S.image μ) hdisj]; rfl
    rw [doubleLengths, hpart, hval_union, Multiset.map_add]
    congr 1
    have himg : (S.image μ).val = S.val.map μ := by
      rw [Finset.image_val_of_injOn (fun a _ b _ h => μ.injective h)]
    rw [himg, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_def, hμ_inv, zmodDist_comm]
  exact ⟨hnodup, hmem, hpair, hdbl⟩

/-- Build an involution `μ : Equiv.Perm (ZMod (2 * n + 1))` from any list `E` of disjoint edges
(`(edgeEndpoints E).Nodup`), with exact `doubleLengths = L + L` where `L` is the edge distances. -/
private lemma exists_matching_of_disjoint_edges {n : ℕ}
    (E : List (ZMod (2 * n + 1) × ZMod (2 * n + 1)))
    (hnodup : (edgeEndpoints E).Nodup) :
    ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
      μ * μ = 1 ∧
      (∀ z, μ z ≠ z ↔ z ∈ edgeEndpoints E) ∧
      doubleLengths (2 * n + 1) μ =
        ((E.map fun e => zmodDist (2 * n + 1) e.1 e.2 : List ℕ) : Multiset ℕ) +
        ((E.map fun e => zmodDist (2 * n + 1) e.1 e.2 : List ℕ) : Multiset ℕ) := by
  induction E with
  | nil =>
    refine ⟨1, by simp, fun z => by simp [edgeEndpoints], ?_⟩
    simp [doubleLengths]
  | cons e E ih =>
    simp only [edgeEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at hnodup
    obtain ⟨⟨hne, he1_not⟩, he2_not, hnodup'⟩ := hnodup
    obtain ⟨μ', hμ'_inv, hμ'_supp, hμ'_dbl⟩ := ih hnodup'
    have he1_fix : μ' e.1 = e.1 := by_contra fun h => he1_not ((hμ'_supp e.1).mp h)
    have he2_fix : μ' e.2 = e.2 := by_contra fun h => he2_not ((hμ'_supp e.2).mp h)
    obtain ⟨hinv1, hdbl1, hfix1⟩ := add_edge_perm μ' hμ'_inv hne he1_fix he2_fix
    refine ⟨μ' * Equiv.swap e.1 e.2, hinv1, fun z => ?_, ?_⟩
    · rw [ne_eq, hfix1]
      simp only [edgeEndpoints, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
      by_cases h1 : z = e.1
      · simp [h1]
      · by_cases h2 : z = e.2
        · simp [h2]
        · have hz' := hμ'_supp z
          dsimp only [edgeEndpoints] at hz'
          constructor
          · intro h; exact Or.inr (Or.inr (hz'.mp (fun hfix => h ⟨h1, h2, hfix⟩)))
          · rintro (rfl | rfl | hm)
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact fun ⟨_, _, hfix⟩ => hz'.mpr hm hfix
    · rw [hdbl1, hμ'_dbl, List.map_cons]
      simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]

/-- Wrapper of `exists_matching_of_disjoint_edges` for arbitrary odd `v = 2 * n + 1`. -/
private lemma exists_matching_of_disjoint_edges_odd {v n : ℕ} [NeZero v] (hv : v = 2 * n + 1)
    (E : List (ZMod v × ZMod v)) (hnodup : (edgeEndpoints E).Nodup) :
    ∃ μ : Equiv.Perm (ZMod v),
      μ * μ = 1 ∧
      (∀ z, μ z ≠ z ↔ z ∈ edgeEndpoints E) ∧
      doubleLengths v μ =
        ((E.map fun e => zmodDist v e.1 e.2 : List ℕ) : Multiset ℕ) +
        ((E.map fun e => zmodDist v e.1 e.2 : List ℕ) : Multiset ℕ) := by
  subst hv; exact exists_matching_of_disjoint_edges E hnodup

/-- Delete any sub-multiset `D` from a matching `μ`: if `doubleLengths v μ = (L + D) + (L + D)`,
then there exists a partial matching `μ'` with `doubleLengths v μ' = L + L`. -/
private lemma del_submultiset_from_matching {n : ℕ} (D : List ℕ) :
    ∀ (L : Multiset ℕ) (μ : Equiv.Perm (ZMod (2 * n + 1))),
      μ * μ = 1 →
      doubleLengths (2 * n + 1) μ = (L + (D : Multiset ℕ)) + (L + (D : Multiset ℕ)) →
      ∃ μ' : Equiv.Perm (ZMod (2 * n + 1)),
        μ' * μ' = 1 ∧ doubleLengths (2 * n + 1) μ' = L + L := by
  induction D with
  | nil =>
    intro L μ hμ hdbl; exact ⟨μ, hμ, by simpa using hdbl⟩
  | cons d D ih =>
    intro L μ hμ hdbl
    have hd_mem : d ∈ doubleLengths (2 * n + 1) μ := by
      rw [hdbl]; simp
    simp only [doubleLengths, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and] at hd_mem
    obtain ⟨x, hx_ne, hx_dist⟩ := hd_mem
    obtain ⟨hinv1, hdbl1, _⟩ := del_edge_perm μ hμ hx_ne.symm rfl
    have hdbl1' : doubleLengths (2 * n + 1) (μ * Equiv.swap x (μ x)) =
        (L + (D : Multiset ℕ)) + (L + (D : Multiset ℕ)) := by
      have hsum : d ::ₘ d ::ₘ doubleLengths (2 * n + 1) (μ * Equiv.swap x (μ x)) =
          d ::ₘ d ::ₘ ((L + (D : Multiset ℕ)) + (L + (D : Multiset ℕ))) := by
        rw [← hx_dist, ← hdbl1, hdbl, hx_dist]
        simp only [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
      exact Multiset.cons_inj_right d |>.mp (Multiset.cons_inj_right d |>.mp hsum)
    exact ih L (μ * Equiv.swap x (μ x)) hinv1 hdbl1'

/-- Any list `V` of length `≤ hq` of units in `{1, ..., hq}` (coprime to `q = 2 * hq + 1`) admits
a partial matching `μ` on `ZMod q` with `doubleLengths q μ = V + V`. -/
private lemma exists_partial_matching_units {hq : ℕ} (V : List ℕ) (hV_len : V.length ≤ hq)
    (hV : ∀ a ∈ V, 1 ≤ a ∧ a ≤ hq ∧ Nat.Coprime a (2 * hq + 1)) :
    ∃ μ : Equiv.Perm (ZMod (2 * hq + 1)),
      μ * μ = 1 ∧ doubleLengths (2 * hq + 1) μ = (V : Multiset ℕ) + (V : Multiset ℕ) := by
  let D := List.replicate (hq - V.length) 1
  let V_full := V ++ D
  have hlen : V_full.length = hq := by simp [V_full, D]; omega
  have hfull : ∀ a ∈ V_full, 1 ≤ a ∧ a ≤ hq ∧ Nat.Coprime a (2 * hq + 1) := by
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hV a h1
    · have ha1 := (List.mem_replicate.mp h2).2
      subst ha1
      exact ⟨le_rfl, by
        by_cases h0 : hq = 0
        · simp [D, h0] at h2
        · omega, Nat.coprime_one_left _⟩
  obtain ⟨μ, hμ, _, hdbl⟩ := exists_near1Factor_units V_full hlen hfull
  have hdbl' : doubleLengths (2 * hq + 1) μ =
      ((V : Multiset ℕ) + (D : Multiset ℕ)) + ((V : Multiset ℕ) + (D : Multiset ℕ)) := by
    simpa [V_full, Multiset.coe_add] using hdbl
  exact del_submultiset_from_matching D (V : Multiset ℕ) μ hμ hdbl'

/-- **CRT Grid Bijection `crtGridEquiv`:**
For coprime `p, q`, `(r, s) ↦ (ZMod.chineseRemainder hcop).symm ((q : ZMod p) * r, (p : ZMod q) * s)`
is a bijection `ZMod p × ZMod q ≃ ZMod (p * q)` that scales vertical cyclic distances by `p`
and horizontal cyclic distances by `q`. -/
private noncomputable def crtGridEquiv {p q : ℕ} [NeZero p] [NeZero q]
    (hcop : Nat.Coprime p q) : ZMod p × ZMod q ≃ ZMod (p * q) :=
  let uq : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop.symm
  let up : (ZMod q)ˣ := ZMod.unitOfCoprime p hcop
  { toFun := fun x => (ZMod.chineseRemainder hcop).symm ((uq : ZMod p) * x.1, (up : ZMod q) * x.2)
    invFun := fun z =>
      let w := ZMod.chineseRemainder hcop z
      ((uq⁻¹ : (ZMod p)ˣ) * w.1, (up⁻¹ : (ZMod q)ˣ) * w.2)
    left_inv := fun ⟨r, s⟩ => by
      simp only [RingEquiv.apply_symm_apply]
      ext
      · change ((uq⁻¹ : (ZMod p)ˣ) : ZMod p) * ((uq : ZMod p) * r) = r
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      · change ((up⁻¹ : (ZMod q)ˣ) : ZMod q) * ((up : ZMod q) * s) = s
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    right_inv := fun z => by
      dsimp only
      have h1 : (uq : ZMod p) * (((uq⁻¹ : (ZMod p)ˣ) : ZMod p) * (ZMod.chineseRemainder hcop z).1) =
          (ZMod.chineseRemainder hcop z).1 := by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have h2 : (up : ZMod q) * (((up⁻¹ : (ZMod q)ˣ) : ZMod q) * (ZMod.chineseRemainder hcop z).2) =
          (ZMod.chineseRemainder hcop z).2 := by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [h1, h2, Prod.mk.eta, RingEquiv.symm_apply_apply] }

private lemma crtGridEquiv_vertical_dist {p q : ℕ} [NeZero p] [NeZero q]
    (hcop : Nat.Coprime p q) (r : ZMod p) (s₁ s₂ : ZMod q) :
    zmodDist (p * q) (crtGridEquiv hcop (r, s₁)) (crtGridEquiv hcop (r, s₂)) =
      p * zmodDist q s₁ s₂ := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  have hval_pair : ∀ a b : ZMod q,
      (crtGridEquiv hcop (r, a) - crtGridEquiv hcop (r, b)).val = p * (a - b).val := by
    intro a b
    have hd_lt : (a - b).val < q := ZMod.val_lt (a - b)
    have hdiff : crtGridEquiv hcop (r, a) - crtGridEquiv hcop (r, b) = ((p * (a - b).val : ℕ) : ZMod (p * q)) := by
      apply (ZMod.chineseRemainder hcop).injective
      rw [map_sub, map_natCast]
      dsimp only [crtGridEquiv, Equiv.coe_fn_mk]
      rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      ext
      · change (ZMod.unitOfCoprime q hcop.symm : ZMod p) * r - (ZMod.unitOfCoprime q hcop.symm : ZMod p) * r =
          ((p * (a - b).val : ℕ) : ZMod p)
        rw [sub_self, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · change (ZMod.unitOfCoprime p hcop : ZMod q) * a - (ZMod.unitOfCoprime p hcop : ZMod q) * b =
          ((p * (a - b).val : ℕ) : ZMod q)
        rw [ZMod.coe_unitOfCoprime, Nat.cast_mul, ZMod.natCast_zmod_val]
        ring
    rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hd_lt hp_pos)]
  simp only [zmodDist, hval_pair s₁ s₂, hval_pair s₂ s₁]
  rcases le_total (s₁ - s₂).val (s₂ - s₁).val with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left p h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left p h)]

private lemma crtGridEquiv_horizontal_dist {p q : ℕ} [NeZero p] [NeZero q]
    (hcop : Nat.Coprime p q) (r₁ r₂ : ZMod p) (s : ZMod q) :
    zmodDist (p * q) (crtGridEquiv hcop (r₁, s)) (crtGridEquiv hcop (r₂, s)) =
      q * zmodDist p r₁ r₂ := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  have hval_pair : ∀ a b : ZMod p,
      (crtGridEquiv hcop (a, s) - crtGridEquiv hcop (b, s)).val = q * (a - b).val := by
    intro a b
    have hd_lt : (a - b).val < p := ZMod.val_lt (a - b)
    have hdiff : crtGridEquiv hcop (a, s) - crtGridEquiv hcop (b, s) = ((q * (a - b).val : ℕ) : ZMod (p * q)) := by
      apply (ZMod.chineseRemainder hcop).injective
      rw [map_sub, map_natCast]
      dsimp only [crtGridEquiv, Equiv.coe_fn_mk]
      rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      ext
      · change (ZMod.unitOfCoprime q hcop.symm : ZMod p) * a - (ZMod.unitOfCoprime q hcop.symm : ZMod p) * b =
          ((q * (a - b).val : ℕ) : ZMod p)
        rw [ZMod.coe_unitOfCoprime, Nat.cast_mul, ZMod.natCast_zmod_val]
        ring
      · change (ZMod.unitOfCoprime p hcop : ZMod q) * s - (ZMod.unitOfCoprime p hcop : ZMod q) * s =
          ((q * (a - b).val : ℕ) : ZMod q)
        rw [sub_self, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [mul_comm p q]; exact Nat.mul_lt_mul_of_pos_left hd_lt hq_pos)]
  simp only [zmodDist, hval_pair r₁ r₂, hval_pair r₂ r₁]
  rcases le_total (r₁ - r₂).val (r₂ - r₁).val with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left q h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left q h)]

/-- Helper: decompose a list `L` into `hp` slices `slices : Fin hp → List ℕ` of prescribed lengths
`len : Fin hp → ℕ` summing to `L.length`. -/
private lemma split_list_by_lens {hp : ℕ} (len : Fin hp → ℕ) (L : List ℕ)
    (hsum : Finset.univ.sum len = L.length) :
    ∃ slices : Fin hp → List ℕ,
      (∀ i : Fin hp, (slices i).length = len i) ∧
      (Finset.univ.val.bind (fun i : Fin hp => (slices i : Multiset ℕ)) = (L : Multiset ℕ)) := by
  induction hp generalizing L with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have hsum0 : 0 = L.length := by simpa using hsum
    have hLnil : L = [] := List.eq_nil_of_length_eq_zero hsum0.symm
    rw [hLnil]; rfl
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hsum
    let headL := L.take (len 0)
    let tailL := L.drop (len 0)
    have hhead_len : headL.length = len 0 := by simp [headL]; omega
    have htail_len : tailL.length = Finset.univ.sum (fun i : Fin m => len i.succ) := by
      simp [tailL]; omega
    obtain ⟨slices', hs'_len, hs'_ms⟩ := ih (fun i => len i.succ) tailL htail_len.symm
    refine ⟨Fin.cons headL slices', fun i => ?_, ?_⟩
    · refine Fin.cases ?_ ?_ i
      · simpa using hhead_len
      · intro j; simpa using hs'_len j
    · have huniv : (Finset.univ : Finset (Fin (m + 1))).val =
          (0 : Fin (m + 1)) ::ₘ (Finset.univ : Finset (Fin m)).val.map Fin.succ := by
        have h1 : (Finset.univ : Finset (Fin (m + 1))) =
            Finset.cons 0 ((Finset.univ : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective _⟩) (by simp) := by
          ext i; refine Fin.cases (by simp) (fun j => by simp) i
        rw [h1, Finset.cons_val]; rfl
      rw [huniv, Multiset.cons_bind, Multiset.bind_map]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hs'_ms, Multiset.coe_add, List.take_append_drop]

/-- Helper: given `β : Fin hp → ℕ` in `{1..hp}` coprime to `p = 2 * hp + 1`, produce `hp` disjoint
column-pairs `(r₁ i, r₂ i)` in `ZMod p \ {0}` with `zmodDist p (r₁ i) (r₂ i) = β i`. -/
private lemma exists_col_pairs {hp : ℕ} (β : Fin hp → ℕ)
    (hβ : ∀ i : Fin hp, 1 ≤ β i ∧ β i ≤ hp ∧ Nat.Coprime (β i) (2 * hp + 1)) :
    ∃ r₁ r₂ : Fin hp → ZMod (2 * hp + 1),
      (∀ i, r₁ i ≠ 0 ∧ r₂ i ≠ 0) ∧
      Function.Injective (fun s : Fin hp ⊕ Fin hp => Sum.elim r₁ r₂ s) ∧
      (∀ i, zmodDist (2 * hp + 1) (r₁ i) (r₂ i) = β i) ∧
      (∀ r : ZMod (2 * hp + 1), r ≠ 0 → ∃ i : Fin hp, r = r₁ i ∨ r = r₂ i) := by
  let p := 2 * hp + 1
  obtain ⟨π, hπ_inv, hπ_holes, hπ_dbl⟩ :=
    exists_near1Factor_units (n := hp) (List.ofFn β) (by simp) (fun d hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact hβ i)
  obtain ⟨pairs, hinj, hdist⟩ :=
    exists_pairs_of_near1Factor β (fun i => ⟨(hβ i).1, (hβ i).2.1⟩) π hπ_inv hπ_holes hπ_dbl
  let r₁ : Fin hp → ZMod p := fun i => ((pairs i).1.succ.1 : ZMod p)
  let r₂ : Fin hp → ZMod p := fun i => ((pairs i).2.succ.1 : ZMod p)
  have hcast_inj : Function.Injective (fun x : Fin (2 * hp) => ((x.succ.1 : ℕ) : ZMod p)) := by
    intro a b heq
    have ha := a.2; have hb := b.2
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show a.succ.1 < p by dsimp only [p]; omega),
      Nat.mod_eq_of_lt (show b.succ.1 < p by dsimp only [p]; omega)] at h1
    exact Fin.ext (by simp only [Fin.val_succ] at h1; omega)
  have hne0 : ∀ i, r₁ i ≠ 0 ∧ r₂ i ≠ 0 := fun i => by
    have h1lt := (pairs i).1.2; have h2lt := (pairs i).2.2
    constructor
    · intro h
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show (pairs i).1.succ.1 < p by dsimp only [p]; omega), ZMod.val_zero] at h1
      simp only [Fin.val_succ] at h1; omega
    · intro h
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show (pairs i).2.succ.1 < p by dsimp only [p]; omega), ZMod.val_zero] at h1
      simp only [Fin.val_succ] at h1; omega
  have hr_inj : Function.Injective (fun s : Fin hp ⊕ Fin hp => Sum.elim r₁ r₂ s) := by
    intro s₁ s₂ heq
    apply hinj
    apply hcast_inj
    cases s₁ <;> cases s₂ <;> simpa [r₁, r₂] using heq
  have hr_dist : ∀ i, zmodDist p (r₁ i) (r₂ i) = β i := fun i => by
    rcases hdist i with h | h
    · rw [zmodDist_comm]
      exact zmodDist_eq_of_sub (hβ i).2.1 (Or.inl (by dsimp only [r₁, r₂]; linear_combination h))
    · exact zmodDist_eq_of_sub (hβ i).2.1 (Or.inl (by dsimp only [r₁, r₂]; linear_combination h))
  have hcov : ∀ r : ZMod p, r ≠ 0 → ∃ i : Fin hp, r = r₁ i ∨ r = r₂ i := by
    let img := (Finset.univ : Finset (Fin hp ⊕ Fin hp)).image (fun s => Sum.elim r₁ r₂ s)
    have himg_sub : img ⊆ Finset.univ.erase 0 := by
      intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      cases s with
      | inl i => exact (hne0 i).1
      | inr i => exact (hne0 i).2
    have himg_card : img.card = 2 * hp := by
      rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      omega
    have her_card : (Finset.univ.erase (0 : ZMod p)).card = 2 * hp := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
    have heq : img = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro r hr
    have hmem : r ∈ img := by rw [heq]; exact Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hmem
    cases s with
    | inl i => exact ⟨i, Or.inl rfl⟩
    | inr i => exact ⟨i, Or.inr rfl⟩
  exact ⟨r₁, r₂, hne0, hr_inj, hr_dist, hcov⟩

/-- Helper: coerce a flattened mapped list to `Multiset.bind`. -/
private lemma list_flatten_map_coe {α : Type} (l : List α) (g : α → List ℕ) :
    ((l.map g).flatten : Multiset ℕ) = (l : Multiset α).bind (fun i => (g i : Multiset ℕ)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.flatten_cons, ← Multiset.coe_add, ih, ← Multiset.cons_coe,
      Multiset.cons_bind]

/-- Helper: transport a matching existential across an equality of moduli `v₁ = v₂`. -/
private lemma cast_matching_eq {v₁ v₂ : ℕ} [NeZero v₁] [NeZero v₂] (h : v₁ = v₂) {M : Multiset ℕ}
    (hex : ∃ μ : Equiv.Perm (ZMod v₁), μ * μ = 1 ∧ doubleLengths v₁ μ = M) :
    ∃ μ : Equiv.Perm (ZMod v₂), μ * μ = 1 ∧ doubleLengths v₂ μ = M := by
  subst h; exact hex

/-- **Unified Even-Parity Grid Constructor (`δ = 0`, any `k ≥ 0`):**
Constructs a near `1`-factor (in fact a partial matching with `doubleLengths = (p*A + q*B) + (p*A + q*B)`)
on `ZMod (p * q)` from:
- `remA` (length `hq`), `PA` (length `S`), `remB` (length `hp`), `removed` (length `k * hp`),
- `bins : Fin hp → ℕ × ℕ` with `(bins i).2 ∈ [k, hq - k]` and `∑ (bins i).2 = R - k * hp` (`S + R = hp * hq`). -/
private lemma exists_grid_matching_even {hp hq k : ℕ} (_hhp : 1 ≤ hp) (_hhq : 1 ≤ hq)
    (hpq_ne : 2 * hp + 1 ≠ 2 * hq + 1)
    (hp_prime : (2 * hp + 1).Prime) (hq_prime : (2 * hq + 1).Prime)
    (h2k : 2 * k + 1 < 2 * hq + 1)
    (remA PA remB removed : List ℕ) (bins : Fin hp → ℕ × ℕ)
    (hremA_len : remA.length = hq) (hremA_rng : ∀ a ∈ remA, 1 ≤ a ∧ a ≤ hq)
    (hPA_rng : ∀ a ∈ PA, 1 ≤ a ∧ a ≤ hq)
    (hremB_len : remB.length = hp) (hremB_rng : ∀ b ∈ remB, 1 ≤ b ∧ b ≤ hp)
    (hrem_len : removed.length = k * hp) (hrem_rng : ∀ b ∈ removed, 1 ≤ b ∧ b ≤ hp)
    (hbins_props : ∀ i : Fin hp, 1 ≤ (bins i).1 ∧ (bins i).1 ≤ hp ∧ k ≤ (bins i).2 ∧ (bins i).2 ≤ hq - k)
    (hS_sum : Finset.univ.sum (fun i : Fin hp => hq - k - (bins i).2) = PA.length) :
    let p := 2 * hp + 1
    let q := 2 * hq + 1
    let A_ms : Multiset ℕ := (PA : Multiset ℕ) + (PA : Multiset ℕ) + (remA : Multiset ℕ)
    let B_ms : Multiset ℕ := (removed : Multiset ℕ) + (removed : Multiset ℕ) +
      Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
      Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
      (remB : Multiset ℕ)
    let L_ms : Multiset ℕ := A_ms.map (p * ·) + B_ms.map (q * ·)
    ∃ μ : Equiv.Perm (ZMod (p * q)),
      μ * μ = 1 ∧ doubleLengths (p * q) μ = L_ms + L_ms := by
  let p := 2 * hp + 1
  let q := 2 * hq + 1
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne
  have hcop_p : ∀ b : ℕ, 1 ≤ b → b ≤ hp → Nat.Coprime b p := fun b h1 h2 =>
    (hp_prime.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega).symm
  have hcop_q : ∀ a : ℕ, 1 ≤ a → a ≤ hq → Nat.Coprime a q := fun a h1 h2 =>
    (hq_prime.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega).symm
  -- 1. Column `0`: near `1`-factor `μ_col0` for `remA` with unique hole `0`:
  obtain ⟨μ_col0, hcol0_inv, hcol0_holes, hcol0_dbl⟩ :=
    exists_near1Factor_units remA hremA_len (fun a ha => ⟨(hremA_rng a ha).1, (hremA_rng a ha).2,
      hcop_q a (hremA_rng a ha).1 (hremA_rng a ha).2⟩)
  -- 2. Row `0`: near `1`-factor `π_row0` for `remB` with unique hole `0`:
  obtain ⟨π_row0, hrow0_inv, hrow0_holes, hrow0_dbl⟩ :=
    exists_near1Factor_units remB hremB_len (fun b hb => ⟨(hremB_rng b hb).1, (hremB_rng b hb).2,
      hcop_p b (hremB_rng b hb).1 (hremB_rng b hb).2⟩)
  -- 3. Column-pairs `(r₁ i, r₂ i)` for `β_i = (bins i).1`:
  obtain ⟨r₁, r₂, hr_ne0, hr_inj, hr_dist, _⟩ :=
    exists_col_pairs (fun i => (bins i).1) (fun i =>
      ⟨(hbins_props i).1, (hbins_props i).2.1, hcop_p _ (hbins_props i).1 (hbins_props i).2.1⟩)
  -- 4. Peeled rows `1..2k`: split `removed` into `k` chunks of length `hp`, realize each as `π_peel j`:
  obtain ⟨chunks, hchunks_len, hchunks_ms⟩ :=
    split_list_by_lens (fun _ : Fin k => hp) removed (by simp [hrem_len])
  have hchunks_rng : ∀ (j : Fin k) (b : ℕ), b ∈ chunks j → 1 ≤ b ∧ b ≤ hp := by
    intro j b hb
    have hmem : b ∈ (removed : Multiset ℕ) := by
      rw [← hchunks_ms, Multiset.mem_bind]
      exact ⟨j, Finset.mem_univ j, hb⟩
    exact hrem_rng b hmem
  have hex_peel : ∀ j : Fin k, ∃ π : Equiv.Perm (ZMod p),
      π * π = 1 ∧ (∀ r, π r = r ↔ r = 0) ∧
      doubleLengths p π = (chunks j : Multiset ℕ) + (chunks j : Multiset ℕ) := fun j =>
    exists_near1Factor_units (chunks j) (hchunks_len j) (fun b hb =>
      ⟨(hchunks_rng j b hb).1, (hchunks_rng j b hb).2, hcop_p b (hchunks_rng j b hb).1 (hchunks_rng j b hb).2⟩)
  choose π_peel hpeel_inv hpeel_holes hpeel_dbl using hex_peel
  -- 5. Bin vertical matchings `μ_bin i` via FSML avoiding `{0, 1, ..., 2 * k}`!
  obtain ⟨Vs, hVs_len, hVs_ms⟩ :=
    split_list_by_lens (fun i : Fin hp => hq - k - (bins i).2) PA hS_sum
  have hVs_rng : ∀ (i : Fin hp) (a : ℕ), a ∈ Vs i → 1 ≤ a ∧ a ≤ hq := by
    intro i a ha
    have hmem : a ∈ (PA : Multiset ℕ) := by
      rw [← hVs_ms, Multiset.mem_bind]
      exact ⟨i, Finset.mem_univ i, ha⟩
    exact hPA_rng a hmem
  have hex_bin : ∀ i : Fin hp, ∃ μi : Equiv.Perm (ZMod q),
      μi * μi = 1 ∧
      doubleLengths q μi = (Vs i : Multiset ℕ) + (Vs i : Multiset ℕ) ∧
      (∀ t : ℕ, t < 2 * k + 1 → μi (t : ZMod q) = (t : ZMod q)) := by
    intro i
    have hlen_le : (Vs i).length ≤ hq := by rw [hVs_len i]; omega
    obtain ⟨μ0, hμ0_inv, hμ0_dbl⟩ :=
      exists_partial_matching_units (Vs i) hlen_le (fun a ha =>
        ⟨(hVs_rng i a ha).1, (hVs_rng i a ha).2, hcop_q a (hVs_rng i a ha).1 (hVs_rng i a ha).2⟩)
    have hholes_card : (Finset.univ.filter fun z : ZMod q => μ0 z = z).card =
        2 * k + 2 * (bins i).2 + 1 := by
      have hnon : (Finset.univ.filter fun z : ZMod q => μ0 z ≠ z).card = 2 * (Vs i).length := by
        have h1 := congrArg Multiset.card hμ0_dbl
        simp only [doubleLengths, Multiset.card_map, Finset.card_val, Multiset.card_add,
          Multiset.coe_card] at h1
        dsimp only [q] at h1 ⊢; omega
      have htot : (Finset.univ.filter fun z : ZMod q => μ0 z = z).card +
          (Finset.univ.filter fun z : ZMod q => μ0 z ≠ z).card = q := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : (Finset.univ.filter fun z : ZMod q => μ0 z = z) ∪
            (Finset.univ.filter fun z : ZMod q => μ0 z ≠ z) = Finset.univ := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hun, Finset.card_univ, ZMod.card]
      have hbp := hbins_props i
      have hvl := hVs_len i
      omega
    have hL_bound : 2 * (2 * k + 1) ≤ (Finset.univ.filter fun z : ZMod q => μ0 z = z).card + 1 := by
      rw [hholes_card]; have := (hbins_props i).2.2.1; omega
    obtain ⟨μi, hμi_inv, hμi_dbl, hμi_init⟩ := matching_interval_holes μ0 hμ0_inv hL_bound
    exact ⟨μi, hμi_inv, hμi_dbl.trans hμ0_dbl, hμi_init⟩
  choose μ_bin hbin_inv hbin_dbl hbin_init using hex_bin
  -- Define `H_bin i` = hole rows of `μ_bin i` outside `{0, ..., 2 * k}` (card = `2 * (bins i).2`)!
  let initRows : Finset (ZMod q) := (Finset.range (2 * k + 1)).image (Nat.cast : ℕ → ZMod q)
  have hinit_card : initRows.card = 2 * k + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb heq
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
  let H_bin (i : Fin hp) : Finset (ZMod q) :=
    (Finset.univ.filter fun s : ZMod q => μ_bin i s = s) \ initRows
  have hH_card : ∀ i : Fin hp, (H_bin i).card = 2 * (bins i).2 := fun i => by
    have hsub : initRows ⊆ Finset.univ.filter fun s : ZMod q => μ_bin i s = s := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbin_init i t (Finset.mem_range.mp ht)⟩
    have hholes : (Finset.univ.filter fun s : ZMod q => μ_bin i s = s).card =
        2 * k + 2 * (bins i).2 + 1 := by
      have hnon : (Finset.univ.filter fun s : ZMod q => μ_bin i s ≠ s).card = 2 * (Vs i).length := by
        have h1 := congrArg Multiset.card (hbin_dbl i)
        simp only [doubleLengths, Multiset.card_map, Finset.card_val, Multiset.card_add,
          Multiset.coe_card] at h1
        omega
      have htot : (Finset.univ.filter fun s : ZMod q => μ_bin i s = s).card +
          (Finset.univ.filter fun s : ZMod q => μ_bin i s ≠ s).card = q := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : (Finset.univ.filter fun s : ZMod q => μ_bin i s = s) ∪
            (Finset.univ.filter fun s : ZMod q => μ_bin i s ≠ s) = Finset.univ := by
          ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hun, Finset.card_univ, ZMod.card]
      have hbp := hbins_props i
      have hvl := hVs_len i
      omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hholes, hinit_card]; omega
  -- 6. Assemble the 4 disjoint edge lists in `ZMod p × ZMod q`!
  let E_col0 : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    (matchingEdges q μ_col0).map fun e => ((0, e.1), (0, e.2))
  let E_row0 : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    (matchingEdges p π_row0).map fun e => ((e.1, 0), (e.2, 0))
  let E_peel_one (j : Fin k) : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((matchingEdges p (π_peel j)).map fun e => ((e.1, ((2 * j.1 + 1 : ℕ) : ZMod q)), (e.2, ((2 * j.1 + 1 : ℕ) : ZMod q)))) ++
    ((matchingEdges p (π_peel j)).map fun e => ((e.1, ((2 * j.1 + 2 : ℕ) : ZMod q)), (e.2, ((2 * j.1 + 2 : ℕ) : ZMod q))))
  let E_peel : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((Finset.univ : Finset (Fin k)).toList.map E_peel_one).flatten
  let E_bin_one (i : Fin hp) : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((matchingEdges q (μ_bin i)).map fun e => ((r₁ i, e.1), (r₁ i, e.2))) ++
    ((matchingEdges q (μ_bin i)).map fun e => ((r₂ i, e.1), (r₂ i, e.2))) ++
    ((H_bin i).toList.map fun s => ((r₁ i, s), (r₂ i, s)))
  let E_bins : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((Finset.univ : Finset (Fin hp)).toList.map E_bin_one).flatten
  let E_all : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    E_col0 ++ E_row0 ++ E_peel ++ E_bins
  -- Helper to verify `Nodup` of `E_all` endpoints via clean block memberships!
  have hcol0_nodup : (edgeEndpoints E_col0).Nodup := by
    dsimp only [E_col0]; rw [edgeEndpoints_map (fun s => ((0 : ZMod p), s))]
    exact (matchingEdges_props μ_col0 hcol0_inv).1.map fun a b h => (Prod.mk.inj h).2
  have hcol0_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_col0 → z.1 = 0 ∧ z.2 ≠ 0 := by
    intro z hz; dsimp only [E_col0] at hz; rw [edgeEndpoints_map (fun s => ((0 : ZMod p), s)), List.mem_map] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨rfl, fun h0 => ((matchingEdges_props μ_col0 hcol0_inv).2.1 s).mp hs ((hcol0_holes s).mpr h0)⟩
  have hrow0_nodup : (edgeEndpoints E_row0).Nodup := by
    dsimp only [E_row0]; rw [edgeEndpoints_map (fun r => (r, (0 : ZMod q)))]
    exact (matchingEdges_props π_row0 hrow0_inv).1.map fun a b h => (Prod.mk.inj h).1
  have hrow0_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_row0 → z.1 ≠ 0 ∧ z.2 = 0 := by
    intro z hz; dsimp only [E_row0] at hz; rw [edgeEndpoints_map (fun r => (r, (0 : ZMod q))), List.mem_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact ⟨fun h0 => ((matchingEdges_props π_row0 hrow0_inv).2.1 r).mp hr ((hrow0_holes r).mpr h0), rfl⟩
  have hpeel_one_mem : ∀ (j : Fin k) (z : ZMod p × ZMod q), z ∈ edgeEndpoints (E_peel_one j) →
      z.1 ≠ 0 ∧ (z.2 = ((2 * j.1 + 1 : ℕ) : ZMod q) ∨ z.2 = ((2 * j.1 + 2 : ℕ) : ZMod q)) := by
    intro j z hz
    dsimp only [E_peel_one] at hz
    rw [edgeEndpoints_append, List.mem_append,
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 1 : ℕ) : ZMod q))),
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 2 : ℕ) : ZMod q)))] at hz
    rcases hz with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact ⟨fun h0 => ((matchingEdges_props (π_peel j) (hpeel_inv j)).2.1 r).mp hr ((hpeel_holes j r).mpr h0), Or.inl rfl⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
      exact ⟨fun h0 => ((matchingEdges_props (π_peel j) (hpeel_inv j)).2.1 r).mp hr ((hpeel_holes j r).mpr h0), Or.inr rfl⟩
  have hpeel_one_nodup : ∀ j : Fin k, (edgeEndpoints (E_peel_one j)).Nodup := fun j => by
    dsimp only [E_peel_one]
    rw [edgeEndpoints_append, List.nodup_append,
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 1 : ℕ) : ZMod q))),
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 2 : ℕ) : ZMod q)))]
    refine ⟨(matchingEdges_props (π_peel j) (hpeel_inv j)).1.map fun a b h => (Prod.mk.inj h).1,
      (matchingEdges_props (π_peel j) (hpeel_inv j)).1.map fun a b h => (Prod.mk.inj h).1, ?_⟩
    rintro z hz1 _ hz2 rfl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hz2
    have h2 := congrArg ZMod.val (Prod.mk.inj heq).2
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega
  have hpeel_nodup : (edgeEndpoints E_peel).Nodup := by
    have haux : ∀ (l : List (Fin k)), l.Nodup → (edgeEndpoints (l.map E_peel_one).flatten).Nodup := by
      intro l hl
      induction l with
      | nil => simp [edgeEndpoints]
      | cons j l ih =>
        obtain ⟨hj_not, hl'⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.flatten_cons, edgeEndpoints_append, List.nodup_append]
        refine ⟨hpeel_one_nodup j, ih hl', ?_⟩
        rintro z hz1 _ hz2 rfl
        rw [mem_edgeEndpoints] at hz2
        obtain ⟨e, he, hze⟩ := hz2
        rw [List.mem_flatten] at he
        obtain ⟨blk, hblk, heblk⟩ := he
        obtain ⟨j', hj'l, rfl⟩ := List.mem_map.mp hblk
        have hz2' : z ∈ edgeEndpoints (E_peel_one j') := mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩
        have h1 := (hpeel_one_mem j z hz1).2
        have h2 := (hpeel_one_mem j' z hz2').2
        have hjne : j.1 ≠ j'.1 := fun h => hj_not (Fin.ext h ▸ hj'l)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (
          have := congrArg ZMod.val (h1.symm.trans h2)
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          omega)
    exact haux _ (Finset.nodup_toList _)
  have hpeel_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_peel → z.1 ≠ 0 ∧ z.2 ∈ initRows ∧ z.2 ≠ 0 := by
    intro z hz
    rw [mem_edgeEndpoints] at hz
    obtain ⟨e, he, hze⟩ := hz
    rw [List.mem_flatten] at he
    obtain ⟨blk, hblk, heblk⟩ := he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hblk
    have h1 := hpeel_one_mem j z (mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩)
    refine ⟨h1.1, ?_, ?_⟩
    · rcases h1.2 with h | h <;> rw [h]
      · exact Finset.mem_image.mpr ⟨2 * j.1 + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨2 * j.1 + 2, Finset.mem_range.mpr (by omega), rfl⟩
    · rcases h1.2 with h | h
      · rw [h]; intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
      · rw [h]; intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
  have hbin_one_mem : ∀ (i : Fin hp) (z : ZMod p × ZMod q), z ∈ edgeEndpoints (E_bin_one i) →
      (z.1 = r₁ i ∨ z.1 = r₂ i) ∧ z.2 ∉ initRows := by
    intro i z hz
    dsimp only [E_bin_one] at hz
    rw [edgeEndpoints_append, edgeEndpoints_append, List.mem_append, List.mem_append,
      edgeEndpoints_map (fun s => (r₁ i, s)), edgeEndpoints_map (fun s => (r₂ i, s))] at hz
    rcases hz with (h1 | h2) | h3
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h1
      have hne : μ_bin i s ≠ s := ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s).mp hs
      exact ⟨Or.inl rfl, fun hinit => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hinit
        exact hne (hbin_init i t (Finset.mem_range.mp ht))⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
      have hne : μ_bin i s ≠ s := ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s).mp hs
      exact ⟨Or.inr rfl, fun hinit => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hinit
        exact hne (hbin_init i t (Finset.mem_range.mp ht))⟩
    · rw [mem_edgeEndpoints] at h3
      obtain ⟨e, he, hze⟩ := h3
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hsH : s ∈ H_bin i := Finset.mem_toList.mp hs
      rcases hze with rfl | rfl
      · exact ⟨Or.inl rfl, (Finset.mem_sdiff.mp hsH).2⟩
      · exact ⟨Or.inr rfl, (Finset.mem_sdiff.mp hsH).2⟩
  have hbin_one_nodup : ∀ i : Fin hp, (edgeEndpoints (E_bin_one i)).Nodup := fun i => by
    dsimp only [E_bin_one]
    have hr12 : r₁ i ≠ r₂ i := fun h => by
      have := hr_inj (a₁ := Sum.inl i) (a₂ := Sum.inr i) (by simpa using h); cases this
    have hH_nodup : (edgeEndpoints ((H_bin i).toList.map fun s => ((r₁ i, s), (r₂ i, s)))).Nodup := by
      have haux : ∀ (l : List (ZMod q)), l.Nodup →
          (edgeEndpoints (l.map fun s => ((r₁ i, s), (r₂ i, s)))).Nodup := by
        intro l hl
        induction l with
        | nil => simp [edgeEndpoints]
        | cons s l ih =>
          obtain ⟨hs_not, hl'⟩ := List.nodup_cons.mp hl
          simp only [List.map_cons, edgeEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨fun h => hr12 (Prod.mk.inj h).1, ?_⟩, ?_, ih hl'⟩
          · intro hm; rw [List.mem_flatMap] at hm; obtain ⟨e, he, hze⟩ := hm
            obtain ⟨s', hs', rfl⟩ := List.mem_map.mp he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hze
            rcases hze with h | h
            · exact hs_not ((Prod.mk.inj h).2 ▸ hs')
            · exact hr12 (Prod.mk.inj h).1
          · intro hm; rw [List.mem_flatMap] at hm; obtain ⟨e, he, hze⟩ := hm
            obtain ⟨s', hs', rfl⟩ := List.mem_map.mp he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hze
            rcases hze with h | h
            · exact hr12 (Prod.mk.inj h).1.symm
            · exact hs_not ((Prod.mk.inj h).2 ▸ hs')
      exact haux _ (Finset.nodup_toList _)
    rw [edgeEndpoints_append, edgeEndpoints_append, List.nodup_append, List.nodup_append,
      edgeEndpoints_map (fun s => (r₁ i, s)), edgeEndpoints_map (fun s => (r₂ i, s))]
    refine ⟨⟨(matchingEdges_props (μ_bin i) (hbin_inv i)).1.map fun a b h => (Prod.mk.inj h).2,
      (matchingEdges_props (μ_bin i) (hbin_inv i)).1.map fun a b h => (Prod.mk.inj h).2, ?_⟩,
      hH_nodup, ?_⟩
    · rintro z hz1 _ hz2 rfl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hz2
      exact hr12 (Prod.mk.inj heq).1.symm
    · rintro z hz12 _ hz3 rfl
      rw [mem_edgeEndpoints] at hz3
      obtain ⟨e, he, hze⟩ := hz3
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hs_fix : μ_bin i s = s := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hs)).1).2
      have hzs : z.2 = s := by rcases hze with rfl | rfl <;> rfl
      rcases List.mem_append.mp hz12 with h1 | h2
      · obtain ⟨s', hs', hpeq⟩ := List.mem_map.mp h1
        have hs's : s' = s := by rw [← hzs, ← hpeq]
        exact ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s').mp hs' (hs's ▸ hs_fix)
      · obtain ⟨s', hs', hpeq⟩ := List.mem_map.mp h2
        have hs's : s' = s := by rw [← hzs, ← hpeq]
        exact ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s').mp hs' (hs's ▸ hs_fix)
  have hbins_nodup : (edgeEndpoints E_bins).Nodup := by
    have haux : ∀ (l : List (Fin hp)), l.Nodup → (edgeEndpoints (l.map E_bin_one).flatten).Nodup := by
      intro l hl
      induction l with
      | nil => simp [edgeEndpoints]
      | cons i l ih =>
        obtain ⟨hi_not, hl'⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.flatten_cons, edgeEndpoints_append, List.nodup_append]
        refine ⟨hbin_one_nodup i, ih hl', ?_⟩
        rintro z hz1 _ hz2 rfl
        rw [mem_edgeEndpoints] at hz2
        obtain ⟨e, he, hze⟩ := hz2
        rw [List.mem_flatten] at he
        obtain ⟨blk, hblk, heblk⟩ := he
        obtain ⟨i', hi'l, rfl⟩ := List.mem_map.mp hblk
        have h1 := (hbin_one_mem i z hz1).1
        have h2 := (hbin_one_mem i' z (mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩)).1
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · have := hr_inj (a₁ := Sum.inl i) (a₂ := Sum.inl i') (by simpa using h1.symm.trans h2)
          exact hi_not (Sum.inl.inj this ▸ hi'l)
        · have := hr_inj (a₁ := Sum.inl i) (a₂ := Sum.inr i') (by simpa using h1.symm.trans h2)
          cases this
        · have := hr_inj (a₁ := Sum.inr i) (a₂ := Sum.inl i') (by simpa using h1.symm.trans h2)
          cases this
        · have := hr_inj (a₁ := Sum.inr i) (a₂ := Sum.inr i') (by simpa using h1.symm.trans h2)
          exact hi_not (Sum.inr.inj this ▸ hi'l)
    exact haux _ (Finset.nodup_toList _)
  have hbins_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_bins → z.1 ≠ 0 ∧ z.2 ∉ initRows := by
    intro z hz
    rw [mem_edgeEndpoints] at hz
    obtain ⟨e, he, hze⟩ := hz
    rw [List.mem_flatten] at he
    obtain ⟨blk, hblk, heblk⟩ := he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hblk
    have h1 := hbin_one_mem i z (mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩)
    refine ⟨?_, h1.2⟩
    rcases h1.1 with h | h <;> rw [h]
    · exact (hr_ne0 i).1
    · exact (hr_ne0 i).2
  have h0_in_init : (0 : ZMod q) ∈ initRows :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hall_nodup : (edgeEndpoints E_all).Nodup := by
    dsimp only [E_all]
    rw [edgeEndpoints_append, edgeEndpoints_append, edgeEndpoints_append,
      List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hcol0_nodup, hrow0_nodup, fun z h1 _ h2 heq => (hrow0_mem z (heq ▸ h2)).1 (hcol0_mem z h1).1⟩,
      hpeel_nodup, ?_⟩, hbins_nodup, ?_⟩
    · rintro z h12 _ h3 rfl
      rcases List.mem_append.mp h12 with h1 | h2
      · exact (hpeel_mem z h3).1 (hcol0_mem z h1).1
      · exact (hpeel_mem z h3).2.2 (hrow0_mem z h2).2
    · rintro z h123 _ h4 rfl
      rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact (hbins_mem z h4).1 (hcol0_mem z h1).1
        · exact (hbins_mem z h4).2 ((hrow0_mem z h2).2.symm ▸ h0_in_init)
      · exact (hbins_mem z h4).2 (hpeel_mem z h3).2.1
  -- 7. Map `E_all` through `crtGridEquiv hcop` and build `μ : Equiv.Perm (ZMod (p * q))`!
  let e := crtGridEquiv hcop
  let E_zmod : List (ZMod (p * q) × ZMod (p * q)) := E_all.map fun p' => (e p'.1, e p'.2)
  have hEz_nodup : (edgeEndpoints E_zmod).Nodup := by
    dsimp only [E_zmod]; rw [edgeEndpoints_map]
    exact hall_nodup.map e.injective
  have hv_odd : p * q = 2 * (hp + hq + 2 * hp * hq) + 1 := by dsimp only [p, q]; ring
  have hdist_ms : ((E_zmod.map fun x => zmodDist (p * q) x.1 x.2 : List ℕ) : Multiset ℕ) =
      (((PA : Multiset ℕ) + (PA : Multiset ℕ) + (remA : Multiset ℕ)).map (p * ·)) +
      ((((removed : Multiset ℕ) + (removed : Multiset ℕ) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        (remB : Multiset ℕ)).map (q * ·))) := by
    have hme_len : ∀ {m : ℕ} [NeZero m] (π : Equiv.Perm (ZMod m)) (hπ : π * π = 1) (L : List ℕ),
        doubleLengths m π = (L : Multiset ℕ) + (L : Multiset ℕ) →
        (((matchingEdges m π).map fun x => zmodDist m x.1 x.2 : List ℕ) : Multiset ℕ) = (L : Multiset ℕ) :=
      fun π hπ L hd => multiset_eq_of_double_eq ((matchingEdges_props π hπ).2.2.2.trans hd)
    have hcol0_d : (((E_col0.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) =
        (remA : Multiset ℕ).map (p * ·) := by
      have hlist : (E_col0.map fun x => zmodDist (p * q) (e x.1) (e x.2)) =
          ((matchingEdges q μ_col0).map fun x => zmodDist q x.1 x.2).map (p * ·) := by
        simp only [E_col0, List.map_map, Function.comp_def, e, crtGridEquiv_vertical_dist]
      rw [hlist, ← Multiset.map_coe, hme_len μ_col0 hcol0_inv remA hcol0_dbl]
    have hrow0_d : (((E_row0.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) =
        (remB : Multiset ℕ).map (q * ·) := by
      have hlist : (E_row0.map fun x => zmodDist (p * q) (e x.1) (e x.2)) =
          ((matchingEdges p π_row0).map fun x => zmodDist p x.1 x.2).map (q * ·) := by
        simp only [E_row0, List.map_map, Function.comp_def, e, crtGridEquiv_horizontal_dist]
      rw [hlist, ← Multiset.map_coe, hme_len π_row0 hrow0_inv remB hrow0_dbl]
    have hpeel_d : (((E_peel.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) =
        ((removed : Multiset ℕ) + (removed : Multiset ℕ)).map (q * ·) := by
      dsimp only [E_peel]
      rw [List.map_flatten, List.map_map, list_flatten_map_coe, Finset.coe_toList]
      have h1 : ∀ j : Fin k, (((List.map (fun x => zmodDist (p * q) (e x.1) (e x.2)) ∘ E_peel_one) j : List ℕ) : Multiset ℕ) =
          ((chunks j : Multiset ℕ).map (q * ·)) + ((chunks j : Multiset ℕ).map (q * ·)) := fun j => by
        simp only [Function.comp_def, E_peel_one, List.map_append]
        have hlist1 : (((matchingEdges p (π_peel j)).map fun x =>
              ((x.1, ((2 * j.1 + 1 : ℕ) : ZMod q)), (x.2, ((2 * j.1 + 1 : ℕ) : ZMod q)))).map
            fun x => zmodDist (p * q) (e x.1) (e x.2)) =
            ((matchingEdges p (π_peel j)).map fun x => zmodDist p x.1 x.2).map (q * ·) := by
          simp only [List.map_map, Function.comp_def, e, crtGridEquiv_horizontal_dist]
        have hlist2 : (((matchingEdges p (π_peel j)).map fun x =>
              ((x.1, ((2 * j.1 + 2 : ℕ) : ZMod q)), (x.2, ((2 * j.1 + 2 : ℕ) : ZMod q)))).map
            fun x => zmodDist (p * q) (e x.1) (e x.2)) =
            ((matchingEdges p (π_peel j)).map fun x => zmodDist p x.1 x.2).map (q * ·) := by
          simp only [List.map_map, Function.comp_def, e, crtGridEquiv_horizontal_dist]
        rw [hlist1, hlist2, ← Multiset.coe_add, ← Multiset.map_coe,
          hme_len (π_peel j) (hpeel_inv j) (chunks j) (hpeel_dbl j)]
      simp_rw [h1, Multiset.bind_add]
      rw [Multiset.map_add, ← Multiset.map_bind, hchunks_ms]
    have hbins_d : (((E_bins.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) =
        (((PA : Multiset ℕ) + (PA : Multiset ℕ)).map (p * ·)) +
        ((Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
          Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ))).map (q * ·)) := by
      dsimp only [E_bins]
      rw [List.map_flatten, List.map_map, list_flatten_map_coe, Finset.coe_toList]
      have h1 : ∀ i : Fin hp, (((List.map (fun x => zmodDist (p * q) (e x.1) (e x.2)) ∘ E_bin_one) i : List ℕ) : Multiset ℕ) =
          (((Vs i : Multiset ℕ).map (p * ·)) + ((Vs i : Multiset ℕ).map (p * ·))) +
          (((List.replicate (bins i).2 (bins i).1 : Multiset ℕ).map (q * ·)) +
            ((List.replicate (bins i).2 (bins i).1 : Multiset ℕ).map (q * ·))) := fun i => by
        simp only [Function.comp_def, E_bin_one, List.map_append]
        have hl1 : (((matchingEdges q (μ_bin i)).map fun x => ((r₁ i, x.1), (r₁ i, x.2))).map
            fun x => zmodDist (p * q) (e x.1) (e x.2)) =
            ((matchingEdges q (μ_bin i)).map fun x => zmodDist q x.1 x.2).map (p * ·) := by
          simp only [List.map_map, Function.comp_def, e, crtGridEquiv_vertical_dist]
        have hl2 : (((matchingEdges q (μ_bin i)).map fun x => ((r₂ i, x.1), (r₂ i, x.2))).map
            fun x => zmodDist (p * q) (e x.1) (e x.2)) =
            ((matchingEdges q (μ_bin i)).map fun x => zmodDist q x.1 x.2).map (p * ·) := by
          simp only [List.map_map, Function.comp_def, e, crtGridEquiv_vertical_dist]
        have hl3 : (((H_bin i).toList.map fun s => ((r₁ i, s), (r₂ i, s))).map
            fun x => zmodDist (p * q) (e x.1) (e x.2)) =
            List.replicate (2 * (bins i).2) (q * (bins i).1) := by
          rw [List.map_map]
          have hcon : (fun s : ZMod q => zmodDist (p * q) (e (r₁ i, s)) (e (r₂ i, s))) =
              fun _ => q * (bins i).1 := funext fun s => by
                rw [crtGridEquiv_horizontal_dist hcop (r₁ i) (r₂ i) s, hr_dist i]
          simp only [Function.comp_def, hcon, List.map_const', Finset.length_toList, hH_card i]
        rw [hl1, hl2, hl3, ← Multiset.coe_add, ← Multiset.coe_add,
          ← Multiset.map_coe, hme_len (μ_bin i) (hbin_inv i) (Vs i) (hbin_dbl i)]
        congr 1
        have h2u : (bins i).2 + (bins i).2 = 2 * (bins i).2 := by omega
        simp only [Multiset.coe_replicate, Multiset.map_replicate, ← Multiset.replicate_add, h2u]
      simp_rw [h1, Multiset.bind_add]
      rw [Multiset.map_add, Multiset.map_add, ← Multiset.map_bind, ← Multiset.map_bind, hVs_ms]
    have hE_all_map : ((E_zmod.map fun x => zmodDist (p * q) x.1 x.2 : List ℕ) : Multiset ℕ) =
        (((E_col0.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) +
        (((E_row0.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) +
        (((E_peel.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) +
        (((E_bins.map fun x => zmodDist (p * q) (e x.1) (e x.2) : List ℕ) : Multiset ℕ)) := by
      simp only [E_zmod, E_all, List.map_map, Function.comp_def, List.map_append, Multiset.coe_add]
    rw [hE_all_map, hcol0_d, hrow0_d, hpeel_d, hbins_d]
    simp only [Multiset.map_add]
    ac_rfl
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  obtain ⟨μ, hμ_inv, _, hμ_dbl⟩ := exists_matching_of_disjoint_edges_odd hv_odd E_zmod hEz_nodup
  exact ⟨μ, hμ_inv, by rw [hμ_dbl, hdist_ms]⟩

/-- Helper: cyclic distance rescaling by a unit `u : (ZMod (2 * hq + 1))ˣ`:
`scaleDist q u d := zmodDist q 0 ((u⁻¹ : ZMod q) * d)` satisfies `1 ≤ scaleDist d ≤ hq`,
and multiplying any edge of length `scaleDist d` by `u` restores exact cyclic distance `d`. -/
private def scaleDist (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (d : ℕ) : ℕ :=
  zmodDist q 0 (((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (d : ZMod q))

private lemma scaleDist_props {hq : ℕ} (_hq_prime : (2 * hq + 1).Prime)
    (u : (ZMod (2 * hq + 1))ˣ) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ hq) :
    1 ≤ scaleDist (2 * hq + 1) u d ∧ scaleDist (2 * hq + 1) u d ≤ hq ∧
    ∀ s₁ s₂ : ZMod (2 * hq + 1),
      zmodDist (2 * hq + 1) s₁ s₂ = scaleDist (2 * hq + 1) u d →
      zmodDist (2 * hq + 1) ((u : ZMod (2 * hq + 1)) * s₁) ((u : ZMod (2 * hq + 1)) * s₂) = d := by
  let q := 2 * hq + 1
  have : NeZero q := ⟨by omega⟩
  let z : ZMod q := ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (d : ZMod q)
  have hd_ne0 : (d : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show d < q by dsimp only [q]; omega), ZMod.val_zero] at hv
    omega
  have hz_ne0 : z ≠ 0 := by
    intro h
    have hmul := congrArg ((u : ZMod q) * ·) h
    dsimp only [z] at hmul
    rw [mul_zero, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hmul
    exact hd_ne0 hmul
  have hz_val_pos : 0 < z.val := Nat.pos_of_ne_zero fun h =>
    hz_ne0 (by apply ZMod.val_injective q; rw [h, ZMod.val_zero])
  have hz_val_lt : z.val < q := ZMod.val_lt z
  have hneg_val : (-z).val = q - z.val := by
    have h1 : ((-z).val + z.val) % q = 0 := by
      rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
    have hlt : (-z).val < q := ZMod.val_lt (-z)
    have hpos : 0 < (-z).val := Nat.pos_of_ne_zero fun h =>
      hz_ne0 (neg_eq_zero.mp (by apply ZMod.val_injective q; rw [h, ZMod.val_zero]))
    have hsum_lt : (-z).val + z.val < 2 * q := by omega
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h1
    rcases m with _ | m
    · omega
    · rcases m with _ | m
      · omega
      · nlinarith
  have hsd_eq : scaleDist q u d = min z.val (q - z.val) := by
    simp only [scaleDist, zmodDist, zero_sub, sub_zero, z, hneg_val, min_comm]
  have hsd_pos : 1 ≤ scaleDist q u d := by rw [hsd_eq]; omega
  have hsd_le : scaleDist q u d ≤ hq := by rw [hsd_eq]; omega
  have hsd_cast : ((scaleDist q u d : ℕ) : ZMod q) = z ∨ ((scaleDist q u d : ℕ) : ZMod q) = -z := by
    rw [hsd_eq]
    rcases le_total z.val (q - z.val) with h | h
    · rw [min_eq_left h]; exact Or.inl (ZMod.natCast_zmod_val z)
    · rw [min_eq_right h, ← hneg_val]; exact Or.inr (ZMod.natCast_zmod_val (-z))
  refine ⟨hsd_pos, hsd_le, fun s₁ s₂ hdist => ?_⟩
  have hsub := eq_sub_or_sub_of_zmodDist hdist
  have hmul_sub : (u : ZMod q) * s₁ - (u : ZMod q) * s₂ = (d : ZMod q) ∨
      (u : ZMod q) * s₂ - (u : ZMod q) * s₁ = (d : ZMod q) := by
    have huz : (u : ZMod q) * z = (d : ZMod q) := by
      dsimp only [z]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rcases hsub with h | h <;> rcases hsd_cast with hc | hc
    · left; calc (u : ZMod q) * s₁ - (u : ZMod q) * s₂ = (u : ZMod q) * (s₁ - s₂) := by ring
        _ = (u : ZMod q) * z := by rw [h, hc]
        _ = (d : ZMod q) := huz
    · right; calc (u : ZMod q) * s₂ - (u : ZMod q) * s₁ = -((u : ZMod q) * (s₁ - s₂)) := by ring
        _ = -((u : ZMod q) * (-z)) := by rw [h, hc]
        _ = (u : ZMod q) * z := by ring
        _ = (d : ZMod q) := huz
    · right; calc (u : ZMod q) * s₂ - (u : ZMod q) * s₁ = (u : ZMod q) * (s₂ - s₁) := by ring
        _ = (u : ZMod q) * z := by rw [h, hc]
        _ = (d : ZMod q) := huz
    · left; calc (u : ZMod q) * s₁ - (u : ZMod q) * s₂ = -((u : ZMod q) * (s₂ - s₁)) := by ring
        _ = -((u : ZMod q) * (-z)) := by rw [h, hc]
        _ = (u : ZMod q) * z := by ring
        _ = (d : ZMod q) := huz
  exact zmodDist_eq_of_sub hd2 hmul_sub

/-- **Unified Odd-Parity Grid Constructor (`δ = 1`, any `k ≥ 0`):**
Given `remA` (len `hq - 1`), `a_extra ∈ {1..hq}`, `PA'` (len `S - 1`), `remB` (len `hp - 1`),
`removed` (len `k * hp`), `bins : Fin hp → ℕ × ℕ` with `k ≤ (bins i).2 ≤ hq - k`, a special index
`i₀ : Fin hp` with `k + 1 ≤ (bins i₀).2`, and `∑ (hq - k - (bins i).2) = PA'.length`, constructs
a partial matching `μ` on `ZMod (p * q)` with exact doubled lengths `p * (2*(a_extra :: PA') + remA) +
q * (2*(removed + bins) + remB)`. -/
private lemma exists_grid_matching_odd {hp hq k : ℕ} (_hhp : 1 ≤ hp) (_hhq : 1 ≤ hq)
    (hpq_ne : 2 * hp + 1 ≠ 2 * hq + 1)
    (hp_prime : (2 * hp + 1).Prime) (hq_prime : (2 * hq + 1).Prime)
    (h2k : 2 * k + 2 ≤ 2 * hq + 1)
    (a_extra : ℕ) (ha_rng : 1 ≤ a_extra ∧ a_extra ≤ hq)
    (remA PA' remB removed : List ℕ) (bins : Fin hp → ℕ × ℕ) (i₀ : Fin hp)
    (hremA_len : remA.length = hq - 1) (hremA_rng : ∀ a ∈ remA, 1 ≤ a ∧ a ≤ hq)
    (hPA'_rng : ∀ a ∈ PA', 1 ≤ a ∧ a ≤ hq)
    (hremB_len : remB.length = hp - 1) (hremB_rng : ∀ b ∈ remB, 1 ≤ b ∧ b ≤ hp)
    (hrem_len : removed.length = k * hp) (hrem_rng : ∀ b ∈ removed, 1 ≤ b ∧ b ≤ hp)
    (hbins_props : ∀ i : Fin hp, 1 ≤ (bins i).1 ∧ (bins i).1 ≤ hp ∧ k ≤ (bins i).2 ∧ (bins i).2 ≤ hq - k)
    (hi0_ge : k + 1 ≤ (bins i₀).2)
    (hS_sum : Finset.univ.sum (fun i : Fin hp => hq - k - (bins i).2) = PA'.length) :
    let p := 2 * hp + 1
    let q := 2 * hq + 1
    let A_ms : Multiset ℕ :=
      ((a_extra :: PA' : List ℕ) : Multiset ℕ) + ((a_extra :: PA' : List ℕ) : Multiset ℕ) + (remA : Multiset ℕ)
    let B_ms : Multiset ℕ := (removed : Multiset ℕ) + (removed : Multiset ℕ) +
      Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
      Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
      (remB : Multiset ℕ)
    let L_ms : Multiset ℕ := A_ms.map (p * ·) + B_ms.map (q * ·)
    ∃ μ : Equiv.Perm (ZMod (p * q)),
      μ * μ = 1 ∧ doubleLengths (p * q) μ = L_ms + L_ms := by
  let p := 2 * hp + 1
  let q := 2 * hq + 1
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne
  have hcop_p : ∀ b : ℕ, 1 ≤ b → b ≤ hp → Nat.Coprime b p := fun b h1 h2 =>
    (hp_prime.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega).symm
  have hcop_q : ∀ a : ℕ, 1 ≤ a → a ≤ hq → Nat.Coprime a q := fun a h1 h2 =>
    (hq_prime.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega).symm
  -- Unit `u = a_extra` in `ZMod q` and scaled map `e' (r, s) = crtGridEquiv hcop (r, u * s)`!
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a_extra (hcop_q a_extra ha_rng.1 ha_rng.2)
  let sd : ℕ → ℕ := scaleDist q u
  let unscale : ℕ → ℕ := fun d => zmodDist q 0 ((u : ZMod q) * (d : ZMod q))
  have hunscale_sd : ∀ a : ℕ, 1 ≤ a → a ≤ hq → unscale (sd a) = a := fun a h1 h2 => by
    have hsp := (scaleDist_props hq_prime u h1 h2).2.2 0 ((sd a : ℕ) : ZMod q)
    have hsd_le := (scaleDist_props hq_prime u h1 h2).2.1
    have h0 : zmodDist q 0 ((sd a : ℕ) : ZMod q) = sd a :=
      zmodDist_eq_of_sub hsd_le (Or.inr (by ring))
    simpa [unscale, mul_zero] using hsp h0
  have hunscale_1 : unscale 1 = a_extra := by
    dsimp only [unscale]
    rw [Nat.cast_one, mul_one, ZMod.coe_unitOfCoprime]
    exact zmodDist_eq_of_sub ha_rng.2 (Or.inr (by ring))
  -- Scaled CRT embedding `e'`:
  let e' : ZMod p × ZMod q ≃ ZMod (p * q) :=
    (Equiv.prodCongr (Equiv.refl (ZMod p))
      { toFun := fun s => (u : ZMod q) * s
        invFun := fun s => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * s
        left_inv := fun s => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        right_inv := fun s => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }).trans
      (crtGridEquiv hcop)
  have he'_horiz : ∀ r₁ r₂ s, zmodDist (p * q) (e' (r₁, s)) (e' (r₂, s)) = q * zmodDist p r₁ r₂ :=
    fun r₁ r₂ s => crtGridEquiv_horizontal_dist hcop r₁ r₂ ((u : ZMod q) * s)
  have he'_vert : ∀ r s₁ s₂, zmodDist (p * q) (e' (r, s₁)) (e' (r, s₂)) =
      p * unscale (zmodDist q s₁ s₂) := fun r s₁ s₂ => by
    change zmodDist (p * q) (crtGridEquiv hcop (r, (u : ZMod q) * s₁))
      (crtGridEquiv hcop (r, (u : ZMod q) * s₂)) = p * unscale (zmodDist q s₁ s₂)
    rw [crtGridEquiv_vertical_dist hcop]
    congr 1
    have hsub := eq_sub_or_sub_of_zmodDist (d := zmodDist q s₁ s₂) rfl
    have hmul : (u : ZMod q) * s₁ - (u : ZMod q) * s₂ = (u : ZMod q) * ((zmodDist q s₁ s₂ : ℕ) : ZMod q) ∨
        (u : ZMod q) * s₂ - (u : ZMod q) * s₁ = (u : ZMod q) * ((zmodDist q s₁ s₂ : ℕ) : ZMod q) := by
      rcases hsub with h | h
      · left; linear_combination (u : ZMod q) * h
      · right; linear_combination (u : ZMod q) * h
    dsimp only [unscale]
    rcases hmul with h | h
    · have hneg : (u : ZMod q) * s₂ - (u : ZMod q) * s₁ = -((u : ZMod q) * ((zmodDist q s₁ s₂ : ℕ) : ZMod q)) := by
        linear_combination -h
      simp only [zmodDist, zero_sub, sub_zero, h, hneg, min_comm]
    · have hneg : (u : ZMod q) * s₁ - (u : ZMod q) * s₂ = -((u : ZMod q) * ((zmodDist q s₁ s₂ : ℕ) : ZMod q)) := by
        linear_combination -h
      simp only [zmodDist, zero_sub, sub_zero, h, hneg]
  -- 1. Column `0`: near `1`-factor `μ_col0` for `1 :: remA.map sd` with unique hole `0`:
  let remA_s : List ℕ := remA.map sd
  obtain ⟨μ_col0, hcol0_inv, hcol0_holes, hcol0_dbl⟩ :=
    exists_near1Factor_units (n := hq) (1 :: remA_s) (by rw [List.length_cons, List.length_map, hremA_len]; omega) (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨le_rfl, _hhq, Nat.coprime_one_left _⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha'
        have hp' := scaleDist_props hq_prime u (hremA_rng x hx).1 (hremA_rng x hx).2
        exact ⟨hp'.1, hp'.2.1, hcop_q _ hp'.1 hp'.2.1⟩)
  -- 2. Column-pairs `(r₁ i, r₂ i)` for `β_i = (bins i).1`:
  obtain ⟨r₁, r₂, hr_ne0, hr_inj, hr_dist, _⟩ :=
    exists_col_pairs (fun i => (bins i).1) (fun i =>
      ⟨(hbins_props i).1, (hbins_props i).2.1, hcop_p _ (hbins_props i).1 (hbins_props i).2.1⟩)
  -- 3. Row `0`: near `1`-factor for `(bins i₀).1 :: remB`, translated to have unique hole `r₁ i₀`!
  obtain ⟨π_row0_0, hrow0_0_inv, hrow0_0_holes, hrow0_0_dbl⟩ :=
    exists_near1Factor_units (n := hp) ((bins i₀).1 :: remB) (by rw [List.length_cons, hremB_len]; omega) (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨(hbins_props i₀).1, (hbins_props i₀).2.1, hcop_p _ (hbins_props i₀).1 (hbins_props i₀).2.1⟩
      · exact ⟨(hremB_rng b hb').1, (hremB_rng b hb').2, hcop_p b (hremB_rng b hb').1 (hremB_rng b hb').2⟩)
  let π_row0 : Equiv.Perm (ZMod p) := translatePerm p (r₁ i₀) * π_row0_0 * translatePerm p (-(r₁ i₀))
  have hrow0_inv : π_row0 * π_row0 = 1 := by
    have htr1 : translatePerm p (-(r₁ i₀)) * translatePerm p (r₁ i₀) = 1 := by ext x; simp [translatePerm]
    have htr2 : translatePerm p (r₁ i₀) * translatePerm p (-(r₁ i₀)) = 1 := by ext x; simp [translatePerm]
    calc π_row0 * π_row0 = translatePerm p (r₁ i₀) * π_row0_0 *
          (translatePerm p (-(r₁ i₀)) * translatePerm p (r₁ i₀)) * π_row0_0 * translatePerm p (-(r₁ i₀)) := by
            simp only [π_row0]; group
      _ = translatePerm p (r₁ i₀) * (π_row0_0 * π_row0_0) * translatePerm p (-(r₁ i₀)) := by rw [htr1, mul_one]; group
      _ = 1 := by rw [hrow0_0_inv, mul_one, htr2]
  have hrow0_holes : ∀ r : ZMod p, π_row0 r = r ↔ r = r₁ i₀ := fun r => by
    simp only [π_row0, Equiv.Perm.mul_apply, translatePerm, Equiv.coe_fn_mk]
    constructor
    · intro h
      have h1 : π_row0_0 (r + -(r₁ i₀)) = r + -(r₁ i₀) := by linear_combination h
      have h2 := (hrow0_0_holes _).mp h1
      linear_combination h2
    · rintro rfl; rw [add_neg_cancel, (hrow0_0_holes 0).mpr rfl, zero_add]
  have hrow0_dbl : doubleLengths p π_row0 =
      (((bins i₀).1 :: remB : List ℕ) : Multiset ℕ) + (((bins i₀).1 :: remB : List ℕ) : Multiset ℕ) := by
    dsimp only [π_row0]
    rw [doubleLengths_translate, hrow0_0_dbl]
  -- 4. Peeled rows `1..2k`:
  obtain ⟨chunks, hchunks_len, hchunks_ms⟩ :=
    split_list_by_lens (fun _ : Fin k => hp) removed (by simp [hrem_len])
  have hchunks_rng : ∀ (j : Fin k) (b : ℕ), b ∈ chunks j → 1 ≤ b ∧ b ≤ hp := by
    intro j b hb
    have hmem : b ∈ (removed : Multiset ℕ) := by
      rw [← hchunks_ms, Multiset.mem_bind]; exact ⟨j, Finset.mem_univ j, hb⟩
    exact hrem_rng b hmem
  have hex_peel : ∀ j : Fin k, ∃ π : Equiv.Perm (ZMod p),
      π * π = 1 ∧ (∀ r, π r = r ↔ r = 0) ∧
      doubleLengths p π = (chunks j : Multiset ℕ) + (chunks j : Multiset ℕ) := fun j =>
    exists_near1Factor_units (chunks j) (hchunks_len j) (fun b hb =>
      ⟨(hchunks_rng j b hb).1, (hchunks_rng j b hb).2, hcop_p b (hchunks_rng j b hb).1 (hchunks_rng j b hb).2⟩)
  choose π_peel hpeel_inv hpeel_holes hpeel_dbl using hex_peel
  -- 5. Bins: split `PA'` into `Vs i`, scale each `Vs i` by `sd`, apply FSML!
  obtain ⟨Vs, hVs_len, hVs_ms⟩ :=
    split_list_by_lens (fun i : Fin hp => hq - k - (bins i).2) PA' hS_sum
  have hVs_rng : ∀ (i : Fin hp) (a : ℕ), a ∈ Vs i → 1 ≤ a ∧ a ≤ hq := by
    intro i a ha
    have hmem : a ∈ (PA' : Multiset ℕ) := by
      rw [← hVs_ms, Multiset.mem_bind]; exact ⟨i, Finset.mem_univ i, ha⟩
    exact hPA'_rng a hmem
  let initRows : Finset (ZMod q) := (Finset.range (2 * k + 1)).image (Nat.cast : ℕ → ZMod q)
  have hinit_card : initRows.card = 2 * k + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb heq
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have h1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
  have hm1_not_init : (-1 : ZMod q) ∉ initRows := by
    intro hm
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hm
    have ht' := Finset.mem_range.mp ht
    have h1 : ((t + 1 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hteq
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show t + 1 < q by dsimp only [q]; omega), ZMod.val_zero] at h2
    omega
  let initRowsPlus : Finset (ZMod q) := insert (-1 : ZMod q) initRows
  have hinitPlus_card : initRowsPlus.card = 2 * k + 2 := by
    rw [Finset.card_insert_of_notMem hm1_not_init, hinit_card]
  have hex_bin : ∀ i : Fin hp, ∃ μi : Equiv.Perm (ZMod q),
      μi * μi = 1 ∧
      doubleLengths q μi = ((Vs i).map sd : Multiset ℕ) + ((Vs i).map sd : Multiset ℕ) ∧
      (∀ s ∈ initRows, μi s = s) ∧
      (i = i₀ → μi (-1 : ZMod q) = (-1 : ZMod q)) := by
    intro i
    have hlen_le : ((Vs i).map sd).length ≤ hq := by rw [List.length_map, hVs_len i]; omega
    obtain ⟨μ0, hμ0_inv, hμ0_dbl⟩ :=
      exists_partial_matching_units ((Vs i).map sd) hlen_le (fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hp' := scaleDist_props hq_prime u (hVs_rng i x hx).1 (hVs_rng i x hx).2
        exact ⟨hp'.1, hp'.2.1, hcop_q _ hp'.1 hp'.2.1⟩)
    have hholes_card : (Finset.univ.filter fun z : ZMod q => μ0 z = z).card =
        2 * k + 2 * (bins i).2 + 1 := by
      have hnon : (Finset.univ.filter fun z : ZMod q => μ0 z ≠ z).card = 2 * (Vs i).length := by
        have h1 := congrArg Multiset.card hμ0_dbl
        simp only [doubleLengths, Multiset.card_map, Finset.card_val, Multiset.card_add,
          Multiset.coe_card, List.length_map] at h1
        dsimp only [q] at h1 ⊢; omega
      have htot : (Finset.univ.filter fun z : ZMod q => μ0 z = z).card +
          (Finset.univ.filter fun z : ZMod q => μ0 z ≠ z).card = q := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : (Finset.univ.filter fun z : ZMod q => μ0 z = z) ∪
            (Finset.univ.filter fun z : ZMod q => μ0 z ≠ z) = Finset.univ := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hun, Finset.card_univ, ZMod.card]
      have hbp := hbins_props i; have hvl := hVs_len i; omega
    by_cases hi0 : i = i₀
    · -- Bin `i₀`: FSML with `L = 2 * k + 2`, then translate by `-1`!
      have hL_bound : 2 * (2 * k + 2) ≤ (Finset.univ.filter fun z : ZMod q => μ0 z = z).card + 1 := by
        rw [hholes_card, hi0]; omega
      obtain ⟨μ_raw, hraw_inv, hraw_dbl, hraw_init⟩ := matching_interval_holes μ0 hμ0_inv hL_bound
      let μi := translatePerm q (-1) * μ_raw * translatePerm q (-(-1))
      have hμi_inv : μi * μi = 1 := by
        have h1 : translatePerm q (-(-1)) * translatePerm q (-1) = 1 := by ext x; simp [translatePerm]
        have h2 : translatePerm q (-1) * translatePerm q (-(-1)) = 1 := by ext x; simp [translatePerm]
        calc μi * μi = translatePerm q (-1) * μ_raw * (translatePerm q (-(-1)) * translatePerm q (-1)) *
              μ_raw * translatePerm q (-(-1)) := by simp only [μi]; group
          _ = translatePerm q (-1) * (μ_raw * μ_raw) * translatePerm q (-(-1)) := by rw [h1]; group
          _ = 1 := by rw [hraw_inv, mul_one, h2]
      have hμi_fix : ∀ s : ZMod q, μi s = s ↔ μ_raw (s + 1) = s + 1 := fun s => by
        simp only [μi, Equiv.Perm.mul_apply, translatePerm, Equiv.coe_fn_mk, neg_neg]
        constructor
        · intro h; linear_combination h
        · intro h; rw [h]; ring
      refine ⟨μi, hμi_inv, by rw [doubleLengths_translate, hraw_dbl, hμ0_dbl], ?_, ?_⟩
      · intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        rw [hμi_fix, show (t : ZMod q) + 1 = ((t + 1 : ℕ) : ZMod q) by push_cast; ring]
        exact hraw_init (t + 1) (by have := Finset.mem_range.mp ht; omega)
      · intro _
        rw [hμi_fix, show (-1 : ZMod q) + 1 = ((0 : ℕ) : ZMod q) by simp]
        exact hraw_init 0 (by omega)
    · -- Bin `i ≠ i₀`: FSML with `L = 2 * k + 1`!
      have hL_bound : 2 * (2 * k + 1) ≤ (Finset.univ.filter fun z : ZMod q => μ0 z = z).card + 1 := by
        rw [hholes_card]; have := (hbins_props i).2.2.1; omega
      obtain ⟨μi, hμi_inv, hμi_dbl, hμi_init⟩ := matching_interval_holes μ0 hμ0_inv hL_bound
      refine ⟨μi, hμi_inv, hμi_dbl.trans hμ0_dbl, ?_, fun h => absurd h hi0⟩
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact hμi_init t (Finset.mem_range.mp ht)
  choose μ_bin hbin_inv hbin_dbl hbin_init hbin_m1 using hex_bin
  let H_bin (i : Fin hp) : Finset (ZMod q) :=
    (Finset.univ.filter fun s : ZMod q => μ_bin i s = s) \ (if i = i₀ then initRowsPlus else initRows)
  have hH_card : ∀ i : Fin hp, (H_bin i).card = if i = i₀ then 2 * (bins i).2 - 1 else 2 * (bins i).2 := fun i => by
    have hholes : (Finset.univ.filter fun s : ZMod q => μ_bin i s = s).card =
        2 * k + 2 * (bins i).2 + 1 := by
      have hnon : (Finset.univ.filter fun s : ZMod q => μ_bin i s ≠ s).card = 2 * (Vs i).length := by
        have h1 := congrArg Multiset.card (hbin_dbl i)
        simp only [doubleLengths, Multiset.card_map, Finset.card_val, Multiset.card_add,
          Multiset.coe_card, List.length_map] at h1
        dsimp only [q] at h1 ⊢; omega
      have htot : (Finset.univ.filter fun s : ZMod q => μ_bin i s = s).card +
          (Finset.univ.filter fun s : ZMod q => μ_bin i s ≠ s).card = q := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : (Finset.univ.filter fun s : ZMod q => μ_bin i s = s) ∪
            (Finset.univ.filter fun s : ZMod q => μ_bin i s ≠ s) = Finset.univ := by
          ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hun, Finset.card_univ, ZMod.card]
      have hbp := hbins_props i; have hvl := hVs_len i; omega
    dsimp only [H_bin]
    by_cases hi0 : i = i₀
    · simp only [hi0, ↓reduceIte]
      have hsub : initRowsPlus ⊆ Finset.univ.filter fun s : ZMod q => μ_bin i₀ s = s := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbin_m1 i₀ rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbin_init i₀ s hs'⟩
      have hholes' : (Finset.univ.filter fun s : ZMod q => μ_bin i₀ s = s).card =
          2 * k + 2 * (bins i₀).2 + 1 := hi0 ▸ hholes
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hholes', hinitPlus_card]; omega
    · simp only [hi0, ↓reduceIte]
      have hsub : initRows ⊆ Finset.univ.filter fun s : ZMod q => μ_bin i s = s := by
        intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbin_init i s hs⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hholes, hinit_card]; omega
  -- 6. Assemble the 5 disjoint edge lists in `ZMod p × ZMod q`!
  let E_col0 : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    (matchingEdges q μ_col0).map fun e => ((0, e.1), (0, e.2))
  let E_row0 : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    (matchingEdges p π_row0).map fun e => ((e.1, 0), (e.2, 0))
  let E_peel_one (j : Fin k) : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((matchingEdges p (π_peel j)).map fun e => ((e.1, ((2 * j.1 + 1 : ℕ) : ZMod q)), (e.2, ((2 * j.1 + 1 : ℕ) : ZMod q)))) ++
    ((matchingEdges p (π_peel j)).map fun e => ((e.1, ((2 * j.1 + 2 : ℕ) : ZMod q)), (e.2, ((2 * j.1 + 2 : ℕ) : ZMod q))))
  let E_peel : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((Finset.univ : Finset (Fin k)).toList.map E_peel_one).flatten
  let E_bin_one (i : Fin hp) : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((matchingEdges q (μ_bin i)).map fun e => ((r₁ i, e.1), (r₁ i, e.2))) ++
    ((matchingEdges q (μ_bin i)).map fun e => ((r₂ i, e.1), (r₂ i, e.2))) ++
    ((H_bin i).toList.map fun s => ((r₁ i, s), (r₂ i, s)))
  let E_bins : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    ((Finset.univ : Finset (Fin hp)).toList.map E_bin_one).flatten
  let E_extra : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) := [((r₁ i₀, 0), (r₁ i₀, -1))]
  let E_all : List ((ZMod p × ZMod q) × (ZMod p × ZMod q)) :=
    E_col0 ++ E_row0 ++ E_peel ++ E_bins ++ E_extra
  -- Disjointness & `Nodup` of all 5 blocks:
  have hcol0_nodup : (edgeEndpoints E_col0).Nodup := by
    dsimp only [E_col0]; rw [edgeEndpoints_map (fun s => ((0 : ZMod p), s))]
    exact (matchingEdges_props μ_col0 hcol0_inv).1.map fun a b h => (Prod.mk.inj h).2
  have hcol0_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_col0 → z.1 = 0 ∧ z.2 ≠ 0 := by
    intro z hz; dsimp only [E_col0] at hz; rw [edgeEndpoints_map (fun s => ((0 : ZMod p), s)), List.mem_map] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨rfl, fun h0 => ((matchingEdges_props μ_col0 hcol0_inv).2.1 s).mp hs ((hcol0_holes s).mpr h0)⟩
  have hrow0_nodup : (edgeEndpoints E_row0).Nodup := by
    dsimp only [E_row0]; rw [edgeEndpoints_map (fun r => (r, (0 : ZMod q)))]
    exact (matchingEdges_props π_row0 hrow0_inv).1.map fun a b h => (Prod.mk.inj h).1
  have hrow0_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_row0 → z.1 ≠ r₁ i₀ ∧ z.2 = 0 := by
    intro z hz; dsimp only [E_row0] at hz; rw [edgeEndpoints_map (fun r => (r, (0 : ZMod q))), List.mem_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact ⟨fun h0 => ((matchingEdges_props π_row0 hrow0_inv).2.1 r).mp hr ((hrow0_holes r).mpr h0), rfl⟩
  have hpeel_one_mem : ∀ (j : Fin k) (z : ZMod p × ZMod q), z ∈ edgeEndpoints (E_peel_one j) →
      z.1 ≠ 0 ∧ (z.2 = ((2 * j.1 + 1 : ℕ) : ZMod q) ∨ z.2 = ((2 * j.1 + 2 : ℕ) : ZMod q)) := by
    intro j z hz; dsimp only [E_peel_one] at hz
    rw [edgeEndpoints_append, List.mem_append,
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 1 : ℕ) : ZMod q))),
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 2 : ℕ) : ZMod q)))] at hz
    rcases hz with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact ⟨fun h0 => ((matchingEdges_props (π_peel j) (hpeel_inv j)).2.1 r).mp hr ((hpeel_holes j r).mpr h0), Or.inl rfl⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
      exact ⟨fun h0 => ((matchingEdges_props (π_peel j) (hpeel_inv j)).2.1 r).mp hr ((hpeel_holes j r).mpr h0), Or.inr rfl⟩
  have hpeel_one_nodup : ∀ j : Fin k, (edgeEndpoints (E_peel_one j)).Nodup := fun j => by
    dsimp only [E_peel_one]
    rw [edgeEndpoints_append, List.nodup_append,
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 1 : ℕ) : ZMod q))),
      edgeEndpoints_map (fun r => (r, ((2 * j.1 + 2 : ℕ) : ZMod q)))]
    refine ⟨(matchingEdges_props (π_peel j) (hpeel_inv j)).1.map fun a b h => (Prod.mk.inj h).1,
      (matchingEdges_props (π_peel j) (hpeel_inv j)).1.map fun a b h => (Prod.mk.inj h).1, ?_⟩
    rintro z hz1 _ hz2 rfl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hz2
    have h2 := congrArg ZMod.val (Prod.mk.inj heq).2
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega
  have hpeel_nodup : (edgeEndpoints E_peel).Nodup := by
    have haux : ∀ (l : List (Fin k)), l.Nodup → (edgeEndpoints (l.map E_peel_one).flatten).Nodup := by
      intro l hl; induction l with
      | nil => simp [edgeEndpoints]
      | cons j l ih =>
        obtain ⟨hj_not, hl'⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.flatten_cons, edgeEndpoints_append, List.nodup_append]
        refine ⟨hpeel_one_nodup j, ih hl', ?_⟩
        rintro z hz1 _ hz2 rfl
        rw [mem_edgeEndpoints] at hz2; obtain ⟨e, he, hze⟩ := hz2
        rw [List.mem_flatten] at he; obtain ⟨blk, hblk, heblk⟩ := he
        obtain ⟨j', hj'l, rfl⟩ := List.mem_map.mp hblk
        have h1 := (hpeel_one_mem j z hz1).2
        have h2 := (hpeel_one_mem j' z (mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩)).2
        have hjne : j.1 ≠ j'.1 := fun h => hj_not (Fin.ext h ▸ hj'l)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (
          have := congrArg ZMod.val (h1.symm.trans h2)
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          omega)
    exact haux _ (Finset.nodup_toList _)
  have hpeel_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_peel → z.1 ≠ 0 ∧ z.2 ∈ initRows ∧ z.2 ≠ 0 := by
    intro z hz; rw [mem_edgeEndpoints] at hz; obtain ⟨e, he, hze⟩ := hz
    rw [List.mem_flatten] at he; obtain ⟨blk, hblk, heblk⟩ := he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hblk
    have h1 := hpeel_one_mem j z (mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩)
    refine ⟨h1.1, ?_, ?_⟩
    · rcases h1.2 with h | h <;> rw [h]
      · exact Finset.mem_image.mpr ⟨2 * j.1 + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨2 * j.1 + 2, Finset.mem_range.mpr (by omega), rfl⟩
    · rcases h1.2 with h | h
      · rw [h]; intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
      · rw [h]; intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
  have hbin_one_mem : ∀ (i : Fin hp) (z : ZMod p × ZMod q), z ∈ edgeEndpoints (E_bin_one i) →
      (z.1 = r₁ i ∨ z.1 = r₂ i) ∧ z.2 ∉ initRows ∧ (i = i₀ → z.2 ≠ -1) := by
    intro i z hz; dsimp only [E_bin_one] at hz
    rw [edgeEndpoints_append, edgeEndpoints_append, List.mem_append, List.mem_append,
      edgeEndpoints_map (fun s => (r₁ i, s)), edgeEndpoints_map (fun s => (r₂ i, s))] at hz
    rcases hz with (h1 | h2) | h3
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h1
      have hne : μ_bin i s ≠ s := ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s).mp hs
      exact ⟨Or.inl rfl, fun hi => hne (hbin_init i s hi), fun hi0 hm1 => hne (by dsimp only at hm1; rw [hm1]; exact hbin_m1 i hi0)⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h2
      have hne : μ_bin i s ≠ s := ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s).mp hs
      exact ⟨Or.inr rfl, fun hi => hne (hbin_init i s hi), fun hi0 hm1 => hne (by dsimp only at hm1; rw [hm1]; exact hbin_m1 i hi0)⟩
    · rw [mem_edgeEndpoints] at h3; obtain ⟨e, he, hze⟩ := h3
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hsH : s ∈ H_bin i := Finset.mem_toList.mp hs
      have hnot := (Finset.mem_sdiff.mp hsH).2
      have hs_not_init : s ∉ initRows := by
        by_cases hi0 : i = i₀
        · simp only [hi0, ↓reduceIte] at hnot
          exact fun hm => hnot (Finset.mem_insert_of_mem hm)
        · simp only [hi0, ↓reduceIte] at hnot; exact hnot
      have hs_not_m1 : i = i₀ → s ≠ -1 := fun hi0 hm1 => by
        simp only [hi0, ↓reduceIte] at hnot
        exact hnot (hm1 ▸ Finset.mem_insert_self _ _)
      rcases hze with rfl | rfl
      · exact ⟨Or.inl rfl, hs_not_init, hs_not_m1⟩
      · exact ⟨Or.inr rfl, hs_not_init, hs_not_m1⟩
  have hbin_one_nodup : ∀ i : Fin hp, (edgeEndpoints (E_bin_one i)).Nodup := fun i => by
    dsimp only [E_bin_one]
    have hr12 : r₁ i ≠ r₂ i := fun h => by
      have := hr_inj (a₁ := Sum.inl i) (a₂ := Sum.inr i) (by simpa using h); cases this
    have hH_nodup : (edgeEndpoints ((H_bin i).toList.map fun s => ((r₁ i, s), (r₂ i, s)))).Nodup := by
      have haux : ∀ (l : List (ZMod q)), l.Nodup →
          (edgeEndpoints (l.map fun s => ((r₁ i, s), (r₂ i, s)))).Nodup := by
        intro l hl; induction l with
        | nil => simp [edgeEndpoints]
        | cons s l ih =>
          obtain ⟨hs_not, hl'⟩ := List.nodup_cons.mp hl
          simp only [List.map_cons, edgeEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨fun h => hr12 (Prod.mk.inj h).1, ?_⟩, ?_, ih hl'⟩
          · intro hm; rw [List.mem_flatMap] at hm; obtain ⟨e, he, hze⟩ := hm
            obtain ⟨s', hs', rfl⟩ := List.mem_map.mp he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hze
            rcases hze with h | h
            · exact hs_not ((Prod.mk.inj h).2 ▸ hs')
            · exact hr12 (Prod.mk.inj h).1
          · intro hm; rw [List.mem_flatMap] at hm; obtain ⟨e, he, hze⟩ := hm
            obtain ⟨s', hs', rfl⟩ := List.mem_map.mp he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hze
            rcases hze with h | h
            · exact hr12 (Prod.mk.inj h).1.symm
            · exact hs_not ((Prod.mk.inj h).2 ▸ hs')
      exact haux _ (Finset.nodup_toList _)
    rw [edgeEndpoints_append, edgeEndpoints_append, List.nodup_append, List.nodup_append,
      edgeEndpoints_map (fun s => (r₁ i, s)), edgeEndpoints_map (fun s => (r₂ i, s))]
    refine ⟨⟨(matchingEdges_props (μ_bin i) (hbin_inv i)).1.map fun a b h => (Prod.mk.inj h).2,
      (matchingEdges_props (μ_bin i) (hbin_inv i)).1.map fun a b h => (Prod.mk.inj h).2, ?_⟩,
      hH_nodup, ?_⟩
    · rintro z hz1 _ hz2 rfl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hz2
      exact hr12 (Prod.mk.inj heq).1.symm
    · rintro z hz12 _ hz3 rfl
      rw [mem_edgeEndpoints] at hz3; obtain ⟨e, he, hze⟩ := hz3
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hs_fix : μ_bin i s = s := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hs)).1).2
      have hzs : z.2 = s := by rcases hze with rfl | rfl <;> rfl
      rcases List.mem_append.mp hz12 with h1 | h2
      · obtain ⟨s', hs', hpeq⟩ := List.mem_map.mp h1
        have hs's : s' = s := by rw [← hzs, ← hpeq]
        exact ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s').mp hs' (hs's ▸ hs_fix)
      · obtain ⟨s', hs', hpeq⟩ := List.mem_map.mp h2
        have hs's : s' = s := by rw [← hzs, ← hpeq]
        exact ((matchingEdges_props (μ_bin i) (hbin_inv i)).2.1 s').mp hs' (hs's ▸ hs_fix)
  have hbins_nodup : (edgeEndpoints E_bins).Nodup := by
    have haux : ∀ (l : List (Fin hp)), l.Nodup → (edgeEndpoints (l.map E_bin_one).flatten).Nodup := by
      intro l hl; induction l with
      | nil => simp [edgeEndpoints]
      | cons i l ih =>
        obtain ⟨hi_not, hl'⟩ := List.nodup_cons.mp hl
        simp only [List.map_cons, List.flatten_cons, edgeEndpoints_append, List.nodup_append]
        refine ⟨hbin_one_nodup i, ih hl', ?_⟩
        rintro z hz1 _ hz2 rfl
        rw [mem_edgeEndpoints] at hz2; obtain ⟨e, he, hze⟩ := hz2
        rw [List.mem_flatten] at he; obtain ⟨blk, hblk, heblk⟩ := he
        obtain ⟨i', hi'l, rfl⟩ := List.mem_map.mp hblk
        have h1 := (hbin_one_mem i z hz1).1
        have h2 := (hbin_one_mem i' z (mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩)).1
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hi_not (Sum.inl.inj (hr_inj (a₁ := Sum.inl i) (a₂ := Sum.inl i') (by simpa using h1.symm.trans h2)) ▸ hi'l)
        · cases hr_inj (a₁ := Sum.inl i) (a₂ := Sum.inr i') (by simpa using h1.symm.trans h2)
        · cases hr_inj (a₁ := Sum.inr i) (a₂ := Sum.inl i') (by simpa using h1.symm.trans h2)
        · exact hi_not (Sum.inr.inj (hr_inj (a₁ := Sum.inr i) (a₂ := Sum.inr i') (by simpa using h1.symm.trans h2)) ▸ hi'l)
    exact haux _ (Finset.nodup_toList _)
  have hbins_mem : ∀ z : ZMod p × ZMod q, z ∈ edgeEndpoints E_bins →
      z.1 ≠ 0 ∧ z.2 ∉ initRows ∧ (z.1 = r₁ i₀ → z.2 ≠ -1) := by
    intro z hz; rw [mem_edgeEndpoints] at hz; obtain ⟨e, he, hze⟩ := hz
    rw [List.mem_flatten] at he; obtain ⟨blk, hblk, heblk⟩ := he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hblk
    have h1 := hbin_one_mem i z (mem_edgeEndpoints.mpr ⟨e, heblk, hze⟩)
    refine ⟨?_, h1.2.1, fun hz1 => ?_⟩
    · rcases h1.1 with h | h <;> rw [h]
      · exact (hr_ne0 i).1
      · exact (hr_ne0 i).2
    · rcases h1.1 with h | h
      · have hi : i = i₀ := Sum.inl.inj (hr_inj (a₁ := Sum.inl i) (a₂ := Sum.inl i₀) (by simpa using h.symm.trans hz1))
        exact h1.2.2 hi
      · cases hr_inj (a₁ := Sum.inr i) (a₂ := Sum.inl i₀) (by simpa using h.symm.trans hz1)
  have h0_in_init : (0 : ZMod q) ∈ initRows :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have h0_ne_m1 : (0 : ZMod q) ≠ (-1 : ZMod q) := fun h => hm1_not_init (h ▸ h0_in_init)
  have hextra_nodup : (edgeEndpoints E_extra).Nodup := by
    simp only [E_extra, edgeEndpoints, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
    exact ⟨fun h => h0_ne_m1 (Prod.mk.inj h).2, by simp⟩
  have hall_nodup : (edgeEndpoints E_all).Nodup := by
    dsimp only [E_all]
    rw [edgeEndpoints_append, edgeEndpoints_append, edgeEndpoints_append, edgeEndpoints_append,
      List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨hcol0_nodup, hrow0_nodup, fun z h1 _ h2 heq => (hcol0_mem z h1).2 (hrow0_mem z (heq ▸ h2)).2⟩,
      hpeel_nodup, ?_⟩, hbins_nodup, ?_⟩, hextra_nodup, ?_⟩
    · rintro z h12 _ h3 rfl
      rcases List.mem_append.mp h12 with h1 | h2
      · exact (hpeel_mem z h3).1 (hcol0_mem z h1).1
      · exact (hpeel_mem z h3).2.2 (hrow0_mem z h2).2
    · rintro z h123 _ h4 rfl
      rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact (hbins_mem z h4).1 (hcol0_mem z h1).1
        · exact (hbins_mem z h4).2.1 ((hrow0_mem z h2).2.symm ▸ h0_in_init)
      · exact (hbins_mem z h4).2.1 (hpeel_mem z h3).2.1
    · rintro z h1234 _ h5 rfl
      simp only [E_extra, edgeEndpoints, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases List.mem_append.mp h1234 with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases h5 with rfl | rfl
            · exact (hr_ne0 i₀).1 (hcol0_mem _ h1).1
            · exact (hr_ne0 i₀).1 (hcol0_mem _ h1).1
          · rcases h5 with rfl | rfl
            · exact (hrow0_mem _ h2).1 rfl
            · exact h0_ne_m1 (hrow0_mem _ h2).2.symm
        · rcases h5 with rfl | rfl
          · exact (hpeel_mem _ h3).2.2 rfl
          · exact hm1_not_init (hpeel_mem _ h3).2.1
      · rcases h5 with rfl | rfl
        · exact (hbins_mem _ h4).2.1 h0_in_init
        · exact (hbins_mem _ h4).2.2 rfl rfl
  -- 7. Map `E_all` through `e'` and compute exact distance multiset!
  let E_zmod : List (ZMod (p * q) × ZMod (p * q)) := E_all.map fun x => (e' x.1, e' x.2)
  have hEz_nodup : (edgeEndpoints E_zmod).Nodup := by
    dsimp only [E_zmod]; rw [edgeEndpoints_map]; exact hall_nodup.map e'.injective
  have hv_odd : p * q = 2 * (hp + hq + 2 * hp * hq) + 1 := by dsimp only [p, q]; ring
  have hdist_ms : ((E_zmod.map fun x => zmodDist (p * q) x.1 x.2 : List ℕ) : Multiset ℕ) =
      ((((a_extra :: PA' : List ℕ) : Multiset ℕ) + ((a_extra :: PA' : List ℕ) : Multiset ℕ) +
        (remA : Multiset ℕ)).map (p * ·)) +
      ((((removed : Multiset ℕ) + (removed : Multiset ℕ) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        (remB : Multiset ℕ)).map (q * ·))) := by
    have hme_len : ∀ {m : ℕ} [NeZero m] (π : Equiv.Perm (ZMod m)) (hπ : π * π = 1) (L : List ℕ),
        doubleLengths m π = (L : Multiset ℕ) + (L : Multiset ℕ) →
        (((matchingEdges m π).map fun x => zmodDist m x.1 x.2 : List ℕ) : Multiset ℕ) = (L : Multiset ℕ) :=
      fun π hπ L hd => multiset_eq_of_double_eq ((matchingEdges_props π hπ).2.2.2.trans hd)
    have hunscale_map : ∀ (L : List ℕ), (∀ a ∈ L, 1 ≤ a ∧ a ≤ hq) →
        ((L.map sd : List ℕ) : Multiset ℕ).map (fun x => p * unscale x) = (L : Multiset ℕ).map (p * ·) := by
      intro L hL
      rw [← Multiset.map_coe, Multiset.map_map]
      refine Multiset.map_congr rfl fun a ha => ?_
      simp only [Function.comp_def, hunscale_sd a (hL a ha).1 (hL a ha).2]
    have hcol0_d : (((E_col0.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) =
        (p * a_extra) ::ₘ (remA : Multiset ℕ).map (p * ·) := by
      have hlist : (E_col0.map fun x => zmodDist (p * q) (e' x.1) (e' x.2)) =
          ((matchingEdges q μ_col0).map fun x => zmodDist q x.1 x.2).map (fun d => p * unscale d) := by
        simp only [E_col0, List.map_map, Function.comp_def, he'_vert]
      rw [hlist, ← Multiset.map_coe, hme_len μ_col0 hcol0_inv (1 :: remA_s) hcol0_dbl,
        ← Multiset.cons_coe, Multiset.map_cons, hunscale_1, hunscale_map remA hremA_rng]
    have hrow0_d : (((E_row0.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) =
        (q * (bins i₀).1) ::ₘ (remB : Multiset ℕ).map (q * ·) := by
      have hlist : (E_row0.map fun x => zmodDist (p * q) (e' x.1) (e' x.2)) =
          ((matchingEdges p π_row0).map fun x => zmodDist p x.1 x.2).map (q * ·) := by
        simp only [E_row0, List.map_map, Function.comp_def, he'_horiz]
      rw [hlist, ← Multiset.map_coe, hme_len π_row0 hrow0_inv ((bins i₀).1 :: remB) hrow0_dbl,
        ← Multiset.cons_coe, Multiset.map_cons]
    have hpeel_d : (((E_peel.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) =
        ((removed : Multiset ℕ) + (removed : Multiset ℕ)).map (q * ·) := by
      dsimp only [E_peel]
      rw [List.map_flatten, List.map_map, list_flatten_map_coe, Finset.coe_toList]
      have h1 : ∀ j : Fin k, (((List.map (fun x => zmodDist (p * q) (e' x.1) (e' x.2)) ∘ E_peel_one) j : List ℕ) : Multiset ℕ) =
          ((chunks j : Multiset ℕ).map (q * ·)) + ((chunks j : Multiset ℕ).map (q * ·)) := fun j => by
        simp only [Function.comp_def, E_peel_one, List.map_append]
        have hl1 : (((matchingEdges p (π_peel j)).map fun x =>
              ((x.1, ((2 * j.1 + 1 : ℕ) : ZMod q)), (x.2, ((2 * j.1 + 1 : ℕ) : ZMod q)))).map
            fun x => zmodDist (p * q) (e' x.1) (e' x.2)) =
            ((matchingEdges p (π_peel j)).map fun x => zmodDist p x.1 x.2).map (q * ·) := by
          simp only [List.map_map, Function.comp_def, he'_horiz]
        have hl2 : (((matchingEdges p (π_peel j)).map fun x =>
              ((x.1, ((2 * j.1 + 2 : ℕ) : ZMod q)), (x.2, ((2 * j.1 + 2 : ℕ) : ZMod q)))).map
            fun x => zmodDist (p * q) (e' x.1) (e' x.2)) =
            ((matchingEdges p (π_peel j)).map fun x => zmodDist p x.1 x.2).map (q * ·) := by
          simp only [List.map_map, Function.comp_def, he'_horiz]
        rw [hl1, hl2, ← Multiset.coe_add, ← Multiset.map_coe,
          hme_len (π_peel j) (hpeel_inv j) (chunks j) (hpeel_dbl j)]
      simp_rw [h1, Multiset.bind_add]
      rw [Multiset.map_add, ← Multiset.map_bind, hchunks_ms]
    have hbins_d : (q * (bins i₀).1) ::ₘ (((E_bins.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) =
        (((PA' : Multiset ℕ) + (PA' : Multiset ℕ)).map (p * ·)) +
        ((Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
          Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ))).map (q * ·)) := by
      dsimp only [E_bins]
      rw [List.map_flatten, List.map_map, list_flatten_map_coe, Finset.coe_toList]
      have h1 : ∀ i : Fin hp, (((List.map (fun x => zmodDist (p * q) (e' x.1) (e' x.2)) ∘ E_bin_one) i : List ℕ) : Multiset ℕ) =
          (((Vs i : Multiset ℕ).map (p * ·)) + ((Vs i : Multiset ℕ).map (p * ·))) +
          Multiset.replicate (if i = i₀ then 2 * (bins i).2 - 1 else 2 * (bins i).2) (q * (bins i).1) := fun i => by
        simp only [Function.comp_def, E_bin_one, List.map_append]
        have hl1 : (((matchingEdges q (μ_bin i)).map fun x => ((r₁ i, x.1), (r₁ i, x.2))).map
            fun x => zmodDist (p * q) (e' x.1) (e' x.2)) =
            ((matchingEdges q (μ_bin i)).map fun x => zmodDist q x.1 x.2).map (fun d => p * unscale d) := by
          simp only [List.map_map, Function.comp_def, he'_vert]
        have hl2 : (((matchingEdges q (μ_bin i)).map fun x => ((r₂ i, x.1), (r₂ i, x.2))).map
            fun x => zmodDist (p * q) (e' x.1) (e' x.2)) =
            ((matchingEdges q (μ_bin i)).map fun x => zmodDist q x.1 x.2).map (fun d => p * unscale d) := by
          simp only [List.map_map, Function.comp_def, he'_vert]
        have hl3 : (((H_bin i).toList.map fun s => ((r₁ i, s), (r₂ i, s))).map
            fun x => zmodDist (p * q) (e' x.1) (e' x.2)) =
            List.replicate (if i = i₀ then 2 * (bins i).2 - 1 else 2 * (bins i).2) (q * (bins i).1) := by
          rw [List.map_map]
          have hcon : (fun s : ZMod q => zmodDist (p * q) (e' (r₁ i, s)) (e' (r₂ i, s))) =
              fun _ => q * (bins i).1 := funext fun s => by rw [he'_horiz, hr_dist i]
          simp only [Function.comp_def, hcon, List.map_const', Finset.length_toList, hH_card i]
        rw [hl1, hl2, hl3, ← Multiset.coe_add, ← Multiset.coe_add,
          ← Multiset.map_coe, hme_len (μ_bin i) (hbin_inv i) ((Vs i).map sd) (hbin_dbl i),
          hunscale_map (Vs i) (hVs_rng i)]; rfl
      simp_rw [h1, Multiset.bind_add]
      have hV_tot : (Finset.univ : Finset (Fin hp)).val.bind (fun a => (Vs a : Multiset ℕ).map (p * ·)) +
          (Finset.univ : Finset (Fin hp)).val.bind (fun a => (Vs a : Multiset ℕ).map (p * ·)) =
          ((PA' : Multiset ℕ) + (PA' : Multiset ℕ)).map (p * ·) := by
        rw [Multiset.map_add, ← Multiset.map_bind, hVs_ms]
      have hB_tot : (q * (bins i₀).1) ::ₘ
          (Finset.univ : Finset (Fin hp)).val.bind
            (fun i => Multiset.replicate (if i = i₀ then 2 * (bins i).2 - 1 else 2 * (bins i).2) (q * (bins i).1)) =
          (Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
            Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ))).map (q * ·) := by
        have hsplit : (Finset.univ : Finset (Fin hp)).val =
            i₀ ::ₘ ((Finset.univ : Finset (Fin hp)).erase i₀).val := by
          have hins := Finset.insert_erase (Finset.mem_univ i₀)
          conv_lhs => rw [← hins]
          exact Finset.insert_val_of_notMem (Finset.notMem_erase _ _)
        have hsub : (Finset.univ : Finset (Fin hp)).val.bind
            (fun i => Multiset.replicate (2 * (bins i).2) (q * (bins i).1)) =
            (Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
              Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ))).map (q * ·) := by
          have hbind_sum : ∀ (s : Multiset (Fin hp)) (f : Fin hp → Multiset ℕ),
              s.bind (fun i => f i + f i) = s.bind f + s.bind f := by
            intro s f
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a s ih => simp only [Multiset.cons_bind, ih]; ac_rfl
          rw [Multiset.map_add, Multiset.map_bind,
            ← hbind_sum Finset.univ.val (fun a => (List.replicate (bins a).2 (bins a).1 : Multiset ℕ).map (q * ·))]
          refine Multiset.bind_congr fun i _ => ?_
          have h2u : (bins i).2 + (bins i).2 = 2 * (bins i).2 := by omega
          simp only [Multiset.coe_replicate, Multiset.map_replicate, ← Multiset.replicate_add, h2u]
        rw [← hsub, hsplit, Multiset.cons_bind, Multiset.cons_bind]
        have heq_rest : ((Finset.univ : Finset (Fin hp)).erase i₀).val.bind
            (fun i => Multiset.replicate (if i = i₀ then 2 * (bins i).2 - 1 else 2 * (bins i).2) (q * (bins i).1)) =
            ((Finset.univ : Finset (Fin hp)).erase i₀).val.bind
              (fun i => Multiset.replicate (2 * (bins i).2) (q * (bins i).1)) := by
          refine Multiset.bind_congr fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1
          simp only [hne, ↓reduceIte]
        rw [heq_rest, ← Multiset.cons_add]
        simp only [↓reduceIte]
        have hcons_rep : (q * (bins i₀).1) ::ₘ Multiset.replicate (2 * (bins i₀).2 - 1) (q * (bins i₀).1) =
            Multiset.replicate (2 * (bins i₀).2) (q * (bins i₀).1) := by
          have hpos : 2 * (bins i₀).2 = (2 * (bins i₀).2 - 1) + 1 := by omega
          conv_rhs => rw [hpos, Multiset.replicate_succ]
        rw [hcons_rep]
      rw [hV_tot, ← Multiset.add_cons, hB_tot]
    have hextra_d : (((E_extra.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) =
        (p * a_extra) ::ₘ 0 := by
      simp only [E_extra, List.map_cons, List.map_nil, he'_vert]
      have hd1 : zmodDist q 0 (-1 : ZMod q) = 1 :=
        zmodDist_eq_of_sub _hhq (Or.inl (by ring))
      rw [hd1, hunscale_1]; rfl
    have hE_all_map : ((E_zmod.map fun x => zmodDist (p * q) x.1 x.2 : List ℕ) : Multiset ℕ) =
        (((E_col0.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) +
        (((E_row0.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) +
        (((E_peel.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) +
        (((E_bins.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) +
        (((E_extra.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) := by
      simp only [E_zmod, E_all, List.map_map, Function.comp_def, List.map_append, Multiset.coe_add]
    rw [hE_all_map, hcol0_d, hrow0_d, hpeel_d, hextra_d]
    have hcons_rearr :
        ((p * a_extra) ::ₘ (remA : Multiset ℕ).map (p * ·)) +
        ((q * (bins i₀).1) ::ₘ (remB : Multiset ℕ).map (q * ·)) +
        ((removed : Multiset ℕ) + (removed : Multiset ℕ)).map (q * ·) +
        (((E_bins.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ)) +
        ((p * a_extra) ::ₘ 0) =
        ((p * a_extra) ::ₘ (p * a_extra) ::ₘ (remA : Multiset ℕ).map (p * ·)) +
        ((remB : Multiset ℕ).map (q * ·) + ((removed : Multiset ℕ) + (removed : Multiset ℕ)).map (q * ·)) +
        ((q * (bins i₀).1) ::ₘ (((E_bins.map fun x => zmodDist (p * q) (e' x.1) (e' x.2) : List ℕ) : Multiset ℕ))) := by
      ext x
      simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_zero]
      omega
    rw [hcons_rearr, hbins_d]
    simp only [← Multiset.cons_coe, Multiset.map_cons, Multiset.map_add, Multiset.cons_add, Multiset.add_cons]
    ac_rfl
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
  obtain ⟨μ, hμ_inv, _, hμ_dbl⟩ := exists_matching_of_disjoint_edges_odd hv_odd E_zmod hEz_nodup
  exact ⟨μ, hμ_inv, by rw [hμ_dbl, hdist_ms]⟩

/-! ## Section 5: Main Theorem SP — Full Pasotti–Pellegrini Conjecture for ALL Odd Semiprimes `v = p * q` -/

/-- Helper: given distinct odd primes `p = 2 * hp + 1 < q = 2 * hq + 1`, and lists `A` (in `{1..hq}`)
and `B` (in `{1..hp}`) with `A.length + B.length = hp + hq + 2 * hp * hq`, `A.length ≤ p * hq`,
`B.length ≤ q * hp`, constructs a partial matching `μ` on `ZMod (p * q)` with exact edge-length
multiset `A.map (p * ·) + B.map (q * ·)`. -/
private lemma exists_semiprime_full_nonunit_matching {hp hq : ℕ} (hhp : 1 ≤ hp) (hlt : hp < hq)
    (hp_prime : (2 * hp + 1).Prime) (hq_prime : (2 * hq + 1).Prime)
    (A B : List ℕ)
    (hA_rng : ∀ a ∈ A, 1 ≤ a ∧ a ≤ hq) (hB_rng : ∀ b ∈ B, 1 ≤ b ∧ b ≤ hp)
    (hAB_sum : A.length + B.length = hp + hq + 2 * hp * hq)
    (hA_le : A.length ≤ (2 * hp + 1) * hq) (hB_le : B.length ≤ (2 * hq + 1) * hp) :
    let p := 2 * hp + 1
    let q := 2 * hq + 1
    let L_ms : Multiset ℕ := (A : Multiset ℕ).map (p * ·) + (B : Multiset ℕ).map (q * ·)
    ∃ μ : Equiv.Perm (ZMod (p * q)),
      μ * μ = 1 ∧ doubleLengths (p * q) μ = L_ms + L_ms := by
  let p := 2 * hp + 1
  let q := 2 * hq + 1
  have hhq : 1 ≤ hq := by omega
  have hpq_ne : p ≠ q := by dsimp only [p, q]; omega
  have hA_ge : hq ≤ A.length := by nlinarith
  have hB_ge : hp ≤ B.length := by nlinarith
  let δ : ℕ := (A.length - hq) % 2
  have hδ : δ ≤ 1 := by dsimp only [δ]; omega
  let S : ℕ := (A.length - hq + δ) / 2
  let R : ℕ := (B.length - hp + δ) / 2
  have h2mul : 2 * hp * hq = 2 * (hp * hq) := by ring
  have hAB_sum' : A.length + B.length = hp + hq + 2 * (hp * hq) := by rw [← h2mul]; exact hAB_sum
  have hpar_same : (B.length - hp) % 2 = δ := by dsimp only [δ]; omega
  have hA_eq : A.length + δ = hq + 2 * S := by dsimp only [S, δ]; omega
  have hB_eq : B.length + δ = hp + 2 * R := by dsimp only [R]; omega
  have hSR_sum : S + R = hp * hq + δ := by omega
  have hS_ge_δ : δ ≤ S := by
    by_cases h0 : δ = 0
    · omega
    · have : A.length ≤ hq + 2 * (hp * hq) := by nlinarith
      have : B.length ≤ hp + 2 * (hp * hq) := by nlinarith
      omega
  have hR_ge_δ : δ ≤ R := by
    by_cases h0 : δ = 0
    · omega
    · have : A.length ≤ hq + 2 * (hp * hq) := by nlinarith
      omega
  obtain ⟨PA, remA, hPA_len, hremA_len, hPA_rng, hremA_rng, hA_ms⟩ :=
    extract_equal_pairs (h := hq) (X := S) (δ := δ) hδ (by omega) A hA_eq hA_rng
  obtain ⟨PB, remB, hPB_len, hremB_len, hPB_rng, hremB_rng, hB_ms⟩ :=
    extract_equal_pairs (h := hp) (X := R) (δ := δ) hδ (by omega) B hB_eq hB_rng
  by_cases hcond : R < hp + hq ∨ R + hp + hq ≤ hp * hq + δ
  · -- **Case A or C (`p, q` in original order):**
    obtain ⟨k, removed, bins, hrem_len, hrem_rng, hbins_props, hbins_sum, hkhp, h2k, hPB_ms⟩ :=
      exists_interval_bin_packing hhp hlt hδ hcond PB hPB_len hPB_rng
    have h2k_le_hq : 2 * k ≤ hq := by
      rcases h2k with h | rfl
      · have h1 : (2 * k) * hp ≤ hq * hp := by rw [mul_comm hq hp]; omega
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      · omega
    have h2k_lt : 2 * k + 2 ≤ q := by dsimp only [q]; omega
    have hB_full : (B : Multiset ℕ) = (removed : Multiset ℕ) + (removed : Multiset ℕ) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        Finset.univ.val.bind (fun i : Fin hp => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        (remB : Multiset ℕ) := by
      rw [← hB_ms, ← hPB_ms]; ac_rfl
    by_cases hδ0 : δ = 0
    · have hS_sum : Finset.univ.sum (fun i : Fin hp => hq - k - (bins i).2) = PA.length := by
        have h1 : Finset.univ.sum (fun i : Fin hp => hq - k - (bins i).2) +
            Finset.univ.sum (fun i : Fin hp => (bins i).2) = hp * (hq - k) := by
          rw [← Finset.sum_add_distrib]
          have hcon : ∀ i ∈ (Finset.univ : Finset (Fin hp)), hq - k - (bins i).2 + (bins i).2 = hq - k :=
            fun i _ => Nat.sub_add_cancel (hbins_props i).2.2.2
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h2 : hp * (hq - k) + k * hp = hp * hq := by
          rw [mul_comm k hp, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        rw [hbins_sum] at h1; rw [hPA_len]; omega
      obtain ⟨μ, hμ_inv, hμ_dbl⟩ :=
        exists_grid_matching_even hhp hhq hpq_ne hp_prime hq_prime (by omega)
          remA PA remB removed bins (by omega) hremA_rng hPA_rng (by omega) hremB_rng
          hrem_len hrem_rng hbins_props hS_sum
      refine ⟨μ, hμ_inv, ?_⟩
      change doubleLengths (p * q) μ = _
      rw [hμ_dbl, hA_ms, ← hB_full]
    · have hδ1 : δ = 1 := by omega
      have hsum_gt : k * hp < Finset.univ.sum (fun i : Fin hp => (bins i).2) := by
        rw [hbins_sum]
        rcases h2k with h | rfl
        · have : 2 * k * hp = k * hp + k * hp := by ring
          omega
        · omega
      have hex_i0 : ∃ i₀ : Fin hp, k + 1 ≤ (bins i₀).2 := by
        by_contra hno
        push Not at hno
        have hle : Finset.univ.sum (fun i : Fin hp => (bins i).2) ≤ hp * k := by
          calc Finset.univ.sum (fun i : Fin hp => (bins i).2)
              ≤ Finset.univ.sum (fun _ : Fin hp => k) := Finset.sum_le_sum fun i _ => by have := hno i; omega
            _ = hp * k := by simp
        rw [mul_comm hp k] at hle; omega
      obtain ⟨i₀, hi0_ge⟩ := hex_i0
      cases hPA_eq : PA with
      | nil => simp [hPA_eq] at hPA_len; omega
      | cons a_extra PA' =>
        have ha_rng : 1 ≤ a_extra ∧ a_extra ≤ hq := hPA_rng a_extra (by rw [hPA_eq]; exact List.mem_cons_self ..)
        have hPA'_rng : ∀ a ∈ PA', 1 ≤ a ∧ a ≤ hq := fun a ha =>
          hPA_rng a (by rw [hPA_eq]; exact List.mem_cons_of_mem _ ha)
        have hPA'_len : PA'.length = S - 1 := by
          rw [hPA_eq, List.length_cons] at hPA_len; omega
        have hS_sum : Finset.univ.sum (fun i : Fin hp => hq - k - (bins i).2) = PA'.length := by
          have h1 : Finset.univ.sum (fun i : Fin hp => hq - k - (bins i).2) +
              Finset.univ.sum (fun i : Fin hp => (bins i).2) = hp * (hq - k) := by
            rw [← Finset.sum_add_distrib]
            have hcon : ∀ i ∈ (Finset.univ : Finset (Fin hp)), hq - k - (bins i).2 + (bins i).2 = hq - k :=
              fun i _ => Nat.sub_add_cancel (hbins_props i).2.2.2
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have h2 : hp * (hq - k) + k * hp = hp * hq := by
            rw [mul_comm k hp, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          rw [hbins_sum] at h1; rw [hPA'_len]; omega
        obtain ⟨μ, hμ_inv, hμ_dbl⟩ :=
          exists_grid_matching_odd hhp hhq hpq_ne hp_prime hq_prime h2k_lt
            a_extra ha_rng remA PA' remB removed bins i₀ (by omega) hremA_rng hPA'_rng
            (by omega) hremB_rng hrem_len hrem_rng hbins_props hi0_ge hS_sum
        refine ⟨μ, hμ_inv, ?_⟩
        rw [hPA_eq] at hA_ms
        change doubleLengths (p * q) μ = _
        rw [hμ_dbl, hA_ms, ← hB_full]
  · -- **Case B (`S < hp + hq`):** swap `(hp, hq, A, B)` to `(hq, hp, B, A)` and use `k = 0`!
    have hS_small : S < hq + hp := by omega
    obtain ⟨removed, bins, hrem_len, hrem_rng, hbins_props, hbins_sum, hPA_ms⟩ :=
      exists_interval_bin_packing_k0 (δ := δ) hhq hhp hS_small PA hPA_len hPA_rng
    have hA_full : (A : Multiset ℕ) = (removed : Multiset ℕ) + (removed : Multiset ℕ) +
        Finset.univ.val.bind (fun i : Fin hq => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        Finset.univ.val.bind (fun i : Fin hq => (List.replicate (bins i).2 (bins i).1 : Multiset ℕ)) +
        (remA : Multiset ℕ) := by
      rw [← hA_ms, ← hPA_ms]; ac_rfl
    have hqp_ne : q ≠ p := hpq_ne.symm
    have hmul_comm : q * p = p * q := mul_comm q p
    have : NeZero (q * p) := ⟨Nat.mul_ne_zero (by dsimp only [q]; omega) (by dsimp only [p]; omega)⟩
    have : NeZero (p * q) := ⟨Nat.mul_ne_zero (by dsimp only [p]; omega) (by dsimp only [q]; omega)⟩
    by_cases hδ0 : δ = 0
    · have hR_sum : Finset.univ.sum (fun i : Fin hq => hp - 0 - (bins i).2) = PB.length := by
        have h1 : Finset.univ.sum (fun i : Fin hq => hp - (bins i).2) +
            Finset.univ.sum (fun i : Fin hq => (bins i).2) = hq * hp := by
          rw [← Finset.sum_add_distrib]
          have hcon : ∀ i ∈ (Finset.univ : Finset (Fin hq)), hp - (bins i).2 + (bins i).2 = hp :=
            fun i _ => Nat.sub_add_cancel (hbins_props i).2.2.2
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        simp only [Nat.sub_zero]
        rw [hbins_sum] at h1; rw [mul_comm hq hp] at h1; rw [hPB_len]; omega
      obtain ⟨μ, hμ_inv, hμ_dbl⟩ :=
        exists_grid_matching_even (k := 0) hhq hhp hqp_ne hq_prime hp_prime (by omega)
          remB PB remA removed bins (by omega) hremB_rng hPB_rng (by omega) hremA_rng
          (by simpa using hrem_len) hrem_rng (by simpa using hbins_props) hR_sum
      refine cast_matching_eq hmul_comm ⟨μ, hμ_inv, ?_⟩
      rw [hμ_dbl, hB_ms, ← hA_full, add_comm ((B : Multiset ℕ).map (q * ·)) ((A : Multiset ℕ).map (p * ·))]
    · have hδ1 : δ = 1 := by omega
      have hsum_gt : 0 < Finset.univ.sum (fun i : Fin hq => (bins i).2) := by rw [hbins_sum]; omega
      have hex_i0 : ∃ i₀ : Fin hq, 1 ≤ (bins i₀).2 := by
        by_contra hno; push Not at hno
        have h0 : Finset.univ.sum (fun i : Fin hq => (bins i).2) = 0 :=
          Finset.sum_eq_zero fun i _ => by have := hno i; omega
        omega
      obtain ⟨i₀, hi0_ge⟩ := hex_i0
      cases hPB_eq : PB with
      | nil => simp [hPB_eq] at hPB_len; omega
      | cons b_extra PB' =>
        have hb_rng : 1 ≤ b_extra ∧ b_extra ≤ hp := hPB_rng b_extra (by rw [hPB_eq]; exact List.mem_cons_self ..)
        have hPB'_rng : ∀ b ∈ PB', 1 ≤ b ∧ b ≤ hp := fun b hb =>
          hPB_rng b (by rw [hPB_eq]; exact List.mem_cons_of_mem _ hb)
        have hPB'_len : PB'.length = R - 1 := by
          rw [hPB_eq, List.length_cons] at hPB_len; omega
        have hR_sum : Finset.univ.sum (fun i : Fin hq => hp - 0 - (bins i).2) = PB'.length := by
          have h1 : Finset.univ.sum (fun i : Fin hq => hp - (bins i).2) +
              Finset.univ.sum (fun i : Fin hq => (bins i).2) = hq * hp := by
            rw [← Finset.sum_add_distrib]
            have hcon : ∀ i ∈ (Finset.univ : Finset (Fin hq)), hp - (bins i).2 + (bins i).2 = hp :=
              fun i _ => Nat.sub_add_cancel (hbins_props i).2.2.2
            rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          simp only [Nat.sub_zero]
          rw [hbins_sum] at h1; rw [mul_comm hq hp] at h1; rw [hPB'_len]; omega
        obtain ⟨μ, hμ_inv, hμ_dbl⟩ :=
          exists_grid_matching_odd (k := 0) hhq hhp hqp_ne hq_prime hp_prime (by omega)
            b_extra hb_rng remB PB' remA removed bins i₀ (by omega) hremB_rng hPB'_rng
            (by omega) hremA_rng (by simpa using hrem_len) hrem_rng (by simpa using hbins_props) hi0_ge hR_sum
        rw [hPB_eq] at hB_ms
        refine cast_matching_eq hmul_comm ⟨μ, hμ_inv, ?_⟩
        rw [hμ_dbl, hB_ms, ← hA_full, add_comm ((B : Multiset ℕ).map (q * ·)) ((A : Multiset ℕ).map (p * ·))]

/-- Core involution theorem for distinct odd primes `p < q`. -/
private lemma exists_near1Factor_semiprime_lt {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hv : p * q = 2 * n + 1)
    (L : List ℕ) (hL_len : L.length = n) (hL_rng : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n)
    (hL_adm_p : (L.filter fun d => decide (p ∣ d)).length ≤ (p * q - p) / 2)
    (hL_adm_q : (L.filter fun d => decide (q ∣ d)).length ≤ (p * q - q) / 2) :
    ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
      μ * μ = 1 ∧ (∀ z, μ z = z ↔ z = 0) ∧
      doubleLengths (2 * n + 1) μ = (L : Multiset ℕ) + (L : Multiset ℕ) := by
  have hp_odd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | h
    · omega
    · exact h
  have hq_odd : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hq with rfl | h
    · omega
    · exact h
  let hp' : ℕ := p / 2
  let hq' : ℕ := q / 2
  have hp_eq : p = 2 * hp' + 1 := by dsimp only [hp']; omega
  have hq_eq : q = 2 * hq' + 1 := by dsimp only [hq']; omega
  have hhp1 : 1 ≤ hp' := by have := hp.two_le; omega
  have hlt' : hp' < hq' := by omega
  have hn_eq : n = hp' + hq' + 2 * hp' * hq' := by nlinarith
  have hp_prime' : (2 * hp' + 1).Prime := hp_eq ▸ hp
  have hq_prime' : (2 * hq' + 1).Prime := hq_eq ▸ hq
  -- Split `nonUnits` of `L` into multiples of `p` (`Lp`) and multiples of `q` (`Lq`)!
  let Lp := L.filter fun d => decide (p ∣ d)
  let Lq := L.filter fun d => decide (q ∣ d)
  let A₀ := Lp.map (· / p)
  let B₀ := Lq.map (· / q)
  have hA0_rng : ∀ a ∈ A₀, 1 ≤ a ∧ a ≤ hq' := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    have hdL := (List.mem_filter.mp hd).1
    have hdvd : p ∣ d := of_decide_eq_true (List.mem_filter.mp hd).2
    have hr := hL_rng d hdL
    obtain ⟨m, rfl⟩ := hdvd
    have hm : p * m / p = m := Nat.mul_div_right m (by omega)
    rw [hm]; rw [hp_eq] at hr; constructor <;> nlinarith
  have hB0_rng : ∀ b ∈ B₀, 1 ≤ b ∧ b ≤ hp' := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    have hdL := (List.mem_filter.mp hd).1
    have hdvd : q ∣ d := of_decide_eq_true (List.mem_filter.mp hd).2
    have hr := hL_rng d hdL
    obtain ⟨m, rfl⟩ := hdvd
    have hm : q * m / q = m := Nat.mul_div_right m (by omega)
    rw [hm]; rw [hq_eq] at hr; constructor <;> nlinarith
  -- Show `(nonUnits : Multiset ℕ) = A₀.map (p * ·) + B₀.map (q * ·)`!
  let nonUnits := L.filter fun d => decide (Nat.gcd d (2 * n + 1) ≠ 1)
  have hnon_eq : (nonUnits : Multiset ℕ) = (A₀ : Multiset ℕ).map (p * ·) + (B₀ : Multiset ℕ).map (q * ·) := by
    have hLp_eq : (A₀ : Multiset ℕ).map (p * ·) = (Lp : Multiset ℕ) := by
      dsimp only [A₀]; rw [Multiset.map_coe, List.map_map]
      congr 1
      calc Lp.map ((p * ·) ∘ (· / p)) = Lp.map id :=
            List.map_congr_left fun d hd => by
              simp only [Function.comp_def, id_eq]
              exact Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.mp hd).2)
        _ = Lp := List.map_id Lp
    have hLq_eq : (B₀ : Multiset ℕ).map (q * ·) = (Lq : Multiset ℕ) := by
      dsimp only [B₀]; rw [Multiset.map_coe, List.map_map]
      congr 1
      calc Lq.map ((q * ·) ∘ (· / q)) = Lq.map id :=
            List.map_congr_left fun d hd => by
              simp only [Function.comp_def, id_eq]
              exact Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.mp hd).2)
        _ = Lq := List.map_id Lq
    have hcnt_filt : ∀ (pred : ℕ → Bool) (l : List ℕ) (d : ℕ),
        (l.filter pred).count d = if pred d then l.count d else 0 := by
      intro pred l d
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.filter_cons, List.count_cons]
        cases hpa : pred a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.count_cons, ih]
        · by_cases hda : a = d
          · subst hda; simp [hpa]
          · simp [hda, beq_iff_eq]
        · by_cases hda : a = d
          · subst hda; simp [hpa]
          · simp [hda, beq_iff_eq]
    rw [hLp_eq, hLq_eq, Multiset.coe_add]
    refine Multiset.coe_eq_coe.mpr (List.perm_iff_count.mpr fun d => ?_)
    rw [List.count_append, hcnt_filt, hcnt_filt, hcnt_filt]
    by_cases hdL : d ∈ L
    · have hr := hL_rng d hdL
      have hnot_both : ¬ (p ∣ d ∧ q ∣ d) := by
        rintro ⟨h1, h2⟩
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
        have hdvd := hcop.mul_dvd_of_dvd_of_dvd h1 h2
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hiff : Nat.gcd d (2 * n + 1) ≠ 1 ↔ p ∣ d ∨ q ∣ d := by
        rw [← hv]
        constructor
        · intro hne
          have hgt1 : 1 < Nat.gcd d (p * q) := by
            have hpos : 0 < Nat.gcd d (p * q) := Nat.gcd_pos_of_pos_left _ (by omega)
            omega
          obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (p * q) ≠ 1)
          have hr_d : r ∣ d := hr_dvd.trans (Nat.gcd_dvd_left _ _)
          have hr_pq : r ∣ p * q := hr_dvd.trans (Nat.gcd_dvd_right _ _)
          rcases hr_prime.dvd_mul.mp hr_pq with hrp | hrq
          · exact Or.inl (((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp hrp) ▸ hr_d)
          · exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp hrq) ▸ hr_d)
        · rintro (h1 | h2)
          · have hdvd : p ∣ Nat.gcd d (p * q) := Nat.dvd_gcd h1 (dvd_mul_right p q)
            intro heq; rw [heq] at hdvd; exact hp.not_dvd_one hdvd
          · have hdvd : q ∣ Nat.gcd d (p * q) := Nat.dvd_gcd h2 (dvd_mul_left q p)
            intro heq; rw [heq] at hdvd; exact hq.not_dvd_one hdvd
      by_cases hpd : p ∣ d
      · have hqd : ¬ q ∣ d := fun h => hnot_both ⟨hpd, h⟩
        have hne : Nat.gcd d (2 * n + 1) ≠ 1 := hiff.mpr (Or.inl hpd)
        simp only [decide_eq_true hpd, decide_eq_false hqd, decide_eq_true hne, Bool.false_eq_true,
          ↓reduceIte, add_zero]
      · by_cases hqd : q ∣ d
        · have hne : Nat.gcd d (2 * n + 1) ≠ 1 := hiff.mpr (Or.inr hqd)
          simp only [decide_eq_false hpd, decide_eq_true hqd, decide_eq_true hne, Bool.false_eq_true,
            ↓reduceIte, zero_add]
        · have heq1 : ¬ Nat.gcd d (2 * n + 1) ≠ 1 := fun h => by rcases hiff.mp h with h1 | h2 <;> contradiction
          simp only [decide_eq_false hpd, decide_eq_false hqd, decide_eq_false heq1, Bool.false_eq_true,
            ↓reduceIte, add_zero]
    · have hc0 : L.count d = 0 := List.count_eq_zero.mpr hdL
      simp [hc0]
  have hA0_le : A₀.length ≤ p * hq' := by
    have : (p * q - p) / 2 = p * hq' := by
      have : p * q - p = 2 * (p * hq') := by rw [hq_eq]; ring_nf; omega
      omega
    simpa [A₀, Lp, this] using hL_adm_p
  have hB0_le : B₀.length ≤ q * hp' := by
    have : (p * q - q) / 2 = q * hp' := by
      have : p * q - q = 2 * (q * hp') := by rw [hp_eq]; ring_nf; omega
      omega
    simpa [B₀, Lq, this] using hL_adm_q
  have hsum_le_n : A₀.length + B₀.length ≤ n := by
    have h1 := congrArg Multiset.card hnon_eq
    simp only [Multiset.coe_card, Multiset.card_add, Multiset.card_map] at h1
    have h2 : nonUnits.length ≤ L.length := List.length_filter_le _ _
    omega
  -- Pad `A₀` and `B₀` with `1`s so `A.length + B.length = n` while keeping `A.length ≤ p * hq'` and `B.length ≤ q * hp'`!
  let deficit := n - (A₀.length + B₀.length)
  let padA := min (p * hq' - A₀.length) deficit
  let padB := deficit - padA
  let A := A₀ ++ List.replicate padA 1
  let B := B₀ ++ List.replicate padB 1
  have hA_len : A.length = A₀.length + padA := by simp [A]
  have hB_len : B.length = B₀.length + padB := by simp [B]
  have hAB_sum : A.length + B.length = hp' + hq' + 2 * hp' * hq' := by
    rw [hA_len, hB_len]; dsimp only [padA, padB, deficit]; omega
  have hA_le : A.length ≤ (2 * hp' + 1) * hq' := by
    rw [hA_len, ← hp_eq]; dsimp only [padA]; omega
  have hB_le : B.length ≤ (2 * hq' + 1) * hp' := by
    have hcap_tot : p * hq' + q * hp' ≥ n := by rw [hp_eq, hq_eq, hn_eq]; nlinarith
    rw [hB_len, ← hq_eq]; dsimp only [padB, padA, deficit]; omega
  have hA_rng : ∀ a ∈ A, 1 ≤ a ∧ a ≤ hq' := fun a ha => by
    rcases List.mem_append.mp ha with h1 | h2
    · exact hA0_rng a h1
    · have := (List.mem_replicate.mp h2).2; subst this; omega
  have hB_rng : ∀ b ∈ B, 1 ≤ b ∧ b ≤ hp' := fun b hb => by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hB0_rng b h1
    · have := (List.mem_replicate.mp h2).2; subst this; omega
  obtain ⟨μ_pad, hpad_inv, hpad_dbl⟩ :=
    exists_semiprime_full_nonunit_matching hhp1 hlt' hp_prime' hq_prime' A B hA_rng hB_rng hAB_sum hA_le hB_le
  -- Delete the `padA` copies of `p` and `padB` copies of `q` to get a partial matching of `nonUnits`!
  let D : List ℕ := List.replicate padA p ++ List.replicate padB q
  have hpad_eq : ((A : Multiset ℕ).map (p * ·) + (B : Multiset ℕ).map (q * ·)) =
      (nonUnits : Multiset ℕ) + (D : Multiset ℕ) := by
    simp only [A, B, D, ← Multiset.coe_add, Multiset.map_add, hnon_eq]
    have h1 : (List.replicate padA 1 : Multiset ℕ).map (p * ·) = (List.replicate padA p : Multiset ℕ) := by
      simp
    have h2 : (List.replicate padB 1 : Multiset ℕ).map (q * ·) = (List.replicate padB q : Multiset ℕ) := by
      simp
    rw [h1, h2]; ac_rfl
  have hv' : (2 * hp' + 1) * (2 * hq' + 1) = 2 * n + 1 := by rw [← hp_eq, ← hq_eq]; exact hv
  have : NeZero ((2 * hp' + 1) * (2 * hq' + 1)) := ⟨by omega⟩
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hpad_dbl' : doubleLengths ((2 * hp' + 1) * (2 * hq' + 1)) μ_pad =
      ((nonUnits : Multiset ℕ) + (D : Multiset ℕ)) + ((nonUnits : Multiset ℕ) + (D : Multiset ℕ)) := by
    rw [hpad_dbl, ← hp_eq, ← hq_eq, hpad_eq]
  obtain ⟨μ_pad', hpad'_inv, hpad'_dbl⟩ := cast_matching_eq hv' ⟨μ_pad, hpad_inv, hpad_dbl'⟩
  obtain ⟨μ₀, hμ₀_inv, hμ₀_dbl⟩ := del_submultiset_from_matching D (nonUnits : Multiset ℕ) μ_pad' hpad'_inv hpad'_dbl
  exact exists_near1Factor_of_partial_nonunits L hL_len hL_rng μ₀ hμ₀_inv hμ₀_dbl

/-- **Theorem SP (Full Pasotti–Pellegrini Conjecture — Sufficiency — for ALL Odd Semiprimes `v = p * q`):**
For EVERY pair of odd primes `p, q` (equal or distinct!), `p * q = 2 * n + 1`, and EVERY
admissible multiset `L : Fin n → ℕ` in `{1, ..., n}` satisfying the divisor condition
`#{j : d ∣ L j} ≤ (p * q - d) / 2` for all `d ∣ p * q`, the complete graph `K_{p * q}` admits
a near `1`-factor with cyclic edge-lengths `L`.

For `p = q`, this dispatches to `pasotti_pellegrini_prime_power (r := 2)`. For distinct odd primes
`p ≠ q`, it combines `matching_interval_holes` (FSML), `exists_near1Factor_of_partial_nonunits`
(Theorem D), `extract_equal_pairs`, `exists_interval_bin_packing`, and the CRT grid constructions
`exists_grid_matching_even` / `exists_grid_matching_odd`. -/
theorem pasotti_pellegrini_semiprime {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hv : p * q = 2 * n + 1) (L : Fin n → ℕ)
    (hL_range : ∀ j : Fin n, 1 ≤ L j ∧ L j ≤ n)
    (hL_adm : ∀ d : ℕ, d ∣ p * q → (Finset.univ.filter fun j : Fin n => d ∣ L j).card ≤ (p * q - d) / 2) :
    ∃ (pairs : Fin n → Fin (2 * n) × Fin (2 * n)),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (p * q - diff) = L j := by
  by_cases hpq : p = q
  · subst hpq
    have hv' : p ^ 2 = 2 * n + 1 := by rw [sq]; exact hv
    have hL_adm' : ∀ d : ℕ, d ∣ p ^ 2 → (Finset.univ.filter fun j : Fin n => d ∣ L j).card ≤ (p ^ 2 - d) / 2 := by
      intro d hd; rw [sq] at hd ⊢; exact hL_adm d hd
    simpa [sq] using pasotti_pellegrini_prime_power hp hv' L hL_range hL_adm'
  · -- Distinct odd primes `p ≠ q`: WLOG `p < q` (swap if `q < p`)!
    have hfilter_len : ∀ d : ℕ, ((List.ofFn L).filter fun x => decide (d ∣ x)).length =
        (Finset.univ.filter fun j : Fin n => d ∣ L j).card := fun d => by
      have h1 : ∀ (m : ℕ) (f : Fin m → ℕ), ((List.ofFn f).filter fun x => decide (d ∣ x)).length =
          (Finset.univ.filter fun j : Fin m => d ∣ f j).card := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.ofFn_succ, List.filter_cons]
          have hcard : (Finset.univ.filter fun j : Fin (m + 1) => d ∣ f j).card =
              (if d ∣ f 0 then 1 else 0) + (Finset.univ.filter fun j : Fin m => d ∣ f j.succ).card := by
            have hpart : (Finset.univ.filter fun j : Fin (m + 1) => d ∣ f j) =
                (if d ∣ f 0 then {(0 : Fin (m + 1))} else ∅) ∪
                ((Finset.univ.filter fun j : Fin m => d ∣ f j.succ).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
              ext j; refine Fin.cases ?_ ?_ j
              · split_ifs <;> simp [*]
              · intro j'; split_ifs <;> simp
            have hdisj : Disjoint (if d ∣ f 0 then {(0 : Fin (m + 1))} else ∅)
                ((Finset.univ.filter fun j : Fin m => d ∣ f j.succ).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
              split_ifs <;> simp
            rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
            split_ifs <;> simp
          rw [hcard, ← ih (fun j => f j.succ)]
          by_cases h : d ∣ f 0
          · simp [h]; omega
          · simp [h]
      exact h1 n L
    have hL_list_rng : ∀ d ∈ List.ofFn L, 1 ≤ d ∧ d ≤ n := fun d hd => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd; exact hL_range j
    have hex_μ : ∃ μ : Equiv.Perm (ZMod (2 * n + 1)),
        μ * μ = 1 ∧ (∀ z, μ z = z ↔ z = 0) ∧
        doubleLengths (2 * n + 1) μ = (List.ofFn L : Multiset ℕ) + (List.ofFn L : Multiset ℕ) := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact exists_near1Factor_semiprime_lt hp hq hlt hv (List.ofFn L) (by simp) hL_list_rng
          (by rw [hfilter_len]; exact hL_adm p (dvd_mul_right p q))
          (by rw [hfilter_len]; exact hL_adm q (dvd_mul_left q p))
      · have hv' : q * p = 2 * n + 1 := by rw [mul_comm]; exact hv
        exact exists_near1Factor_semiprime_lt hq hp hgt hv' (List.ofFn L) (by simp) hL_list_rng
          (by rw [hfilter_len, mul_comm]; exact hL_adm q (dvd_mul_left q p))
          (by rw [hfilter_len, mul_comm]; exact hL_adm p (dvd_mul_right p q))
    obtain ⟨μ, hμ_inv, hμ_holes, hμ_dbl⟩ := hex_μ
    obtain ⟨pairs, hinj, hdist⟩ := exists_pairs_of_near1Factor L hL_range μ hμ_inv hμ_holes hμ_dbl
    refine ⟨pairs, hinj, fun j => ?_⟩
    have hdist_j : zmodDist (2 * n + 1) (((pairs j).1.succ : ℕ) : ZMod (2 * n + 1))
        (((pairs j).2.succ : ℕ) : ZMod (2 * n + 1)) = L j := by
      rcases hdist j with h | h
      · exact zmodDist_eq_of_sub (hL_range j).2 (Or.inr (by linear_combination h))
      · exact zmodDist_eq_of_sub (hL_range j).2 (Or.inl (by linear_combination h))
    -- Convert `zmodDist (2 * n + 1)` to `min diff (p * q - diff)`:
    have ha_lt : (pairs j).1.succ.1 < 2 * n + 1 := by have := (pairs j).1.2; omega
    have hb_lt : (pairs j).2.succ.1 < 2 * n + 1 := by have := (pairs j).2.2; omega
    have hzd_eq : ∀ x y : ℕ, x < 2 * n + 1 → y < 2 * n + 1 →
        zmodDist (2 * n + 1) (x : ZMod (2 * n + 1)) (y : ZMod (2 * n + 1)) =
          min (if x ≤ y then y - x else x - y) (2 * n + 1 - if x ≤ y then y - x else x - y) := by
      intro x y hx hy
      have h1 : ∀ a b : ℕ, a ≤ b → b < 2 * n + 1 →
          ((b : ZMod (2 * n + 1)) - (a : ZMod (2 * n + 1))).val = b - a ∧
          ((a : ZMod (2 * n + 1)) - (b : ZMod (2 * n + 1))).val = if a = b then 0 else 2 * n + 1 - (b - a) := by
        intro a b hab hb'
        have hba : (b : ZMod (2 * n + 1)) - (a : ZMod (2 * n + 1)) = ((b - a : ℕ) : ZMod (2 * n + 1)) := by
          rw [Nat.cast_sub hab]
        constructor
        · rw [hba, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        · split_ifs with heq
          · subst heq; simp
          · have hab' : (a : ZMod (2 * n + 1)) - (b : ZMod (2 * n + 1)) =
                ((2 * n + 1 - (b - a) : ℕ) : ZMod (2 * n + 1)) := by
              have hcast : ((2 * n + 1 - (b - a) + (b - a) : ℕ) : ZMod (2 * n + 1)) = 0 := by
                rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
              rw [Nat.cast_add] at hcast
              linear_combination -hcast - hba
            rw [hab', ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      dsimp only [zmodDist]
      split_ifs with hxy
      · obtain ⟨hba, hab⟩ := h1 x y hxy hy
        rw [hba, hab]
        by_cases heq : x = y
        · subst heq; simp
        · simp only [heq, ↓reduceIte, min_comm]
      · obtain ⟨hxy', hyx'⟩ := h1 y x (by omega) hx
        rw [hxy', hyx']
        have hne : y ≠ x := by omega
        simp only [hne, ↓reduceIte]
    dsimp only
    rw [hv, ← hzd_eq _ _ ha_lt hb_lt]
    exact hdist_j

end BacherPrimePower
