import Draw

/-! Count skipped sites separately at every block size. -/
namespace Traffic.V2.Margins
noncomputable section
open Finset Law
open scoped Classical

variable {m D k B M q : ℕ}

def block (D k i : ℕ) : ℕ := (i - D) / k
def slot (D k i : ℕ) : ℕ := (i - D) % k
def endSlot (D k i : ℕ) : ℕ := k - 1 - slot D k i

/-- Zero based positions. A retained site has a predecessor with M
sites before it and at least M + q sites after the retained site. -/
def skip (D k M q : ℕ) (i : Fin m) : Prop :=
  i.val < D ∨ slot D k i.val < M + 1 ∨ endSlot D k i.val < M + q

def code (D k M : ℕ) (i : Fin m) : ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)) :=
  if i.val < D then .inl i.val else
  if slot D k i.val < M + 1 then .inr (.inl (block D k i.val,slot D k i.val))
  else .inr (.inr (block D k i.val,endSlot D k i.val))

lemma inj (hk : 0 < k) : Function.Injective (code (m := m) D k M) := by
  intro i j he
  apply Fin.ext
  have hi : k * block D k i.val + slot D k i.val = i.val - D := Nat.div_add_mod _ _
  have hj : k * block D k j.val + slot D k j.val = j.val - D := Nat.div_add_mod _ _
  have u : slot D k i.val < k := Nat.mod_lt _ hk
  have v : slot D k j.val < k := Nat.mod_lt _ hk
  unfold code at he
  split_ifs at he <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, endSlot,
    reduceCtorEq] at he
  all_goals
    first
    | exact he
    | contradiction
    | rw [he.1] at hi; omega

lemma count (hk : 0 < k) (hm : m = D + B * k) :
    (univ.filter (skip (m := m) D k M q)).card ≤ D + B * (M + 1 + (M + q)) := by
  let A := (range D).disjSum
    (((range B) ×ˢ (range (M + 1))).disjSum ((range B) ×ˢ (range (M + q))))
  have h : Set.MapsTo (code (m := m) D k M) ↑(univ.filter (skip (m := m) D k M q)) ↑A := by
    intro i hi
    have hb : block D k i.val < B ∨ i.val < D := by
      rw [block, Nat.div_lt_iff_lt_mul hk]
      omega
    have hs := (mem_filter.mp hi).2
    simp only [mem_coe, A, code]
    split_ifs with h₀ h₁
    · exact inl_mem_disjSum.mpr (mem_range.mpr h₀)
    · exact inr_mem_disjSum.mpr (inl_mem_disjSum.mpr
        (mem_product.mpr ⟨mem_range.mpr (hb.resolve_right h₀),mem_range.mpr h₁⟩))
    · exact inr_mem_disjSum.mpr (inr_mem_disjSum.mpr
        (mem_product.mpr ⟨mem_range.mpr (hb.resolve_right h₀),
          mem_range.mpr ((hs.resolve_left h₀).resolve_left h₁)⟩))
  simpa only [A, card_disjSum, card_product, card_range, Nat.mul_add B (M + 1) (M + q)]
    using card_le_card_of_injOn _ h (inj hk).injOn

theorem missed (hk : 0 < k) (hm : m = D + B * k) :
    ∑ i : Fin m, flag (skip D k M q i) ≤ (D : ℝ) + B * (M + 1 + (M + (q : ℝ))) := by
  have hh : ∑ i : Fin m, flag (skip D k M q i) =
      ((univ.filter (skip (m := m) D k M q)).card : ℝ) := by
    simp [flag]
  rw [hh]
  exact_mod_cast count hk hm

end
end Traffic.V2.Margins

#print axioms Traffic.V2.Margins.missed

namespace Traffic.V2.Margins
open Law
variable {m D k B M : ℕ}

theorem fraction (hk : 0 < k) (hm : m = D + B * k) {ρ r η : ℝ}
    (hd : (D : ℝ) ≤ ρ * m) (hr : 2 * (M : ℝ) + 2 ≤ r * k)
    (hr0 : 0 ≤ r) (hη : 0 ≤ η) :
    ∑ i : Fin m, flag (skip D k M ⌈η * k⌉₊ i) ≤ (ρ + r + η) * m := by
  have hc := Nat.ceil_lt_add_one (mul_nonneg hη (Nat.cast_nonneg k))
  refine (missed hk hm).trans ?_
  have hs : (M : ℝ) + 1 + (M + (⌈η * k⌉₊ : ℝ)) ≤ (r + η) * k := by
    linarith
  have hb : (B : ℝ) * k ≤ m := by exact_mod_cast show B * k ≤ m by omega
  have h₁ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg B)
  have h₂ := mul_le_mul_of_nonneg_left hb (add_nonneg hr0 hη)
  linarith only [hd,h₁,h₂]

end Traffic.V2.Margins

#print axioms Traffic.V2.Margins.fraction
