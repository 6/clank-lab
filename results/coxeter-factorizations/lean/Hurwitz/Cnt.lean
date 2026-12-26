import Hurwitz.Bez

/-! Counting exponents of bounded weighted degree. -/

namespace Bez

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Exponents of weighted degree at most `m`. -/
def Ex (w : ι → ℕ) (m : ℕ) : Type _ := {α : ι →₀ ℕ // wt w α ≤ m}

lemma le_wt {w : ι → ℕ} (hw : ∀ i, 0 < w i) (α : ι →₀ ℕ) (i : ι) : α i ≤ wt w α :=
  (Nat.le_mul_of_pos_left _ (hw i)).trans
    (Finset.single_le_sum (f := fun i => w i * α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- An exponent is determined by its values, which are at most `m`. -/
def Ex.toFun {w : ι → ℕ} (hw : ∀ i, 0 < w i) {m : ℕ} (α : Ex w m) : ι → Fin (m + 1) := fun i =>
  ⟨α.1 i, Nat.lt_succ_of_le ((le_wt hw α.1 i).trans α.2)⟩

lemma Ex.toFun_inj {w : ι → ℕ} (hw : ∀ i, 0 < w i) {m : ℕ} :
    Function.Injective (Ex.toFun hw (m := m)) := fun α β h =>
  Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

lemma Ex.finite {w : ι → ℕ} (hw : ∀ i, 0 < w i) (m : ℕ) : Finite (Ex w m) :=
  Finite.of_injective _ (Ex.toFun_inj hw)

lemma card_le_pow (m : ℕ) : Nat.card (Ex (1 : ι → ℕ) m) ≤ (m + 1) ^ Fintype.card ι := by
  have h := Nat.card_le_card_of_injective _ (Ex.toFun_inj (w := (1 : ι → ℕ)) (fun _ => one_pos) (m := m))
  rwa [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := ι)] at h

lemma card_pos (m : ℕ) : 0 < Nat.card (Ex (1 : ι → ℕ) m) := by
  have := Ex.finite (w := (1 : ι → ℕ)) (fun _ => one_pos) m
  have : Nonempty (Ex (1 : ι → ℕ) m) := ⟨⟨0, by simp [wt]⟩⟩
  exact Nat.card_pos

lemma card_congr (e : ι ≃ κ) (m : ℕ) :
    Nat.card (Ex (1 : ι → ℕ) m) = Nat.card (Ex (1 : κ → ℕ) m) := by
  refine Nat.card_congr ((Finsupp.domCongr e).toEquiv.subtypeEquiv fun α => ?_)
  have : wt (1 : κ → ℕ) (Finsupp.domCongr e α) = wt (1 : ι → ℕ) α := by
    simp only [wt, Pi.one_apply, one_mul]
    exact (Fintype.sum_equiv e _ _ fun i => by simp).symm
  change _ ↔ wt (1 : κ → ℕ) (Finsupp.domCongr e α) ≤ m
  rw [this]

variable {D : ι → ℕ} (hD : ∀ i, 0 < D i)
include hD

lemma card_upper (m : ℕ) : Nat.card (Ex (1 : ι → ℕ) m) ≤ (∏ i, D i) * Nat.card (Ex D m) := by
  classical
  have := Ex.finite hD m
  have h1 : (∏ i, D i) * Nat.card (Ex D m) = Nat.card ((∀ i, Fin (D i)) × Ex D m) := by
    rw [Nat.card_prod, Nat.card_pi]; simp
  rw [h1]
  let φ : Ex (1 : ι → ℕ) m → (∀ i, Fin (D i)) × Ex D m := fun α =>
    (fun i => ⟨α.1 i % D i, Nat.mod_lt _ (hD i)⟩,
      ⟨Finsupp.equivFunOnFinite.symm fun i => α.1 i / D i, by
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) α.2
        simpa using Nat.mul_div_le (α.1 i) (D i)⟩)
  refine Nat.card_le_card_of_injective φ fun α β h => Subtype.ext (Finsupp.ext fun i => ?_)
  have h2 : α.1 i % D i = β.1 i % D i := congrArg Fin.val (congrFun (congrArg Prod.fst h) i)
  have h3 : α.1 i / D i = β.1 i / D i := by
    have := congrArg (fun p : (∀ i, Fin (D i)) × Ex D m => p.2.1 i) h
    simpa [φ] using this
  rw [← Nat.div_add_mod (α.1 i) (D i), h2, h3, Nat.div_add_mod]

lemma card_lower (m : ℕ) :
    (∏ i, D i) * Nat.card (Ex D m) ≤ Nat.card (Ex (1 : ι → ℕ) (m + ∑ i, D i)) := by
  classical
  have := Ex.finite (w := (1 : ι → ℕ)) (fun _ => one_pos) (m + ∑ i, D i)
  have h1 : (∏ i, D i) * Nat.card (Ex D m) = Nat.card ((∀ i, Fin (D i)) × Ex D m) := by
    rw [Nat.card_prod, Nat.card_pi]; simp
  rw [h1]
  let φ : (∀ i, Fin (D i)) × Ex D m → Ex (1 : ι → ℕ) (m + ∑ i, D i) := fun p =>
    ⟨Finsupp.equivFunOnFinite.symm fun i => D i * p.2.1 i + p.1 i, by
      have h := p.2.2
      simp only [wt, Pi.one_apply, one_mul, Finsupp.equivFunOnFinite_symm_apply_apply,
        Finset.sum_add_distrib]
      exact Nat.add_le_add h (Finset.sum_le_sum fun i _ => (p.1 i).2.le)⟩
  refine Nat.card_le_card_of_injective φ fun p q h => ?_
  have h2 : ∀ i, D i * p.2.1 i + p.1 i = D i * q.2.1 i + q.1 i := fun i => by
    have := congrArg (fun α : Ex (1 : ι → ℕ) (m + ∑ i, D i) => α.1 i) h
    simpa [φ] using this
  have h3 : ∀ i, (p.1 i : ℕ) = q.1 i := fun i => by
    have := congrArg (· % D i) (h2 i)
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (p.1 i).2, Nat.mod_eq_of_lt (q.1 i).2] using this
  refine Prod.ext (funext fun i => Fin.ext (h3 i)) (Subtype.ext (Finsupp.ext fun i => ?_))
  have := h2 i
  rw [h3 i] at this
  exact Nat.eq_of_mul_eq_mul_left (hD i) (Nat.add_right_cancel this)

omit hD in
/-- Polynomial growth leaves no room for a factor above 1. -/
lemma le_of_growth {p q c : ℕ}
    (h : ∀ m, p * Nat.card (Ex (1 : ι → ℕ) m) ≤ q * Nat.card (Ex (1 : ι → ℕ) (m + c))) : p ≤ q := by
  by_contra hlt
  push Not at hlt
  set N : ℕ → ℕ := fun m => Nat.card (Ex (1 : ι → ℕ) m) with hN
  have h1 : ∀ k, p ^ k ≤ q ^ k * N (k * c) := by
    intro k
    induction k with
    | zero => simpa using Nat.succ_le_of_lt (card_pos (ι := ι) (0 * c))
    | succ k ih =>
      calc p ^ (k + 1) = p * p ^ k := by ring
        _ ≤ p * (q ^ k * N (k * c)) := Nat.mul_le_mul_left _ ih
        _ = q ^ k * (p * N (k * c)) := by ring
        _ ≤ q ^ k * (q * N (k * c + c)) := Nat.mul_le_mul_left _ (h _)
        _ = q ^ (k + 1) * N ((k + 1) * c) := by rw [show (k + 1) * c = k * c + c by ring]; ring
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · have := h 0
      rw [h0, zero_mul] at this
      have h2 := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le q) hlt) (card_pos (ι := ι) 0)
      omega
    · exact h0
  set r : ℝ := p / q with hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr1 : 1 < r := by rw [hr, one_lt_div hq']; exact_mod_cast hlt
  set d := Fintype.card ι
  have h2 : ∀ k : ℕ, 1 ≤ k → r ^ k ≤ ((c + 1 : ℝ) ^ d) * (k : ℝ) ^ d := by
    intro k hk
    have h3 : (p : ℝ) ^ k ≤ q ^ k * ((k * c + 1 : ℕ) : ℝ) ^ d := by
      exact_mod_cast (h1 k).trans (Nat.mul_le_mul_left _ (card_le_pow _))
    rw [hr, div_pow, div_le_iff₀ (by positivity), ← mul_pow]
    refine h3.trans ?_
    rw [mul_comm]
    gcongr
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h4 := tendsto_pow_const_div_const_pow_of_one_lt d hr1
  have h5 : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ d / r ^ k < 1 / (c + 1 : ℝ) ^ d :=
    h4.eventually_lt_const (by positivity)
  obtain ⟨k, h6, h7⟩ := (h5.and (Filter.eventually_ge_atTop 1)).exists
  have h8 := h2 k h7
  have hrk : 0 < r ^ k := by positivity
  rw [div_lt_div_iff₀ hrk (by positivity), one_mul] at h6
  nlinarith

end Bez
