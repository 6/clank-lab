import CutSum
import CutCost

/-! A common cut budget for both losses of an eligible triple. -/
namespace Traffic.V2.PayCuts
noncomputable section
open Finset Traffic.CutCost Traffic.CutProd Traffic.CutSum

variable {n w : ℕ} {R : ℕ → ℝ} {M O : ℝ}

/-- The eligibility test applies to the entire payment. -/
abbrev charge (n : ℕ) (E : Finset ℕ) (T R : ℕ → ℝ) (M O : ℝ) : ℝ :=
  triples n fun a b c =>
    if a ∈ E ∧ b ∈ E ∧ c ∈ E then
      outerR R M O a b c * max 0 (T a - T b) +
      outerL R M O a b c * max 0 (T b - T c)
    else 0

private def mask (E : Finset ℕ) (F : Coeff) : Coeff :=
  fun a b c => if a ∈ E ∧ b ∈ E ∧ c ∈ E then F a b c else 0

private theorem masked (E : Finset ℕ) (F : Coeff) (a b c : ℕ) (h : 0 ≤ F a b c) :
    0 ≤ mask E F a b c ∧ mask E F a b c ≤ F a b c ∧
      (0 < mask E F a b c → a ∈ E ∧ b ∈ E ∧ c ∈ E) := by
  by_cases m : a ∈ E ∧ b ∈ E ∧ c ∈ E <;> simp [mask, m, h]

variable (E : Finset ℕ) (T : ℕ → ℝ)
variable (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) (hw : 0 < w)
  (win : ∀ a, a + w ≤ n → Q R a (a+w) ≤ 1 / 2)
  (hm : 0 ≤ M) (ho : 0 ≤ O)

include hR hw win hm ho in
theorem bound_first :
    charge n E T R M O ≤
      (2*M + 4*O*w) * (first E T + ∑ i ∈ E, loss E T i) := by
  have nn (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < n) :
      0 ≤ outerR R M O a b c ∧ 0 ≤ outerL R M O a b c := by
    have ha := (hR a (hab.trans (hbc.trans hc))).1
    have hb := (hR b (hbc.trans hc)).1
    have hc' := (hR c hc).1
    have hq := Q_nonneg hR (i := a+1) (hbc.trans hc).le
    have hq' := Q_nonneg hR (i := b+1) hc.le
    unfold outerR outerL
    constructor <;> positivity
  let F := outerR R M O
  let G := outerL R M O
  have fr a b c hab hbc hc := masked E F a b c (nn a b c hab hbc hc).1
  have gl a b c hab hbc hc := masked E G a b c (nn a b c hab hbc hc).2
  refine le_trans ?_ (CutSum.pay (n := n) (mask E F) (mask E G) E T (by positivity)
    (fun a b c hab hbc hc => ?_) (fun a b c hab hbc hc => ?_) (fun k hk => ?_))
  · refine le_triples _ _ fun a b c _ _ _ => ?_
    by_cases h : a ∈ E ∧ b ∈ E ∧ c ∈ E <;> simp [mask, h, F, G]
  · obtain ⟨hp, _, hs⟩ := fr a b c hab hbc hc
    exact ⟨hp, fun h => ⟨(hs h).1, (hs h).2.1⟩⟩
  · obtain ⟨hp, _, hs⟩ := gl a b c hab hbc hc
    exact ⟨hp, fun h => (hs h).2⟩
  · exact coefficients _ _ hR hw win hm ho
      (fun a b c hab hbc hc => (fr a b c hab hbc hc).2.1)
      (fun a b c hab hbc hc => (gl a b c hab hbc hc).2.1) hk

end
end Traffic.V2.PayCuts

#print axioms Traffic.V2.PayCuts.bound_first
