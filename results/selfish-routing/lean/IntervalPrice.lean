import FiveEdits

/-! A screened price bound on one interval. The first payment uses a mean
allowance, whereas all negative differences use the uniform allowance. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset Function TripleLaw
open scoped Classical

variable {g : Grid} {D Z n : ℕ} {s : Params} {P : Fin g.m → Law ℕ}
  {e : ℕ → Fin g.m} {Y : Prices g.m}

theorem Table.estimate (d : Table s P e D n Z) (ht : Tests g Y)
    {small light : (Fin g.m → ℕ) → Prop} {w : ℕ} (hw : 0 < w)
    (low : ∀ x, light x → ∀ j < n, s.p (x (e j)) ≤ s.U / 2)
    (win : ∀ x, light x → ∀ a, a + w ≤ n → CutProd.Q (s.r ∘ x ∘ e) a (a+w) ≤ 1 / 2)
    (hm : s.ν ≤ s.τ / (s.ξ / 2)) {W p B : ℝ} (hW : 0 ≤ W)
    (hf : Five s P Y D Z small W)
    (H : (Fin g.m → ℕ) → ℝ) (hn : ∀ x, (prod P).live x → 0 ≤ H x)
    (h : ∀ x, (prod P).live x → enlarge P D 3 small x → ∀ l ≤ Z,
      s.budget Y D (WalkBudget.z g.s l) (H x) x)
    (h' : ∀ x, (prod P).live x → enlarge P D 3 small x →
      ∀ i < n, s.Paid (x (e i)) → ∀ l < Z,
        s.budget Y D (WalkBudget.z g.s l) (H x) (update x (e i) (x (e i) + 1)))
    (hb : (prod P).avg H ≤ B)
    (hmax : ∀ x, (prod P).live x → enlarge P D 3 small x → H x ≤ W)
    (hp : (prod P).chance (fun x => ¬light x) ≤ p) :
    d.law.avg (fun l => (prod P).avg (fun x =>
      Law.flag (small x) * s.prices Y e n x (s.row D (WalkBudget.z g.s l) x))) ≤
      12*g.s*(s.mainRate w*B + s.rareRate n*p*W) +
        (s.mainRate w + 2*s.rareRate n)*(((n : ℝ) + n^2)*s.charge W) := by
  refine Law.rate_mean (prod P) d.law (enlarge P D 3 small) light _
    (s.initial Y e D n) (s.losses Y e D n) H (s.mainRate_nn w) (s.rareRate_nn n)
    (mul_nonneg (by norm_num) g.pos.le) hW ?_ ?_ ?_ hn hb hmax hp
  · intro l hl
    have hlt : l < Z := mem_range.mp hl
    refine ((d.slice hlt.le).sum ht (d.slack small) low).trans ?_
    apply (prod P).mono
    intro x _
    exact mul_le_mul_of_nonneg_left (s.total_cost (x ∘ e)
      (s.payments Y e D (WalkBudget.z g.s l) x) (light x) hw (win x)) (Law.nn _)
  · exact fun x hx he => d.initial ht x (hn x hx) (h x hx he) (h' x hx he)
  · exact fun _ hl => d.losses ht hm hW hf (mem_range.mp hl)

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.Table.estimate
