import Common.Visits

/-! Endpoint and variation requirements on the replacement in Lemma 2. -/
noncomputable section
namespace SixSeven.Binding
open NBody Set MeasureTheory Filter
open scoped ENNReal Topology

structure Cutoff (G : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) G
  decreasing : Antitone G
  one : ∀ x ≤ (-0.9 : ℝ), G x = 1
  zero : ∀ x ≥ (-0.6 : ℝ), G x = 0

variable [Setting] {n r : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

def count (G : ℝ → ℝ) (v : ℝ) (q u : Config (Fin n)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, G (binding hm q u i j / v^2)

def endpoint (n : ℕ) (v : ℝ) := 1 / (v^2 * s n v)^3

/-- The replacement is a separate continuous function on each closed
ordinary piece. The last piece is allowed to be a singleton. -/
structure Replacement (G : ℝ → ℝ) (v stop err δ : ℝ) (q u : ℝ → Config (Fin n))
    (V : Fin r → Visit n) (B : Fin (r+1) → ℝ → ℝ) : Prop where
  continuous : ∀ i, ContinuousOn (B i) (Icc (left V i) (right V stop i))
  initial : B 0 0 = 0
  final : 1 ≤ B (Fin.last r) stop
  before : ∀ i, |B i.castSucc (V i).entry -
    count hm G v (q (V i).entry) (u (V i).entry)| ≤ err
  after : ∀ i, |B i.succ (V i).exit -
    count hm G v (q (V i).exit) (u (V i).exit)| ≤ err
  variation : (∑ i, eVariationOn (B i) (Icc (left V i) (right V stop i))) ≤
    ENNReal.ofReal δ

def Estimate (G : ℝ → ℝ) (M T C : ℝ) : Prop :=
  ∃ (K : ℝ) (δ : ℝ → ℝ) (bad : ℝ → Set (FullPhase (Fin n))),
    0 < K ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v →
      ∀ {r : ℕ} (V : Fin r → Visit n) (stop η : ℝ) (q u : ℝ → Config (Fin n)),
        (q 0, u 0) = z → Schedule hm v C η T stop q u V →
          ∃ B, Replacement hm G v stop (K * endpoint n v) (δ v) q u V B

omit [Setting] in
lemma variation_abs_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {l b : ι → ℝ}
    (h : ∀ i, l i ≤ b i) {δ : ℝ}
    (hv : (∑ i, eVariationOn (f i) (Icc (l i) (b i))) ≤ ENNReal.ofReal δ) :
    (∑ i, |f i (b i) - f i (l i)|) ≤ max δ 0 := by
    apply (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    refine le_trans ?_ (hv.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.dist_eq, ← edist_dist]
    exact eVariationOn.edist_le _ (right_mem_Icc.mpr (h i)) (left_mem_Icc.mpr (h i))


/-- Total increase split at every entry and exit. No division by the
number of visits, so the no-visit case is included. -/
theorem replacement_increase {G : ℝ → ℝ} {v stop err δ : ℝ}
    {q u : ℝ → Config (Fin n)} {V : Fin r → Visit n} {B : Fin (r+1) → ℝ → ℝ}
    (ho : ∀ i, left V i ≤ right V stop i)
    (hr : Replacement hm G v stop err δ q u V B) :
    1 ≤ max δ 0 + (∑ i, (count hm G v (q (V i).exit) (u (V i).exit) -
      count hm G v (q (V i).entry) (u (V i).entry))) + r * (2 * err) := by
  let f := fun t => count hm G v (q t) (u t)
  have hv : (∑ i, (B i (right V stop i) - B i (left V i))) ≤ max δ 0 :=
    (Finset.sum_le_sum fun _ _ => le_abs_self _).trans (variation_abs_sum ho hr.variation)
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ
      (fun i => B i (left V i))] at hv
  simp only [right, left, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero,
    Fin.cons_succ, hr.initial] at hv
  have hg : (∑ i : Fin r, (B i.succ (V i).exit - B i.castSucc (V i).entry)) ≤
      ∑ i, (f (V i).exit - f (V i).entry + 2 * err) := by
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [f]
    linarith [(abs_le.mp (hr.before i)).1, (abs_le.mp (hr.after i)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hg
  dsimp only [f] at hg
  linarith [hr.final]

end SixSeven.Binding
