import ExponentialEdges
import PolynomialRuns

namespace MorphicWordCost

universe u

theorem exponentialCover {A : Type u} [Finite A] (σ : Substitution A) (a : A)
    (x : InfiniteWord A) (hσ : Nonerasing σ) (hx : Generates σ a x)
    (ha : ¬ PolynomiallyBounded σ a) : HasSubpowerCover x := by
  obtain ⟨D₁, K₁, hnil, hD₁, hboundary⟩ := polynomial_boundary_cover hσ
  obtain ⟨D₂, K₂, _, hD₂, hmiddle⟩ := polynomial_middle_cover hσ
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun b : A => (σ b).length)
  let S : Dictionary A := Set.range (fun b : A => [b])
  let D : Dictionary A := (D₁ ∪ D₂) ∪ (longEdges σ ∪ S)
  let K := max K₁ K₂
  have h₁ : D₁ ⊆ D := fun _ hw => Or.inl (Or.inl hw)
  have h₂ : D₂ ⊆ D := fun _ hw => Or.inl (Or.inr hw)
  have hlong : longEdges σ ⊆ D := fun _ hw => Or.inr (Or.inl hw)
  have hS : S.Finite := Set.finite_range _
  apply subpowerCover_of_polynomial_runs hx ha (polynomial_closed σ) D K (max 2 B)
    (le_max_left _ _) (fun b _ => (hB (Set.mem_range_self b)).trans (le_max_right _ _))
    (h₁ hnil) (fun b => Or.inr (Or.inr ⟨b, rfl⟩))
  · intro ε hε
    exact (hD₁ ε hε).union (hD₂ ε hε) |>.union
      ((longEdges_growth hσ hx hε).union (HasGrowth.of_finite hS hε.le))
  · intro t a run ha hp hr v hv
    have hk : K₁ ≤ 2 * K := (le_max_left K₁ K₂).trans (by omega)
    exact ((hboundary ha hp hr v hv).mono hk).mono_dict h₁
  · intro s c b d middle _ _ _ hp hi v hv
    have hm : middle <:+: b :: middle ++ [d] := ⟨[b], [d], rfl⟩
    exact ((hmiddle (hm.trans hi) hp v hv).mono (le_max_right K₁ K₂)).mono_dict h₂
  · intro t a before b after w _ _ hb hw hlen
    exact hlong ⟨t, a, b, hb, hlen, Or.inl hw⟩
  · intro t a before b after w _ _ hb hw hlen
    exact hlong ⟨t, a, b, hb, hlen, Or.inr hw⟩

/-- One dictionary works for all positive exponents for each morphic word. -/
theorem morphicSubpowerCover : MorphicSubpowerCover.{u} :=
  subpowerCover_of_inputs ⟨normalize_morphic, polynomialCover, exponentialCover⟩

/-- Every morphic infinite word over a finite alphabet has cost zero. -/
theorem morphicWordCostZero : MorphicCostZero.{u} :=
  morphicCostZero_of_subpowerCover morphicSubpowerCover

theorem cost_eq_zero_of_isMorphic {A : Type u} [Finite A] {x : InfiniteWord A}
    (hx : IsMorphic x) : cost x = 0 :=
  morphicWordCostZero x hx

end MorphicWordCost
