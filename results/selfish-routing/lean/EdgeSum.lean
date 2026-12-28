import StampOwn

/-! With the site fixed, a level just before a step and a stamp
identify the level after that step and the unique offset that pays.
Discard nonpositive payments before mapping the sum. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Function DyadLaw
open scoped Classical
variable {d : Data} (a : Scale d) (w : DyadLaw.Sample) (i : Fin d.g.m)
local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w

theorem Scale.edge_sum (Z : Finset ℤ) (F : ℕ → ℕ → ℝ) (G : ℤ → ℕ → ℝ)
    (hg : ∀ z ∈ Z, ∀ q, 1 ≤ q → q ≤ d.C.L → 0 ≤ G z q)
    (hf : ∀ l ∈ Icc 2 d.C.L, ∀ u ∈ d.P.S, 0 < F l u →
      let z := d.keyAt (V) (i,l) u
      z ∈ Z ∧ d.P.μ u * F l u ≤ ((a.frozen (N) (V) i z).law a i).μ (l-1) * G z (l-1)) :
    (∑ l ∈ Icc 2 d.C.L, d.P.avg (F l)) ≤ ∑ z ∈ Z, ((a.frozen (N) (V) i z).law a i).avg (G z) := by
  let S := Icc 2 d.C.L ×ˢ d.P.S
  let T := Z ×ˢ range (d.C.L+1)
  let X (p : ℕ × ℕ) := d.P.μ p.2 * F p.1 p.2
  let Y (p : ℤ × ℕ) := ((a.frozen (N) (V) i p.1).law a i).μ p.2 * G p.1 p.2
  let A := S.filter fun p => 0 < F p.1 p.2
  let e (p : ℕ × ℕ) := (d.keyAt (V) (i,p.1) p.2,p.1-1)
  have ha (p : ℕ × ℕ) (hp : p ∈ A) : (e p).1 ∈ Z ∧ X p ≤ Y (e p) := by
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_product.mp hp
    exact hf _ hl _ hu h
  have hl (p : ℕ × ℕ) (hp : p ∈ A) : 2 ≤ p.1 ∧ p.1 ≤ d.C.L :=
    mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
  calc
    _ = ∑ p ∈ S, X p := by rw [show S = _ ×ˢ _ from rfl,sum_product]; rfl
    _ ≤ ∑ p ∈ A, X p := by
      rw [show A = S.filter _ from rfl,sum_filter]
      apply sum_le_sum
      intro p hp
      split
      · exact le_rfl
      next hn =>
        exact mul_nonpos_of_nonneg_of_nonpos
          (d.P.prob _ (mem_product.mp hp).2) (le_of_not_gt hn)
    _ ≤ ∑ p ∈ T, Y p := by
      refine sum_le_sum_of_injOn e ?_ ?_ (fun p hp => (ha p hp).2) ?_
      · intro p hp q hq he
        obtain ⟨hz,hu⟩ := Prod.mk.inj he
        have heq : p.1 = q.1 := by have := hl p hp; have := hl q hq; omega
        apply Prod.ext heq
        unfold keyAt at hz
        rw [heq] at hz
        omega
      · intro p hp
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
        refine mem_product.mpr ⟨(ha b hb).1,mem_range.mpr ?_⟩
        change b.1-1 < d.C.L+1
        have := hl b hb
        omega
      · intro p hp _
        obtain ⟨hz,hq⟩ := mem_product.mp hp
        by_cases h : p.2 = 0
        · unfold Y
          rw [h]
          change 0 ≤ LawCell.μ a.params d.clip ((a.frozen (N) (V) i p.1).level i) 0 * _
          rw [LawCell.μ_zero a.params d.clip _ ((a.frozen (N) (V) i p.1).bounds i),zero_mul]
        exact mul_nonneg (((a.frozen (N) (V) i p.1).law a i).prob _ hq)
          (hg _ hz p.2 (by omega) (Nat.le_of_lt_succ (mem_range.mp hq)))
    _ = _ := by rw [show T = _ ×ˢ _ from rfl,sum_product]; rfl

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.edge_sum
