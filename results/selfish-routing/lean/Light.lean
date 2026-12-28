import IntervalPrice
import WindowFail

/-! Two ways for the typical payment rate to fail. Count all high levels,
then use independence in a short window for the remaining rows. -/
namespace Traffic.V2
noncomputable section
open Finset TripleLaw
open scoped Classical

theorem TripleLaw.marginal {ι α : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Law α) (i : ι) (p : α → Prop) :
    (prod P).chance (fun x => p (x i)) = (P i).chance p := by
  unfold Law.chance
  rw [refresh P i]
  simp

namespace LevelWeights.Params

variable {g : Grid} {s : Params} {D Z n w : ℕ} {P : Fin g.m → Law ℕ}
  {e : ℕ → Fin g.m}

def light (s : Params) (e : ℕ → Fin g.m) (n w : ℕ) (x : Fin g.m → ℕ) :=
  (∀ i < n, s.p (x (e i)) ≤ s.U / 2) ∧
  ∀ a, a + w ≤ n → CutProd.Q (s.r ∘ x ∘ e) a (a+w) ≤ 1 / 2

def exceptional (n w : ℕ) (u α : ℝ) :=
  (n : ℝ) * u + (n : ℝ) * (2 ^ w * α ^ ((w+1)/2))

theorem Table.chance (d : Table s P e D n Z) {u v α : ℝ}
    (hu : ∀ i < n, (P (e i)).chance (fun z => s.U / 2 < s.p z) ≤ u)
    (hv : 0 < v) (hξ : 2 * s.ξ ≤ v) (hw : 0 < w)
    (hpow : (1 - min 1 (v / (2 * s.c))) ^ (w / 2) ≤ 1 / 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hp : ∀ i < n, (P (e i)).chance (fun z => s.p z < v) ≤ α) :
    (prod P).chance (fun x => ¬ s.light e n w x) ≤ exceptional n w u α := by
  have inj : Set.InjOn e (Set.Iio n) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((d.sorted i j h hj).ne he).elim
    · exact h
    · exact ((d.sorted j i h hi).ne he.symm).elim
  let tall (i : ℕ) (x : Fin g.m → ℕ) := s.U / 2 < s.p (x (e i))
  refine le_trans ?_ (((prod P).either (fun x => ∃ i ∈ range n, tall i x)
    (WindowFail.bad s e n w)).trans (add_le_add ?_
      (WindowFail.chance_bad P inj hv hξ hw hpow hα hα1 hp)))
  · apply Law.sub
    intro x _ hx
    by_cases h : ∀ i < n, s.p (x (e i)) ≤ s.U / 2
    · right
      refine ⟨h, ?_⟩
      by_contra he
      exact hx ⟨h, fun a ha => le_of_not_gt fun hn => he ⟨a,ha,hn⟩⟩
    · left
      push Not at h
      obtain ⟨i,hi,ht⟩ := h
      exact ⟨i,mem_range.mpr hi,ht⟩
  · refine ((prod P).union (range n) tall).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, u := by
        refine sum_le_sum fun i hi => ?_
        exact (TripleLaw.marginal P (e i) (fun z => s.U / 2 < s.p z)).trans_le
          (hu i (mem_range.mp hi))
      _ = _ := by simp

end LevelWeights.Params
end
end Traffic.V2

#print axioms Traffic.V2.LevelWeights.Params.Table.chance
