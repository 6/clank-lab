import LossAvg
import PaidMass

/-! Resampling levels of single sites preserves the prefix. Their
payments are the increments along the two coordinate lines. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Function Curl

variable {g : Grid} {Y : Prices g.m} (s : Params)
  {D : ℕ} {z W : ℝ} {i j : Fin g.m} {I J : Law ℕ}

def budget (Y : Prices g.m) (D : ℕ) (z W : ℝ) (x : Fin g.m → ℕ) :=
  g.has (s.row D z x) ∧ WalkBudget.Weighted Y W (s.row D z x)

theorem at_update (x : Fin g.m → ℕ) (hi : D ≤ i.val) (a : ℕ) :
    s.row D z (update x i a) i = s.p a := by
  rw [s.row_update x hi, update_self]

theorem up_update (x : Fin g.m → ℕ) (hi : D ≤ i.val) (a : ℕ) :
    s.row D z (update x i (a+1)) = s.row D z (update x i a) + bump i s.τ := by
  rw [s.row_update x hi, s.row_update x hi, s.succ]
  funext u
  by_cases hu : u = i
  · subst u; simp [bump]
  · simp [bump, hu, update_of_ne]

def charge (W : ℝ) := s.density * s.τ^2 * (4 * W) / (s.ξ / 2)

theorem charge_nn (hW : 0 ≤ W) : 0 ≤ s.charge W := by
  have := s.density_nn
  have := s.hx
  unfold charge
  positivity

variable {s}

theorem single_loss (ht : Tests g Y) (hmesh : s.ν ≤ s.τ / (s.ξ / 2))
    (hI : Box s I) (hi : D ≤ i.val) (hW : 0 ≤ W) (x : Fin g.m → ℕ)
    (hb : ∀ a, 1 ≤ a → a ≤ s.L → s.budget Y D z W (update x i a)) :
    I.avg (fun a => Law.flag (s.Paid (update x i a i)) *
      max 0 (-T Y (s.row D z (update x i a)) i s.τ)) ≤ s.charge W := by
  simp only [update_self]
  refine (LossAvg.weighted_last (i := i) (x := fun a => s.row D z (update x i a))
    (P := W) ht hI s.density_nn (hI.toCell.paid_mass hmesh) ?_ ?_).trans ?_
  · intro a ha h
    exact ⟨(hb a ha h).1, s.at_update x hi a, (hb a ha h).2⟩
  · exact fun a _ _ => s.up_update x hi a
  · have := s.density_nn
    have := s.hx
    unfold charge
    gcongr
    norm_num

theorem pair_loss (ht : Tests g Y) (hmesh : s.ν ≤ s.τ / (s.ξ / 2))
    (hI : Box s I) (hJ : Box s J) (hi : D ≤ i.val) (hij : i < j) (x : Fin g.m → ℕ)
    (hb : ∀ a, 1 ≤ a → a ≤ s.L → ∀ b, 1 ≤ b → b ≤ s.L →
      s.budget Y D z W (update (update x i a) j b)) :
    I.avg (fun a => J.avg fun b =>
      Law.flag (s.Paid (update (update x i a) j b i) ∧ s.Paid (update (update x i a) j b j)) *
      max 0 (-A Y (s.row D z (update (update x i a) j b)) i j s.τ)) ≤ s.charge W := by
  simp only [update_self, update_of_ne hij.ne]
  have hj := hi.trans (Fin.le_def.mp hij.le)
  refine LossAvg.weighted_pair (x := fun a b => s.row D z (update (update x i a) j b))
    (P := W) ht hI hJ s.density_nn (hI.toCell.paid_mass hmesh)
    (hJ.toCell.paid_mass hmesh) hij ?_ ?_ ?_
  · intro a ha h b hb' k
    obtain ⟨hg,hw⟩ := hb a ha h b hb' k
    refine ⟨hg, ?_, s.at_update _ hj b, hw⟩
    rw [s.row_update _ hj, update_of_ne hij.ne, s.at_update _ hi]
  · intro a _ _ b _ _
    rw [update_comm hij.ne, update_comm hij.ne, s.up_update _ hi]
  · exact fun a _ _ b _ _ => s.up_update _ hj b

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.single_loss
#print axioms Traffic.V2.LevelWeights.Params.pair_loss
