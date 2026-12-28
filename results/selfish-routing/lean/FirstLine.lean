import LevelRow
import FirstAvg

/-! Uniform control of the prefix lines for the signed part of
the payment. The same allowance must work after any one eligible bump. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset Function TripleLaw
variable {g : Grid} {D Z n : ℕ} {s : Params} {P : Fin g.m → Law ℕ} {e : ℕ → Fin g.m}
  {Y : Prices g.m}

def initial (s : Params) (Y : Prices g.m) (e : ℕ → Fin g.m) (D n l : ℕ)
    (x : Fin g.m → ℕ) :=
  CutCost.first (s.eligible (x ∘ e) n) (s.payments Y e D (WalkBudget.z g.s l) x)

def losses (s : Params) (Y : Prices g.m) (e : ℕ → Fin g.m) (D n l : ℕ)
    (x : Fin g.m → ℕ) :=
  ∑ j ∈ s.eligible (x ∘ e) n,
    CutCost.loss (s.eligible (x ∘ e) n) (s.payments Y e D (WalkBudget.z g.s l) x) j

def Table.law (d : Table s P e D n Z) :=
  Law.uniform (range Z) (FirstAvg.range_nonempty d.span)

theorem line_step (x : Fin g.m → ℕ) {i : Fin g.m} (hi : D ≤ i.val)
    (z : ℝ) : s.row D z (update x i (x i + 1)) =
      WalkBudget.bump i s.τ (s.row D z x) := by
  rw [s.up_update _ hi, update_eq_self]
  rfl

theorem Table.initial (d : Table s P e D n Z) (ht : Tests g Y)
    (x : Fin g.m → ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ l ≤ Z, s.budget Y D (WalkBudget.z g.s l) W x)
    (hb' : ∀ i < n, s.Paid (x (e i)) → ∀ l < Z, s.budget Y D (WalkBudget.z g.s l)
      W (update x (e i) (x (e i) + 1))) :
    d.law.avg (fun l => s.initial Y e D n l x) ≤ 12 * g.s * W := by
  let E := s.eligible (x ∘ e) n
  let u := s.p ∘ x
  have he : ∀ i ∈ E, D ≤ (e i).val := fun i hi => d.start i ((s.mem_eligible _).mp hi).1
  have hbump : ∀ i ∈ E, ∀ l < Z,
      g.has (WalkBudget.bump (e i) (D * g.s) (WalkBudget.line D g.s u l)) ∧
      WalkBudget.Weighted Y W
        (WalkBudget.bump (e i) (D * g.s) (WalkBudget.line D g.s u l)) := by
    intro i hi l hl
    rw [d.step]
    obtain ⟨hn,hh⟩ := (s.mem_eligible _).mp hi
    have hv := hb' i hn hh l hl
    rw [budget, line_step _ (he i hi)] at hv
    exact hv
  have hv := FirstAvg.first_uniform (u := u) ht d.span hW he
    (fun l hl => (hb l hl).1) (fun i hi l hl => (hbump i hi l hl).1)
    (fun l hl => (hb l hl).2) (fun i hi l hl => (hbump i hi l hl).2)
  unfold FirstAvg.T at hv
  simp only [d.step, mul_right_comm 12 W g.s] at hv
  exact hv

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.Table.initial
