import Schedule

/-! Give each actual walk an unweighted score, even on discarded
steps. Its differences pay for swaps at every stage together. -/
namespace Traffic.V2.Schedule
open Finset SwapScore Curl
noncomputable section

variable {g : Grid} {α : Type} (C : Config g α) (b : Stage) (x : Fin g.m → α)

def sites := (steps C b x).map Prod.fst

lemma site_at {j : ℕ} (hj : j < (steps C b x).length) :
    (path C b x).site j = (steps C b x)[j].1 :=
  Stairs.site_eq _ _ _ _ _ hj

lemma next_site {j : ℕ} (hj : j < (steps C b x).length) :
    (sites C b x).take (j+1) = (sites C b x).take j ++ [(path C b x).site j] := by
  rw [sites, ← List.map_take, List.take_succ_eq_append_getElem hj, List.map_append,
    List.map_take, List.map_singleton, site_at C b x hj]

theorem after {j : ℕ} (hj : j ≤ (steps C b x).length) :
    SwapScore.finish C.τ (start C b) ((sites C b x).take j) = (path C b x).row j := by
  induction j with
  | zero => simp only [List.take_zero, SwapScore.finish, Walk.first]; rfl
  | succ j ih =>
    rw [next_site C b x hj, finish_append, ih (by omega), SwapScore.finish, SwapScore.finish, Walk.next]
    rfl

theorem legal (r : Regular C) (hz : b.z ∈ g.S) :
    Legal g C.τ (start C b) (sites C b x) := by
  apply legal_iff_prefix.mpr
  intro U V h
  have eq : (steps C b x).length = U.length + V.length := by
    simpa only [sites, List.length_map, List.length_append] using congrArg List.length h
  have hl : U.length ≤ (steps C b x).length := by omega
  have he := after C b x hl
  rw [h, List.take_left] at he
  rw [he]
  exact (valid C b x r hz).grid _ hl

variable (Y : Prices g.m)

theorem running_score {j : ℕ} (hj : j ≤ (steps C b x).length) :
    score Y C.τ (start C b) ((sites C b x).take j) =
    ∑ l ∈ range j, C.τ * Y.price ((path C b x).row (l+1)) ((path C b x).site l) := by
  induction j with
  | zero => simp [score]
  | succ j ih =>
    rw [next_site C b x hj, score_append, ih (by omega), after C b x (by omega),
      score, score, add_zero, sum_range_succ, Walk.next]
    rfl

def paid : ℝ :=
  ∑ l ∈ range (path C b x).count,
    C.τ * Y.price ((path C b x).row (l+1)) ((path C b x).site l)

theorem scored : score Y C.τ (start C b) (sites C b x) = paid C b x Y := by
  have eq := running_score C b x Y (le_refl _)
  rw [show (steps C b x).length = (sites C b x).length by simp [sites], List.take_length] at eq
  simpa only [sites, List.length_map, paid, path, Stairs.walk] using eq

def mesh (z : ℝ) (k j q : ℕ) := Stage.mk k q z (j * C.ν)
def change (z : ℝ) (k j q : ℕ) :=
  paid C (mesh C z k (j+1) q) x Y - paid C (mesh C z k j q) x Y

variable {Y}

theorem nonneg (ht : Tests g Y) (r : Regular C) (hν : 0 ≤ C.ν)
    {z : ℝ} (hz : z ∈ g.S) (k j q : ℕ) : 0 ≤ change C x Y z k j q := by
  rw [change, sub_nonneg, ← scored, ← scored]
  exact (Keys.gains (E C x) C.D (y C x) ht r.ht hν (dvd_refl k) (Nat.le_succ j)
    (legal C (mesh C z k j q) x r hz)).2

/-- The end of the last stage is followed by a sort in site order.
Its gain is nonnegative and is not needed on the left. -/
theorem together (ht : Tests g Y) (r : Regular C) (hν : 0 ≤ C.ν)
    {z : ℝ} (hz : z ∈ g.S) (K L Q : ℕ → ℕ) (n : ℕ)
    (hd : ∀ i < n, K (i+1) ∣ K i) (hl : ∀ i < n, L (i+1) = L i + L i) :
    (∑ i ∈ range n, ∑ j ∈ range (L i), change C x Y z (K i) (L i+j) (Q i)) ≤
      paid C (mesh C z 1 (L n) 0) x Y - paid C (mesh C z (K 0) (L 0) (Q 0)) x Y := by
  have h₀ := legal C (mesh C z (K 0) (L 0) (Q 0)) x r hz
  have h₁ := legal C (mesh C z (K n) (L n) (Q n)) x r hz
  have h₂ := Keys.gains (E C x) C.D (y C x) ht r.ht hν (one_dvd (K n)) (le_refl (L n)) h₁
  simp only [change, ← scored]
  exact (Keys.budget (E C x) C.D (y C x) ht r.ht hν K L n hd hl h₀).trans
    (sub_le_sub h₂.2 le_rfl)

theorem ordered (z : ℝ) (j : ℕ) :
    (sites C (mesh C z 1 j 0) x).Pairwise (· ≤ ·) :=
  Keys.final_order (E C x) C.D (y C x) (fun a ha => ((memE C x a).mp ha).1.1) _

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.legal
#print axioms Traffic.V2.Schedule.scored
#print axioms Traffic.V2.Schedule.nonneg
#print axioms Traffic.V2.Schedule.together
#print axioms Traffic.V2.Schedule.ordered
