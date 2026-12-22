import Challenge

/-! The two public statements restated for moving grains.
`Challenge` counts topplings. Here the heights themselves evolve, and
"infinitely often" means at infinitely many times. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PoissonSandpile.Grains
noncomputable section
variable {d : ℕ}
/-- 1 if the site is unstable, that is, holds at least 2d grains, and 0 otherwise. -/
def Fires (c : Point d → ℤ) (x : Point d) : ℤ := if (2*d:ℤ) ≤ c x then 1 else 0
/-- Heights of the parallel sandpile: every unstable site sends one grain to each neighbour. -/
def balls (A : Point d → ℕ) : ℕ → Point d → ℤ
  | 0 => fun x => A x
  | t+1 => fun x => balls A t x - 2*d*Fires (balls A t) x
      + ((neighbours x).map (Fires (balls A t))).sum
theorem len (x : Point d) : (neighbours x).length = 2*d := by
  have := Sandpile.Lattice.degree x
  exact this
theorem lsum (l : List (Point d)) (f g : Point d → ℤ) (a b : ℤ) :
    (l.map fun y => (f y + g y) - (a+b)).sum = (l.map fun y => f y - a).sum + (l.map g).sum - l.length*b := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
theorem odo (A : Point d → ℕ) (t : ℕ) (x : Point d) :
    balls A t x = (A x:ℤ) + ((neighbours x).map fun y => (firings A t y : ℤ) - firings A t x).sum ∧
    (firings A (t+1) x : ℤ) = firings A t x + Fires (balls A t) x := by
  induction t generalizing x with
  | zero =>
    have h0 : ((neighbours x).map fun y => (firings A 0 y : ℤ) - firings A 0 x).sum = 0 := by simp [firings]
    refine ⟨by rw [h0]; simp [balls], ?_⟩
    have u : firings A (0+1) x = firings A 0 x + if ((2*d:ℕ):ℤ) ≤ (A x:ℤ) + ((neighbours x).map fun y => (firings A 0 y : ℤ) - firings A 0 x).sum then 1 else 0 := rfl
    rw [u, h0, add_zero]; simp only [Fires, balls]; push_cast; rfl
  | succ t ih =>
    have e : balls A (t+1) x = (A x:ℤ) + ((neighbours x).map fun y => (firings A (t+1) y : ℤ) - firings A (t+1) x).sum := by
      simp only [fun y => (ih y).2]
      rw [lsum, len, balls]; dsimp only; rw [(ih x).1]; push_cast; ring
    refine ⟨e, ?_⟩
    rw [firings]; dsimp only; rw [← e]; simp only [Fires]; push_cast; rfl
/-- The number of topplings is unbounded iff the site is unstable at infinitely many times. -/
theorem io (A : Point d → ℕ) (x : Point d) :
    (∀ k, ∃ t, k ≤ firings A t x) ↔ ∃ᶠ t in atTop, (2*d:ℤ) ≤ balls A t x := by
  constructor
  · intro h
    rw [frequently_atTop]; intro a; by_contra no; push Not at no
    have flat : ∀ n, firings A (a+n) x = firings A a x := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        have := (odo A (a+n) x).2; have q := no (a+n) (by omega)
        simp only [Fires, not_le.mpr q, ite_false] at this
        rw [← add_assoc]; omega
    have mono : ∀ s t, s ≤ t → firings A s x ≤ firings A t x := by
      intro s t l; induction l with
      | refl => rfl
      | step _ ih => rw [firings]; exact ih.trans (Nat.le_add_right _ _)
    obtain ⟨t, ht⟩ := h (firings A a x + 1)
    have := mono t (a+t) (by omega); rw [flat] at this; omega
  · intro h k; induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, st, ht⟩ := (frequently_atTop.mp h) s
      have mono : firings A s x ≤ firings A t x := by
        clear ht; induction st with
        | refl => rfl
        | step _ ih => rw [firings]; exact ih.trans (Nat.le_add_right _ _)
      have := (odo A t x).2; simp only [Fires, ht, ite_true] at this
      exact ⟨t+1, by omega⟩
/-- Means for which, almost surely, every site is unstable at infinitely many times. -/
def means (d : ℕ) : Set ℝ :=
  {r | ∃ p : ℝ≥0, (p:ℝ) = r ∧
    ∀ᵐ A ∂Measure.infinitePi (fun _ : Fin d → ℤ => poissonMeasure p),
      ∀ x, ∃ᶠ t in atTop, (2*d:ℤ) ≤ balls A t x}
theorem means_eq (d : ℕ) : means d = PoissonSandpile.means d := by
  simp only [means, PoissonSandpile.means, io]
/-- The critical mean is the infimum of a nonempty set for all large d, and
divided by d it tends to one. -/
theorem limit :
    (∀ᶠ d : ℕ in atTop, (means d).Nonempty) ∧
    Tendsto (fun d : ℕ => sInf (means d) / d) atTop (𝓝 1) := by
  simp only [means_eq]
  exact conjecture45
theorem nb_mem (x y : Point d) : y ∈ neighbours x ↔ ∃ i, (y i = x i - 1 ∨ y i = x i + 1) ∧ ∀ j, j ≠ i → y j = x j :=
  Sandpile.Lattice.mem_adj
theorem nb_nodup (x : Point d) : (neighbours x).Nodup := Sandpile.Lattice.adj_nodup x
/-- For fixed 0 < ε < 1/4 and all large d, at mean (1+ε)d almost surely every
site topples at infinitely many times. -/
theorem sustained_grains {ε : ℝ≥0} (he : 0 < ε) (lt : ε < 1/4) :
    ∀ᶠ d : ℕ in atTop,
      ∀ᵐ A ∂Measure.infinitePi (fun _ : Fin d → ℤ => poissonMeasure ((1+ε)*d)),
        ∀ x, ∃ᶠ t in atTop, (2*d:ℤ) ≤ balls A t x := by
  simpa only [io] using sustained he lt
end
end PoissonSandpile.Grains

/-- info: 'PoissonSandpile.Grains.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PoissonSandpile.Grains.limit

/-- info: 'PoissonSandpile.Grains.sustained_grains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PoissonSandpile.Grains.sustained_grains

/-- info: 'PoissonSandpile.Grains.nb_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PoissonSandpile.Grains.nb_mem

/-- info: 'PoissonSandpile.Grains.nb_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PoissonSandpile.Grains.nb_nodup
