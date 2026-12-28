import RankStep

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Filter Topology

/-- Move from one grid node to another in one estimate. -/
theorem grid (a : Point G) (ha : Valid a 1) {h : ℝ} (hh : 0 ≤ h) :
    ∃ p : ℕ → Node G, (p 0).toPoint = a ∧ (∀ i, Good (p i) (1 + i*h) h) ∧
      ∀ i j : ℕ, i ≤ j → Move (p i) (p j) ((j-i : ℝ)*h) := by
  classical
  have step (i : ℕ) (u : {u : Node G // Good u (1 + i*h) h}) :
      ∃ w : {w : Node G // Good w (1 + (↑(i+1 : ℕ) : ℝ)*h) h}, Move u.1 w.1 h := by
    obtain ⟨w, hw, m⟩ := advance u.2 hh
    rw [show (1 + i*h) + h = 1 + (↑(i+1 : ℕ) : ℝ)*h by push_cast; ring] at hw
    exact ⟨⟨w, hw⟩, m⟩
  let u : ∀ i : ℕ, {u : Node G // Good u (1 + i*h) h} :=
    Nat.rec (motive := fun i => {u : Node G // Good u (1 + i*h) h})
      ⟨⟨a, fun e => a.L (G.head e)⟩, by simpa using start_good a ha hh⟩
      (fun i v => (step i v).choose)
  let p := fun i => (u i).1
  have next (i : ℕ) : Move (p i) (p (i+1)) h := (step i (u i)).choose_spec
  refine ⟨p, rfl, fun i => (u i).2, ?_⟩
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => simpa using Move.id (p i)
  | succ j _ ih =>
    rw [Nat.cast_succ, show (↑j + 1 - (↑i : ℝ))*h = (↑j-↑i)*h + h by ring]
    exact ih.add (next j)

def mesh (n : ℕ) : ℝ := ((↑(n+1 : ℕ) : ℝ))⁻¹

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

theorem mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop

def tick (n : ℕ) (z : ℝ) : ℕ := ⌊(z-1) / mesh n⌋₊
def sample (n : ℕ) (z : ℝ) : ℝ := 1 + tick n z * mesh n

theorem tick_mono (n : ℕ) {a b : ℝ} (h : a ≤ b) : tick n a ≤ tick n b :=
  Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) (mesh_pos n).le)

@[simp] theorem tick_one (n : ℕ) : tick n 1 = 0 := by simp [tick]

theorem sample_le (n : ℕ) {z : ℝ} (hz : 1 ≤ z) : sample n z ≤ z := by
  have k : ↑(tick n z) * mesh n ≤ z-1 :=
    (le_div_iff₀ (mesh_pos n)).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz) (mesh_pos n).le))
  exact le_sub_iff_add_le'.mp k

theorem sample_lim {z : ℝ} (hz : 1 ≤ z) :
    Tendsto (fun n => sample n z) atTop (𝓝 z) := by
  have hm : Tendsto (fun n => z - mesh n) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).sub mesh_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm tendsto_const_nhds
    (fun n => ?_) (fun n => sample_le n hz)
  have k : z - 1 < (↑(tick n z) + 1)*mesh n :=
    (div_lt_iff₀ (mesh_pos n)).mp (Nat.lt_floor_add_one _)
  unfold sample
  linarith only [k]

structure Grids (a : Point G) (u : ℕ → ℝ → Node G) : Prop where
  first : ∀ n, (u n 1).toPoint = a
  good : ∀ n z, Good (u n z) (sample n z) (mesh n)
  move : ∀ n x y, x ≤ y → Move (u n x) (u n y) (sample n y - sample n x)

theorem grids (a : Point G) (ha : Valid a 1) : ∃ u, Grids a u := by
  choose p start valid move using fun n => grid a ha (mesh_pos n).le
  refine ⟨fun n z => p n (tick n z), fun n => ?_, fun n z => valid n _, ?_⟩
  · rw [tick_one]; exact start n
  intro n x y h
  unfold sample
  rw [add_sub_add_left_eq_sub, ← sub_mul]
  exact move n _ _ (tick_mono n h)

end
end Traffic.Forever

#print axioms Traffic.Forever.grid
#print axioms Traffic.Forever.mesh_zero
#print axioms Traffic.Forever.sample_lim
#print axioms Traffic.Forever.grids
