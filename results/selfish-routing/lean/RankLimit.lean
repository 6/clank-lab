import GridRanks

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Filter Topology

def along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
instance : NeBot along := by unfold along; infer_instance

theorem finer : along ≤ atTop := Ultrafilter.of_le _

theorem bounded_lim (x : ℕ → ℝ) {a b : ℝ} (h : ∀ n, x n ∈ Icc a b) :
    ∃ t, Tendsto x along (𝓝 t) := by
  let u := (Ultrafilter.of (atTop : Filter ℕ)).map x
  have le : (u : Filter ℝ) ≤ 𝓟 (Icc a b) :=
    le_principal_iff.mpr (show ∀ᶠ n in along, x n ∈ Icc a b from Eventually.of_forall h)
  obtain ⟨t, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds u le
  exact ⟨t, ht⟩

variable {a : Point G} {u : ℕ → ℝ → Node G}

structure At (u : ℕ → ℝ → Node G) (z : ℝ) (p : Point G) : Prop where
  l : ∀ v, Tendsto (fun n => (u n z).L v) along (𝓝 (p.L v))
  x : ∀ e, Tendsto (fun n => (u n z).X e) along (𝓝 (p.X e))
  r : ∀ e, Tendsto (fun n => (u n z).R e) along (𝓝 (p.L (G.head e)))

theorem exists_point (g : Grids a u) (z : ℝ) (hz : 1 ≤ z) : ∃ p, At u z p := by
  have m (n) := g.move n 1 z hz
  have span (n) : sample n z - sample n 1 ≤ z-1 := by
    simpa [sample] using sub_le_sub_right (sample_le n hz) 1
  have left (n v) : (u n 1).L v = a.L v :=
    congrArg (fun x : Point G => x.L v) (g.first n)
  have init (n e) : (u n 1).X e = a.X e :=
    congrArg (fun x : Point G => x.X e) (g.first n)
  have hl (v) := bounded_lim (fun n => (u n z).L v) (a := a.L v)
    (b := a.L v + speed G * (z-1)) (fun n => by
      rw [← left n v]
      exact ⟨((m n).l v).1, ((m n).l v).2.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (span n) (speed_nn G)))⟩)
  have hx (e) := bounded_lim (fun n => (u n z).X e) (a := a.X e)
    (b := a.X e + (z-1)) (fun n => by
      rw [← init n e]
      exact ⟨sub_nonneg.mp ((m n).bound e).nn, sub_le_iff_le_add'.mp
        (((m n).x e).trans (span n))⟩)
  choose L hL using hl
  choose X hX using hx
  refine ⟨⟨L, X⟩, hL, hX, fun e => ?_⟩
  have hr : Tendsto (fun n => (u n z).L (G.head e) + mesh n / G.cap e)
      along (𝓝 (L (G.head e))) := by
    simpa using (hL (G.head e)).add ((mesh_zero.mono_left finer).div_const (G.cap e))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hL _) hr
    (fun n => (g.good n z).lo e) (fun n => (g.good n z).hi e)

theorem exists_limit (g : Grids a u) :
    ∃ q : ℝ → Point G, ∀ z, 1 ≤ z → At u z (q z) := by
  have h (z : ℝ) : ∃ p, 1 ≤ z → At u z p := by
    by_cases hz : 1 ≤ z
    · obtain ⟨p, hp⟩ := exists_point g z hz
      exact ⟨p, fun _ => hp⟩
    exact ⟨a, fun h => (hz h).elim⟩
  exact Classical.axiomOfChoice h

end
end Traffic.Forever

#print axioms Traffic.Forever.bounded_lim
#print axioms Traffic.Forever.exists_point
#print axioms Traffic.Forever.exists_limit
