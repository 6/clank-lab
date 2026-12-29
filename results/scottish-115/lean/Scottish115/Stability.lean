import Scottish115.Setup

/-! Uniform stability from local control along *one* safe direction at each point. -/

open Topology Metric
namespace Scottish115

variable {X : Type*} [MetricSpace X]

theorem continuous_move (G : X ≃ₜ X) (b : Bool) : Continuous (move G b) := by
  cases b
  · exact G.symm.continuous
  · exact G.continuous

/-- Also allow perturbation of the initial point. There is no control on the
perturbing function anywhere in the closed exceptional set. -/
theorem follow_segment {g : X → X} (hg : Continuous g) {S : Set X} (hS : IsClosed S)
    {x : X} {N : ℕ} (ha : ∀ j ≤ N, g^[j] x ∉ S) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : X → X), (∀ w ∉ S, dist (u w) (g w) < δ) →
      ∀ z, dist z x < δ → ∀ j ≤ N, dist (u^[j] z) (g^[j] x) < η := by
  induction N generalizing x with
  | zero =>
    refine ⟨η, hη, fun u _ z hz j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hz
  | succ n ih =>
    have htail (j : ℕ) (hj : j ≤ n) : g^[j] (g x) ∉ S := by
      rw [← Function.iterate_succ_apply]
      exact ha _ (Nat.succ_le_succ hj)
    obtain ⟨d, hd, tail⟩ := ih htail
    obtain ⟨r, hr, hb⟩ := isOpen_iff.mp hS.isOpen_compl x (ha 0 (Nat.zero_le _))
    obtain ⟨s, hs, hs'⟩ := continuousAt_iff.mp (hg.continuousAt (x := x)) (d/2) (half_pos hd)
    let δ := min (min r s) (min (d/2) η)
    have hδ : 0 < δ := lt_min (lt_min hr hs) (lt_min (half_pos hd) hη)
    refine ⟨δ, hδ, fun u hu z hz j hj => ?_⟩
    have ⟨h₁, h₂⟩ := lt_min_iff.mp hz
    have ⟨hzr, hzs⟩ := lt_min_iff.mp h₁
    cases j with
    | zero => exact (lt_min_iff.mp h₂).2
    | succ j =>
      have hu' (w) (hw : w ∉ S) : dist (u w) (g w) < d/2 :=
        (lt_min_iff.mp (lt_min_iff.mp (hu w hw)).2).1
      have hz' : dist (u z) (g x) < d := by
        have h₃ := hu' z (hb (mem_ball.mpr hzr))
        have h₄ := hs' hzs
        linarith [dist_triangle (u z) (g z) (g x)]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact tail u (fun w hw => (hu' w hw).trans (half_lt_self hd)) _ hz' j
        (Nat.le_of_succ_le_succ hj)

/-- A finite subcover combines different signs and different local tolerances. -/
theorem uniform_hits {G : X ≃ₜ X} {S K : Set X} {N : ℕ} {ε : ℝ}
    (hK : IsCompact K) (hS : IsClosed S) (hε : 0 < ε)
    (ha : Avoids G S K N) (hits : ∀ x b, Hits G x b N (ε/2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : X ≃ₜ X,
      (∀ w ∉ S, ∀ b, dist (move u b w) (move G b w) < ρ) →
      ∀ x ∈ K, ∃ b, Hits u x b N ε := by
  refine IsCompact.induction_on hK ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ _ _ hx => False.elim hx⟩
  · intro s t hst ih
    obtain ⟨ρ, hρ, good⟩ := ih
    exact ⟨ρ, hρ, fun u hu x hx => good u hu x (hst hx)⟩
  · intro s t ihs iht
    obtain ⟨r, hr, good₁⟩ := ihs
    obtain ⟨s', hs', good₂⟩ := iht
    refine ⟨min r s', lt_min hr hs', fun u hu x hx => ?_⟩
    rcases hx with hx | hx
    · exact good₁ u (fun w hw b => (lt_min_iff.mp (hu w hw b)).1) x hx
    · exact good₂ u (fun w hw b => (lt_min_iff.mp (hu w hw b)).2) x hx
  · intro x hx
    obtain ⟨b, hb⟩ := ha x hx
    obtain ⟨δ, hδ, good⟩ := follow_segment (continuous_move G b) hS hb (half_pos hε)
    refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ),
      δ, hδ, fun u hu z hz => ⟨b, fun y => ?_⟩⟩
    obtain ⟨j, hj, h⟩ := hits x b y
    have h' := good (move u b) (fun w hw => hu w hw b) z (mem_ball.mp hz) j hj
    exact ⟨j, hj, by linarith [dist_triangle ((move u b)^[j] z) ((move G b)^[j] x) y]⟩

theorem stability : Stable := by
  intro G S K N ε hK hS hε ha hits
  obtain ⟨ρ, hρ, good⟩ := uniform_hits hK hS hε ha hits
  refine ⟨ρ, hρ, fun h agree u hu => good u ?_⟩
  intro w hw b
  rw [← agree w hw b]
  exact (move_dist_le u h b w).trans_lt hu

end Scottish115
