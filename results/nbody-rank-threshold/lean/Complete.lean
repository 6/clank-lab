import Binding
import Uniform
import Endpoint
import Kinetic
import Isolation
import Generic
import Cited

open Filter MeasureTheory Set
noncomputable section
namespace RankThreshold

variable {n d : ℕ} {m : Fin n → ℝ} {z : State n d} {x : ℝ → State n d} {T : ℝ}

theorem FiniteEnd.isolated (he : FiniteEnd m z x T) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hm : ∀ i, 0 < m i) (hr : 2 * (n - 3) < (angular m z).rank) :
    OrbitIsolation m x T :=
  orbitIsolation_of_kinetic hn hd hm he (he.orbitKinetic hn hd hm) hr

theorem FiniteEnd.capped (he : FiniteEnd m z x T) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hm : ∀ i, 0 < m i) (hr : 2 * (n - 3) < (angular m z).rank) :
    Capped m x T :=
  capped_of_binding_growth he
    (bindingGrowth_of_orbitIsolation hn hd hm he (he.isolated hn hd hm hr))

theorem FiniteEnd.collision (he : FiniteEnd m z x T) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hm : ∀ i, 0 < m i) (hr : 2 * (n - 3) < (angular m z).rank) (hc : Capped m x T) :
    Collision x T :=
  collision_of_uniformDisplacement hn hd hm he
    (uniformDisplacement hn hd hm he (he.orbitKinetic hn hd hm) (he.isolated hn hd hm hr) hc)

/-- The deterministic conclusion needs no measure input. -/
theorem rank_forces_collision (hn : 3 ≤ n) (hd : 2 ≤ d) (hm : ∀ i, 0 < m i)
    (he : FiniteEnd m z x T) (hr : 2 * (n - 3) < (angular m z).rank) : Collision x T :=
  he.collision hn hd hm hr (he.capped hn hd hm hr)

open scoped Topology

/-- At the limiting configuration exactly one unordered pair coincides. -/
theorem simple_binary (hn : 3 ≤ n) (hd : 2 ≤ d) (hm : ∀ i, 0 < m i)
    (he : FiniteEnd m z x T) (hr : 2 * (n - 3) < (angular m z).rank) :
    ∃ q : Points n d, ¬ Function.Injective q ∧
      Tendsto (fun t => (x t).1) (𝓝[uIcc 0 T \ {T}] T) (𝓝 q) ∧
      ∀ i j k l, i ≠ j → k ≠ l → q i = q j → q k = q l →
        (k,l) = (i,j) ∨ (k,l) = (j,i) := by
  obtain ⟨q, hq, hlim⟩ := rank_forces_collision hn hd hm he hr
  obtain ⟨C, hC⟩ := he.capped hn hd hm hr
  obtain ⟨c, hc, hiso⟩ := he.isolated hn hd hm hr
  refine ⟨q, hq, hlim, ?_⟩
  intro i j k l hij hkl heq heq'
  by_contra! hnq
  have : NeBot (𝓝[uIcc 0 T \ {T}] T) := (Endpoint.side he.2.1).2.1
  have hp := tendsto_pi_nhds.mp hlim
  have h := ((((hp i).sub (hp j)).norm.max ((hp k).sub (hp l)).norm).pow 2).mul_const (max 1 C)
  have hh : c ≤ _ := ge_of_tendsto h (by
    apply eventually_nhdsWithin_of_forall
    intro t ht
    apply (hiso t ht i j k l hij hkl hnq.1 hnq.2).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_cases hb : 1 < B m (x t)
    · obtain ⟨a, b, hab, heq''⟩ := exists_binding_eq_B hb
      exact le_max_of_le_right (heq'' ▸ hC t ht a b hab)
    · exact le_max_of_le_left (le_of_not_gt hb))
  simp [heq, heq'] at hh
  exact hc.not_ge hh

#print axioms simple_binary

/-- Only the external collision theorem is assumed here. -/
theorem global_of_fk (fk : FleischerKnauf) (hn : 3 ≤ n) (hd : 2 * n - 4 ≤ d)
    (hm : ∀ i, 0 < m i) : Claim d m := by
  have hd' : 2 ≤ d := by omega
  exact main_of_inputs m (inputs_of_cited fk (by omega) hd' hm (generic m hn hd hm)
    (fun _ _ _ he hr => he.capped hn hd' hm hr)
    (fun _ _ _ he hr => he.collision hn hd' hm hr))

/-- Full-phase consequence following Thm 2.5 of Fleischer and Knauf (2019),
specialized to the Newtonian potential of Example 2.2(1). See Cited.lean. -/
axiom fk_full_volume : FleischerKnauf

theorem global (hn : 3 ≤ n) (hd : 2 * n - 4 ≤ d) (hm : ∀ i, 0 < m i) :
    Claim d m :=
  global_of_fk fk_full_volume hn hd hm

#print axioms rank_forces_collision
#print axioms global_of_fk
#print axioms global
end RankThreshold
