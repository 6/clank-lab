import Common.Ending
import NBody.Reduction

/-! Appendix A. A fixed-horizon ending under a uniform lower bound on
pair energies and a positive lower bound on all triple diameters is null.
The bound may depend on the initial point. -/
noncomputable section
namespace SixSeven
open NBody Set MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxSize 2048

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {z : FullPhase (Fin n)} {M T : ℝ}
    (hm : ∀ i, 0 < m i)

structure FixedBounds (B D : ℝ) (x y : Config (Fin n)) : Prop where
  lower : ∀ i j, i ≠ j → -B ≤ binding hm x y i j
  spread : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D ≤ diameter x i j k

lemma fixed_safe {B D : ℝ} (hD : 0 < D) (A : ℝ) :
    ∀ᶠ w : ℝ in atTop, ∀ x y, FixedBounds hm B D x y → Safe hm A w x y := by
  have ht : Tendsto (fun w => 2*A*len w) atTop (𝓝 0) := by
    simpa [len] using (tendsto_rpow_neg_atTop
      (show 0 < 2/α from div_pos two_pos α_pos)).const_mul (2*A)
  filter_upwards [ht.eventually_lt_const hD,eventually_ge_atTop B,eventually_ge_atTop 1]
    with w hd hw hw' x y h
  rintro (⟨⟨i,j⟩,hij⟩|⟨⟨i,j,k⟩,hij,hik,hjk⟩)
  · change 0 ≤ binding hm x y i j + w^2
    nlinarith [h.lower i j hij]
  · exact sub_nonneg.mpr (hd.le.trans (h.spread i j k hij hik hjk))

include hm in
lemma ending_approach (hM : 0 < M) (hT : 0 ≤ T) (hz : z ∈ Ending m M T) :
    Approaches m T z := by
  intro ε hε
  by_contra h
  apply hz.2
  apply UniformGap.reaches (d := ε) _ hm hε (Separated.free hz.1.2 (one_div_pos.mpr hM)) hT
  intro t q u ht he hr i j hij
  exact le_of_not_gt fun hd => h ⟨t,q,u,ht,he,hr,i,j,hij,hd.le⟩

def BoundedEnding (M T : ℝ) : Set (FullPhase (Fin n)) :=
  {z | z ∈ Ending m M T ∧ ∃ B D : ℝ, 0 < D ∧
    ∀ τ ∈ Icc 0 T, ∀ q u : ℝ → Config (Fin n), (q 0,u 0) = z →
      Regular m q u (Icc 0 τ) → FixedBounds hm B D (q τ) (u τ)}

theorem boundedEnding_null (hn : 3 ≤ n) (hM : 0 < M) (hT : 0 ≤ T) :
    volume (BoundedEnding hm M T) = 0 := by
  obtain ⟨A,B,C,hp⟩ := parameters_exist hm
  refine measure_mono_null (t := ⋃ j : ℕ, ⋃ k : ℕ, residualSet hm A C (j+1) (k+1))
    ?_ (measure_iUnion_null fun j => measure_iUnion_null fun k => ?_)
  · rintro z ⟨hz,L,D,hD,hb⟩
    have hi := Separated.free hz.1.2 (one_div_pos.mpr hM)
    have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    obtain ⟨k,hk,hp',hs⟩ := (ht.eventually ((eventually_ge_atTop (1:ℝ)).and
      ((eventually_prepared hm hp.energy hi z.2 A).and (fixed_safe hm (B := L) hD A)))).exists
    obtain ⟨j,hj⟩ := exists_nat_gt (max T (max ‖z‖ (max |totalEnergy m z.1 z.2|
      (max (∑ i, m i * (2 * (‖z.1 i‖ * ‖z.2 i‖))) (max ‖moment m z.1‖ ‖moment m z.2‖)))))
    simp only [max_lt_iff] at hj
    obtain ⟨ht',hj₁,hj₂,hj₃,hj₄,hj₅⟩ := hj
    have hbox : Box m (j+1) z :=
      ⟨by linarith,by linarith,fun a b ha hb => by linarith [spin_bound hm z a b ha hb],
        by linarith,by linarith⟩
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, ?_⟩⟩
    intro ε hε
    obtain ⟨τ,q,u,hτ,he,hr,hnear⟩ := ending_approach hm hM hT hz ε hε
    subst z
    have hτ' : τ ≤ j+1 := by linarith [hτ.2]
    have hst : Stopped hm A B (k+1) τ q u := by
      refine ⟨hτ.1,hr,hp',fun t h => hs _ _ (hb t ⟨h.1,h.2.trans hτ.2⟩ q u rfl ?_)⟩
      exact hr.mono (Icc_subset_Icc_right h.2)
    exact ⟨τ,q,u,⟨hτ.1,hτ'⟩,rfl,hr,hst.seen hp hk (by positivity) hτ' hbox,hnear⟩
  · have hc := hp.speed
    exact confined_null hm (by simpa using hn) (by linarith [hp.size])
      (by unfold sizeLimit; positivity) (by unfold spanLimit; positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) _

end SixSeven

namespace SixSeven
open NBody Set MeasureTheory Filter
open scoped Topology
variable [Setting] {n : ℕ} {m : Fin n → ℝ} {z : FullPhase (Fin n)}
    {M T a : ℝ} (hm : ∀ i, 0 < m i)

lemma prefix_bounds {q u : ℝ → Config (Fin n)} (ha : 0 ≤ a)
    (hr : Regular m q u (Icc 0 a)) :
    ∃ B D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 a, FixedBounds hm B D (q t) (u t) := by
  obtain ⟨D,hD,hs⟩ := hr.uniform_gap ha
  have he : ∀ᶠ B : ℝ in atTop, ∀ i j, i ≠ j → ∀ t ∈ Icc 0 a,
      -B ≤ binding hm (q t) (u t) i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hr.binding_cont (hm := hm) hij)
    filter_upwards [eventually_ge_atTop b] with B hB _ t ht
    exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans ((hb t ht).trans hB))).1
  obtain ⟨B,hB⟩ := he.exists
  exact ⟨B,D,hD,fun t ht => ⟨fun i j hij => hB i j hij t ht,fun i j k hij _ _ =>
    (hs t ht i j hij).trans ((le_max_left _ _).trans (le_max_left _ _))⟩⟩

/-- Restart at any reached time. Some later regular segment violates
the specified bounds, even if a different pair was close earlier. -/
theorem must_exit (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (ha : 0 ≤ a) (har : Reaches m z a) (B : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ (τ : ℝ) (q u : ℝ → Config (Fin n)), τ ∈ Ioc a T ∧ (q 0,u 0) = z ∧
      Regular m q u (Icc 0 τ) ∧ ¬ FixedBounds hm B D (q τ) (u τ) := by
  obtain ⟨x,y,he,hr⟩ := har
  obtain ⟨B₀,D₀,hD₀,h₀⟩ := prefix_bounds hm ha hr
  by_contra hh
  apply hex
  refine ⟨hz,max B₀ B,min D₀ D,lt_min hD₀ hD,fun τ hτ q u hi hs => ?_⟩
  rcases le_or_gt τ a with ht|ht
  · have eq := (hr.on_path hm he ⟨hτ.1,ht⟩).symm.trans
      (hs.on_path hm hi (right_mem_Icc.mpr hτ.1))
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    rw [← h₁,← h₂]
    have h := h₀ τ ⟨hτ.1,ht⟩
    exact ⟨fun i j hij => (neg_le_neg (le_max_left _ _)).trans (h.lower i j hij),
      fun i j k hij hik hjk => (min_le_left _ _).trans (h.spread i j k hij hik hjk)⟩
  · have h : FixedBounds hm B D (q τ) (u τ) :=
      Classical.byContradiction fun h => hh ⟨τ,q,u,⟨ht,hτ.2⟩,hi,hs,h⟩
    exact ⟨fun i j hij => (neg_le_neg (le_max_right _ _)).trans (h.lower i j hij),
      fun i j k hij hik hjk => (min_le_right _ _).trans (h.spread i j k hij hik hjk)⟩

end SixSeven
