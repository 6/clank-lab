import Geometry


open Filter Topology Complex Graham.Axes
open scoped ComplexConjugate
namespace Graham.Germs
variable {E : Subfield ℂ}

theorem dense_plane (e : Closed E) (x : ℂ) :
    ∃ a : ℕ → ℂ, (∀ n, a n ∈ E) ∧ Tendsto a atTop (𝓝 x) := by
  obtain ⟨u,hu,lu⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x.re)
  obtain ⟨v,hv,lv⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x.im)
  have mem (t : ℝ) (h : t ∈ Set.range (Rat.cast : ℚ → ℝ)) : (t:ℂ) ∈ E := by
    obtain ⟨r,rfl⟩ := h
    rw [ofReal_ratCast]
    exact SubfieldClass.ratCast_mem E r
  refine ⟨fun n => u n + v n * I,fun n => E.add_mem (mem _ (hu n)) (E.mul_mem (mem _ (hv n)) e.i),?_⟩
  simpa [Function.comp_def] using ((continuous_ofReal.tendsto _).comp lu).add
    (((continuous_ofReal.tendsto _).comp lv).mul_const I)

theorem dense_units (e : Closed E) {t : ℂ} (ht : ‖t‖ = 1) :
    ∃ s : ℕ → ℂ, (∀ n, UnitIn E (s n)) ∧ Tendsto s atTop (𝓝 t) := by
  obtain ⟨a,ha,la⟩ := dense_plane e t
  refine ⟨fun n => if a n = 0 then 1 else a n / (‖a n‖:ℂ),fun n => ?_,?_⟩
  · dsimp only
    split
    · exact UnitIn.one
    next h =>
      have hr : (normSq (a n) : ℂ) ∈ E := by rw [← mul_conj]; exact E.mul_mem (ha n) (e.star (ha n))
      exact ⟨E.div_mem (ha n) (by rw [norm_def]; exact e.root hr),
        by rw [norm_div,norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr h)]⟩
  · have lim := la.div ((continuous_ofReal.tendsto _).comp la.norm) (by simp [ht])
    rw [ht,ofReal_one,div_one] at lim
    apply lim.congr'
    filter_upwards [la.eventually_ne (norm_ne_zero_iff.mp (by rw [ht]; norm_num))] with n hn
    simp [hn]

#print axioms dense_plane
#print axioms dense_units
end Graham.Germs
