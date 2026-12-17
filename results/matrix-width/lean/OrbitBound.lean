import Crawley
import Legs
import Exclusions

namespace Width.Star
open Finset GreedyRanks
open scoped Classical

theorem regular {m n : ℕ} {ξ : Fin m → List ℂ} {A : Fin m → Challenge.MatrixN n}
    (hn : 0 < n) (h : Chains ξ A) : ¬ exceptional ξ (α ξ A) := by
  rintro (⟨δ,b,hδ⟩ | ⟨K,j,k,hc,hj,hk⟩ | ⟨K,j,k,δ,b,hc,hj,hm,hk⟩)
  · apply (strict_center h).ne
    simpa using harmonic hδ none (mem_univ _)
  · exact unequal h j k hc.2.2.1 (hj.trans hk.symm)
  · have hb : α ξ A k = b := by rw [hm.2.1 k hc.2.1,hk,mul_one]
    refine Exclusions.no_exclusion (E ξ) (symm ξ) none (α ξ A) (pos h hn) ?_
      (unequal h) (strict_center h) ⟨K,j,k,hc.1,hc.2.1,hc.2.2.1,hj,by rw [hb]; exact hm.1,
        hc.2.2.2, fun y hy => ⟨δ y,by rw [hb, hm.2.1 y hy]⟩,harmonic hm⟩
    intro v hv
    obtain ⟨w,e,_,lt⟩ := up h v hv
    exact ⟨w,e,lt⟩

theorem orbit (I : Inputs) {n : ℕ} (hn : 2 ≤ n) : Orbit ℂ n := by
  apply ScalarDirect.orbit_of_nonscalar
  intro D T k hk bl htr ht
  let h := if k = 2 then 4 else 3
  have hh : 2 ≤ h := by unfold h; split <;> decide
  obtain ⟨c,hc,htotal⟩ := exists_coeffs hh D T htr
  obtain ⟨ξ,hξ⟩ := assemble D T hk bl ht (h := h) rfl c hc
  apply lin_of_zero_sum D T c
  apply I.classes (by omega) (by omega) ξ _ hξ.len (annihilate hξ)
  apply change_parameter
  · by_contra hx
    exact regular (by omega) hξ (I.geometry (by omega) ξ _ hξ.len (pos hξ (by omega)) (full hξ (by omega)) hx)
  · rw [trace_parameter hξ,htotal,neg_zero]

/-- info: 'Width.Star.orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orbit
end Width.Star
