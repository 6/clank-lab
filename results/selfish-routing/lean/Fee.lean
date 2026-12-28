import Interference

/-! Turn a sum over crossing atoms into the fee for one pair.
Keep the draw of all sites other than the moving site fixed. -/
namespace Traffic.V2
open Finset Schedule DyadLaw Function
noncomputable section
namespace Law
variable (P : Law ℕ) {f g : ℕ → ℝ} {s : Finset ℕ}

theorem piece_le (hs : s ⊆ P.S) (hf : ∀ u, 0 ≤ f u) :
    (∑ u ∈ s, P.μ u * f u) ≤ P.avg f :=
  sum_le_sum_of_subset_of_nonneg hs fun i hi _ => mul_nonneg (P.prob i hi) (hf i)

theorem le_piece (hs : s ⊆ P.S) (h : ∀ i ∈ P.S, 0 < f i → i ∈ s)
    (hg : ∀ i ∈ s, f i ≤ g i) :
    P.avg f ≤ ∑ u ∈ s, P.μ u * g u := by
  classical
  rw [avg, ← sum_sdiff hs]
  refine add_le_of_nonpos_of_le (sum_nonpos ?_) (sum_le_sum ?_)
  · intro i hi
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    exact mul_nonpos_of_nonneg_of_nonpos (P.prob i hi) (not_lt.mp (mt (h i hi) hout))
  · exact fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (P.prob i (hs hi))

end Law

namespace Dyadic.Data
variable (d : Data) {v D : ℕ} {A : ℝ} {f g : ℕ → ℝ}

theorem fee_nn (hh : 0 < d.η) (ha : 0 ≤ A) (v : ℕ) : 0 ≤ d.fee A v := by
  have hν := d.sizes.hν
  unfold fee
  positivity

theorem fee_le (hh : 0 < d.η) (ha : 0 ≤ A) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i ∈ d.P.S, 0 < f i → d.η * k d.N v ≤ D ∧
      d.P.avg f * (D*d.C.ν) ≤ A * d.P.avg g) :
    d.P.avg f ≤ d.fee A v * d.P.avg g := by
  have hnn : 0 ≤ d.P.avg g := (d.P.const 0).symm.le.trans (d.P.mono fun i _ => hg i)
  by_cases hf : 0 < d.P.avg f
  · have he : ∃ i ∈ d.P.S, 0 < f i := by
      by_contra! h'
      exact hf.not_ge ((d.P.mono h').trans (d.P.const 0).le)
    obtain ⟨i,hi,hi'⟩ := he
    obtain ⟨hD,hp⟩ := h i hi hi'
    have hk : (0:ℝ) < k d.N v := by exact_mod_cast k_pos d.N v
    have hν := d.sizes.hν
    rw [fee, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < d.η * k d.N v * d.C.ν)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hν.le) hf.le).trans hp
  · exact (not_lt.mp hf).trans (mul_nonneg (d.fee_nn hh ha v) hnn)

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Law.piece_le
#print axioms Traffic.V2.Law.le_piece
#print axioms Traffic.V2.Dyadic.Data.fee_nn
#print axioms Traffic.V2.Dyadic.Data.fee_le
