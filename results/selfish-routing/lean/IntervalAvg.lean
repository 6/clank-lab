import ForwardInterval
import Crossing
import Fee

/-! Apply the weighted comparison to the distribution used for
an entire site. Outside the full interval the charge can only fall. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real
open scoped Classical
noncomputable section
variable {d : Data} {q : ℤ} {l D : ℕ} {p : ℝ}

theorem Interval.avg (h : d.Interval q l D p) {G : ℕ → Prop}
    {f g : ℕ → ℝ} {Δ : ℝ} (hp : 0 < p) (hΔ : 0 ≤ Δ)
    (mono : Monotone G) (hn : ∀ u, 0 ≤ g u)
    (hf : ∀ u ∈ d.P.S, 0 < f u → (u:ℤ) ∈ Ico (q-d.width l) q ∧ G u)
    (hc : ∀ u, f u ≤ p * Δ)
    (hg : ∀ u : ℕ, (u:ℤ) ∈ Ico (q-D) q → G u → d.C.τ*Δ ≤ g u) :
    d.P.avg f * (D*d.C.ν) ≤ 2 * exp 4 * d.P.avg g := by
  let full := Ico (q.toNat - (d.width l).toNat) q.toNat
  let tail := Ico (q.toNat - D) q.toNat
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.large
  have h₄ := h.fits
  have hs : full ⊆ d.P.S := by
    intro i hi
    obtain ⟨_,hu⟩ := mem_Ico.mp hi
    change i ∈ range (2*d.clip+1)
    exact mem_range.mpr (by omega)
  have ht : tail ⊆ full := Ico_subset_Ico (by omega) le_rfl
  have hfull : d.P.avg f ≤ ∑ i ∈ full.filter G, d.P.μ i * p * Δ := by
    simp only [mul_assoc]
    apply d.P.le_piece ((filter_subset G full).trans hs) _ (fun i _ => hc i)
    intro i hi hpos
    obtain ⟨hband,hG⟩ := hf i hi hpos
    obtain ⟨hl,hu⟩ := mem_Ico.mp hband
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hG⟩
  have htail : (∑ i ∈ tail.filter G, d.P.μ i * g i) ≤ d.P.avg g :=
    d.P.piece_le ((filter_subset G tail).trans (ht.trans hs)) hn
  have hν := d.sizes.hν
  refine (mul_le_mul_of_nonneg_right hfull (by positivity : 0 ≤ (D:ℝ)*d.C.ν)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * exp 4)))
  refine forward_charge h.dist h.fits (by omega) hp d.sizes.ht hν hΔ h.short h.long
    (fun _ _ _ _ hle => mono hle) (fun i hi => d.P.prob i (hs hi)) h.mass ?_
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  exact hg i (mem_Ico.mpr ⟨by omega,by omega⟩)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Interval.avg
