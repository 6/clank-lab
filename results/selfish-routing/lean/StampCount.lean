import BlockOrder

/-! The number of active stamps is bounded by the length of
one running interval divided by the mesh, plus one. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real
open scoped Classical

theorem int_count (s : Finset ℤ) {A B c : ℝ} (hc : 0 < c)
    (hs : ∀ z ∈ s, A ≤ z*c ∧ z*c ≤ B) :
    s.card * c ≤ |B-A| + c := by
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let u := s.min' h
  let v := s.max' h
  have hl : u ∈ s := min'_mem s h
  have hr : v ∈ s := max'_mem s h
  have hle : u ≤ v := min'_le s v hr
  have he : s ⊆ Icc u v := fun z hz => mem_Icc.mpr ⟨min'_le _ _ hz,le_max' _ _ hz⟩
  have hcard : (s.card:ℝ) ≤ (v:ℝ) + 1 - u := by
    have h' := card_le_card he
    rw [Int.card_Icc] at h'
    have hy : (s.card:ℤ) ≤ v + 1 - u := by omega
    exact_mod_cast hy
  apply (mul_le_mul_of_nonneg_right hcard hc.le).trans
  linarith only [(hs u hl).1,(hs v hr).2,le_abs_self (B-A)]

variable (d : Data) (k j B : ℕ)
def liveKeys := (d.stamps j).filter (d.running k j B)
def span := |Schedule.h d.C - (log d.δ - d.δ^2)| + d.C.ν

variable {d k B}
theorem fits.count (h : d.fits k B) (hk : 0 < k) :
    (d.liveKeys k j B).card * d.C.ν ≤ d.span := by
  let i := d.atSlot k B 0
  let t := (j:ℝ)*d.C.ν*i.val
  have hi : d.inBlock k B i := (h.read hk).1
  have he : d.span = |(Schedule.h d.C+t) - (log d.δ - d.δ^2+t)| + d.C.ν := by
    rw [add_sub_add_right_eq_sub,span]
  rw [he]
  refine int_count _ d.sizes.hν ?_
  intro z hz
  have h' := (mem_filter.mp hz).2 i hi
  exact ⟨le_sub_iff_add_le.mp h'.1,sub_le_iff_le_add.mp h'.2⟩

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.int_count
#print axioms Traffic.V2.Dyadic.Data.fits.count
