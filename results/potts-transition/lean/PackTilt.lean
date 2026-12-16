import StarPressure
import PackPrice

/- All exceptional centres use the same colour. -/
namespace Potts
open SliceFinite
open scoped Classical
variable {d q N : Nat} {t : Odds}

def SparseTilt (d q : Nat) (t : Odds) (hq : 0 < q) : Prop :=
  ∀ k n, ∃ N ≥ n, ∀ xs bs, Leaves (zero d) k xs → Pack xs bs →
    ListTilt d q t N hq bs ⟨0,hq⟩

private theorem zero_count (hq : 0 < q) (s : V d → Fin q) (x : V d)
    (h : Exceptional x (closedState N s)) :
    2*d*(125+q) < 125*q*colourCount N s x ⟨0,hq⟩ := by
  have e (y : V d) : (s (wrap N y) == (⟨0,hq⟩ : Fin q)) =
      ((s (wrap N y)).val == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Fin.ext_iff]
  simpa only [Exceptional, closedState, colourCount, e] using h

private theorem spin_only (bs : List (V d)) (f g : State d q)
    (he : ∀ x, (f x).1 = (g x).1) :
    (∀ x ∈ bs, Exceptional x f) ↔ (∀ x ∈ bs, Exceptional x g) := by
  simp only [Exceptional, he]

theorem paid (hd : 1000000000 ≤ d) (hq : 0 < q) (ha : AtRisk d q t)
    (bs : List (V d)) (hm : ListTilt d q t N hq bs ⟨0,hq⟩) :
    (2^(d/500000))^bs.length * mass d q t N (fun f => ∀ x ∈ bs, Exceptional x f)
      ≤ mass d q t N (fun _ => True) := by
  rw [mass_spins hq t _ (spin_only bs), mass_spins hq t _ (fun _ _ _ => Iff.rfl)]
  simp only [ite_true]
  exact @moment_tail _ _ _ _ _ _ _ _ hm (fun s => ∀ x ∈ bs, Exceptional x (closedState N s))
    (fun _ => Classical.propDecidable _)
    (fun s h => list_saving hd hq bs (fun x => colourCount N s x ⟨0,hq⟩)
      (fun x hx => zero_count hq s x (h x hx)))
    (blocks (blocks (blockGain ha)))

theorem budget_of_sparse (hd : 1000000000 ≤ d) (hq : 0 < q) (ha : AtRisk d q t)
    (hm : SparseTilt d q t hq) : PackBudget d q t := by
  intro c cut
  obtain ⟨N,hN,h⟩ := hm c (cut c + 2*R d c+1)
  refine ⟨c,N,2^(d/500000),mass d q t N (fun _ => True),?_,by omega,by omega,
    fits_of_price (skipCostWeak hd) tiltShort,?_⟩
  · exact Nat.mul_lt_mul_of_pos_right
      (Nat.lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (bits_gt hd c)))
      (mass_pos hq t N)
  · exact fun xs bs hx hb => paid hd hq ha bs (h xs bs hx hb)

theorem uniform_of_tilts (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (single : ∀ t, AtRisk d q t → SingleTilt d q t (by omega))
    (packs : ∀ t, AtRisk d q t → WorstRow d q t → SparseTilt d q t (by omega)) :
    Claim d q :=
  uniform_of_two hd hq (fun t ha => worst_of_single hd hq ha (single t ha))
    (fun t ha hw => budget_of_sparse hd (by omega) ha (packs t ha hw))

#print axioms budget_of_sparse
#print axioms uniform_of_tilts
end Potts
