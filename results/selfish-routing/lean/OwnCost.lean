import Later

/-! Express the original own charge on every site and level. The cutoff
already vanishes above the end of the path, so the index set can be fixed
before sampling any offsets. Preserve the sign of the price difference. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Schedule Finset Curl

variable (d : Data) (P : Profile d.g.m → Profile d.g.m)
  (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)

def ownTerm (e : Keys.Label d.g.m) : ℝ :=
  keep d.C (d.B w) x e *
    (e.2 * d.C.τ * priceStep d.C (d.B w) x P e e.1)

def sites : Finset (Fin d.g.m) := univ.filter (fun i => d.C.D ≤ i.val)

def ownCost : ℝ := ∑ i ∈ d.sites, ∑ l ∈ Icc 2 d.C.L, d.ownTerm P w x (i,l)

theorem own_split (hf : fineClock d.C) :
    (∑ j ∈ range (path d.C (d.B w) x).count, (path d.C (d.B w) x).charge P j) =
      d.ownCost P w x := by
  rw [own_sum, ownCost, ← sum_product']
  refine Eq.trans (sum_congr (s₂ := E d.C x) (g := d.ownTerm P w x) rfl ?_) ?_
  · intro e he
    rw [beforeKey_self (d.B w) he hf.1 hf.2 d.sizes.toRegular, sub_add_cancel]
    rfl
  refine sum_subset (filter_subset _ _) ?_
  intro e he h
  have hy := mt (fun h' => mem_filter.mpr ⟨he,h'⟩ : y d.C x e ≤ Schedule.h d.C →
    e ∈ E d.C x) h
  have ht : ¬ y d.C x e ≤ Schedule.h d.C - 2*d.C.δ^2 :=
    fun h' => hy (h'.trans (sub_le_self _ (by positivity)))
  simp [ownTerm, keep, Set.mem_Icc, ht]

theorem own_of_cost {ε : ℝ} (hf : fineClock d.C)
    (h : ∀ F, Charges d.g F →
      d.draw.dist.avg (fun u => d.ownCost F u.1 u.2) ≤ ε) : d.sample.Own ε := by
  apply d.draw.mix.own
  intro F hp
  refine le_trans ?_ (h F hp)
  apply d.draw.dist.mono
  exact fun u _ => (d.own_split F u.1 u.2 hf).le

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.own_split
#print axioms Traffic.V2.Dyadic.Data.own_of_cost
