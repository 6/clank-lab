import Older

/-! Split the later sum in the original obligation. Only the
nearby part of the moving block still needs a separate estimate. -/
namespace Traffic.V2.Dyadic.Data
open Finset Real DyadLaw Schedule Margins ExRoads
open scoped Classical
noncomputable section
variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)

def nearby (e : Keys.Label d.g.m) (i : Fin d.g.m) :=
  e.1 < i ∧ block d.C.D (k d.N w.1) i = block d.C.D (k d.N w.1) e.1 ∧
    ((i.val - e.1.val : ℕ) : ℝ) < d.η * k d.N w.1

def nearCost :=
  ∑ e ∈ E d.C x, keep d.C (d.B w) x e *
    ∑ i, if d.nearby w e i then d.laterAt Y w x e i else 0

theorem later_parts (e : Keys.Label d.g.m) (i : Fin d.g.m) :
    (if e.1 < i then d.laterAt Y w x e i else 0) =
    (if older d.C (d.B w) i e then d.laterAt Y w x e i else 0) +
    (if d.distant w e i then d.laterAt Y w x e i else 0) +
    (if d.nearby w e i then d.laterAt Y w x e i else 0) := by
  have ho : older d.C (d.B w) i e ↔
      block d.C.D (k d.N w.1) e.1 < block d.C.D (k d.N w.1) i := Iff.rfl
  by_cases hi : e.1 < i
  · have hb : block d.C.D (k d.N w.1) e.1 ≤ block d.C.D (k d.N w.1) i :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hi.le d.C.D)
    rcases hb.eq_or_lt with he|he
    · rcases le_or_gt (d.η * k d.N w.1) ((i.val - e.1.val : ℕ) : ℝ) with h|h
      · simp [ho, distant, nearby, hi, he, h, not_lt.mpr h]
      · simp [ho, distant, nearby, hi, he, h, not_le.mpr h]
    · simp [ho, distant, nearby, hi, he, he.ne']
  · have hn := mt (older_site d.C (d.B w) i (e := e)) hi
    simp [hn, distant, nearby, hi]

theorem later_split :
    (∑ j ∈ range (path d.C (d.B w) x).count, (path d.C (d.B w) x).future Y.price j) =
      d.oldCost Y w x + d.farCost Y w x + d.nearCost Y w x := by
  rw [later_sum, oldCost, farCost, nearCost, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
  exact congrArg (_ * ·) (sum_congr rfl fun i _ => d.later_parts Y w x e i)

def laterFee (K L : ℕ) (t : ℝ) :=
  d.C.τ * bufferBound K L (base t) t + (d.factor (2*exp 4) * d.bound K L t +
    d.allPairs.card * (d.penalty K L t * d.errorRate))

variable {K J L : ℕ} {c a t A ε : ℝ}

theorem later_of_near (hf : fineClock d.C) (hs : d.screens K J)
    (r : d.MarginsOK K J L c a t) (hh : 0 < d.η) (hr : d.screen.high = d.hot)
    (hK : A+1 < d.clip * d.C.ν) (hk : d.κ * ((d.g.m:ℝ)+1) * d.C.ν ≤ 1)
    (ho : d.OffsetRange A)
    (ht : A + log (4*d.C.τ / d.δ^2) + d.C.ν + d.δ^2 ≤ log d.δ)
    (h : ∀ P, Charges d.g P →
      d.draw.dist.avg (fun u => d.nearCost ⟨fun _ => 0,P⟩ u.1 u.2) ≤ ε) :
    d.sample.Later (d.laterFee K L t + ε) := by
  apply d.draw.mix.later
  intro P hp
  let Z : Prices d.g.m := ⟨fun _ => 0,P⟩
  have he := d.farCost_mean hp hf hs r hh hr hK hk ho ht
  have hu : d.draw.dist.avg (fun u => d.oldCost Z u.1 u.2) ≤
      d.C.τ * bufferBound K L (base t) t :=
    le_trans (d.draw.dist.mono (g := fun _ => d.C.τ * bufferBound K L (base t) t)
      (fun u hm => d.old_bound hp.toTests (mem_sigma.mp hm).1 hs ho hK r u.2))
      (d.draw.dist.const _).le
  refine le_trans ?_ (add_le_add (add_le_add hu he) (h _ hp))
  rw [← Law.add, ← Law.add]
  apply d.draw.dist.mono
  intro u _
  exact (d.later_split Z u.1 u.2).le

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.later_split
#print axioms Traffic.V2.Dyadic.Data.later_of_near
