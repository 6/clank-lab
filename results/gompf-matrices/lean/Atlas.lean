import Cells
namespace Gompf.Gram
namespace Finite

variable {p b : M} {f : Flag} {n : Int} {out : Flag → Prop}

theorem Local.transport (a : Local b out) (e : Sim p b) : Local p out := by
  have et := simTrace e
  have eq : N p = N b := by unfold N; rw [et]
  have small {s : Flag} {g : Int} (h : Small p s g) : Small b s g := by
    refine ⟨simIndex e h.1,h.2.1,?_⟩
    unfold Limit; rw [←eq]; exact h.2.2
  refine ⟨eq.symm ▸ a.low,eq.symm ▸ a.high,sim_dual (simRev e) a.dual,
    fun i d => a.closed (simIndex e i) (by rw [←eq]; exact d),
    fun h => a.one (small h),?_⟩
  intro s h r
  apply a.three (small h)
  unfold ReverseThree; rw [←et]; exact r

def flipped (out : Flag → Prop) (s : Flag) :=
  ∀ r, 1 ≤ r.r → r.r ≤ r.d → Partner r s → out r

theorem unflip (h : CS p) (a : Local (reflect p) (flipped out)) : Local p out := by
  have eq := refl_N h
  have d := refl_dual (refl_cs h) a.dual
  rw [reflect_twice h] at d
  refine ⟨eq ▸ a.low,eq ▸ a.high,d,?_,?_,?_⟩
  · intro s i k
    obtain ⟨t,m⟩ := partner h i
    exact a.closed (m.index h i) (by rw [m.eq,eq]; exact k) s i.1 i.2.1 m
  · intro s i k
    obtain ⟨t,m⟩ := partner h i.1
    exact a.one (m.small h i) (m.mark k)
  · intro s i k
    obtain ⟨t,m⟩ := partner h i.1
    exact a.three (m.small h i) (m.reverse h k)

/-- Closure certificate indexed by pairs, with signed trace before reflection. -/
structure Atlas (out : Flag → Prop) : Prop where
  root : out ⟨104,141⟩
  check : ∀ f t, out f → 1 ≤ f.r → f.r ≤ f.d → CS (canonical f t) →
    max t (5-t) ≤ 30000 →
    70 ≤ max t (5-t) ∧
    (if 5-t ≤ t then Cell f t out
     else ∃ s, Partner f s ∧ Cell s (5-t) (flipped out))

theorem Atlas.localize (a : Atlas out) (hf : out f) (has : Has p f) (hi : N p ≤ 30000) :
    Local p out := by
  have e := canonicalForm has
  have d := simCS e has.1
  have dr := has.2.1
  have dh := has.2.2.1
  obtain ⟨lo,c⟩ := a.check _ _ hf dr dh d hi
  unfold N at hi
  split at c
  · exact (c.localize d (by omega) (by omega) (by omega)).transport e
  · obtain ⟨s,m,k⟩ := c
    have eh := canonicalForm (show Has (reflect p) s from ⟨refl_cs has.1,m.index has.1 has.2⟩)
    rw [refl_tr has.1] at eh
    apply unflip has.1
    exact (k.localize (simCS eh (refl_cs has.1)) (by rw [m.eq]; omega)
      (by omega) (by omega)).transport eh

end Finite
namespace Finite

variable {p b : M} {f : Flag} {out : Flag → Prop}

theorem start : Has X ⟨104,141⟩ := by
  refine ⟨by unfold CS; decide,by decide,by decide,e₁,⟨0,-1,0⟩,
    ⟨e₁,by decide⟩,⟨⟨0,-1,0⟩,by decide⟩,by decide,by decide,?_⟩
  intro w
  exact ⟨-w.z,by simp [mv,dot,X]; omega⟩

theorem step_bound (r : Ray p b f) (i : N b ≤ 30000) (e : tr p ≠ tr b) :
    f.d ≤ 30000+N p-5 := by
  unfold N at *
  rcases Int.lt_or_gt_of_ne e with u|u
  · have := Int.le_of_dvd (by omega : 0 < tr b - tr p) r.2.2
    omega
  · have := Int.le_of_dvd (by omega : 0 < tr p - tr b) (back r).2.2
    omega

theorem Atlas.reach (a : Atlas out) (c : Core p) : Local p out := by
  induction c with
  | root => exact a.localize a.root start (by decide)
  | sim _ e ih => exact ih.transport (simRev e)
  | @move A B f _ r hi ih =>
    by_cases e : tr A = tr B -- same trace can use similarity without bounding the modulus
    · exact ih.transport (simRev (same r e))
    · exact a.localize (ih.closed r.1.2 (step_bound r hi e)) r.2.1 hi

theorem Atlas.estimates (a : Atlas out) : Estimates :=
  ⟨fun c => ⟨(a.reach c).low,(a.reach c).high⟩,
   fun c => (a.reach c).dual,fun c => (a.reach c).one,fun c => (a.reach c).three⟩

theorem obstruction (a : Atlas out) : Claim := main_of_estimates a.estimates
#print axioms obstruction

end Finite
end Gompf.Gram
