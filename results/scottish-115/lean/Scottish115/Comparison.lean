import Scottish115.Core

/-! Both signed steps agree off a fixed closed set. On that set their images
can differ only within a single small ball. -/

noncomputable section
namespace Scottish115

variable {X Z : Type*} [MetricSpace X] [TopologicalSpace Z]
    {T B G : X ≃ₜ X} {P a r : ℝ}

theorem D_lt [CompactSpace X] (hr : 0 < r)
    (h : ∀ x b, dist (move T b x) (move G b x) < r) : D T G < r := by
  rw [D, Prod.dist_eq]
  exact max_lt ((ContinuousMap.dist_lt_iff hr).mpr (fun x => h x true))
    ((ContinuousMap.dist_lt_iff hr).mpr (fun x => h x false))

namespace Tubes
variable {A : Tubes T P Z}

def central (A : Tubes T P Z) : Set X := {x | ∃ s z, |s| ≤ 2 ∧ x = A.ψ s z}

theorem central_closed [CompactSpace Z] (A : Tubes T P Z) : IsClosed A.central := by
  have he : A.central = (fun v : ℝ × Z => A.ψ v.1 v.2) ''
      (Set.Icc (-2) 2 ×ˢ Set.univ) := by
    ext x
    constructor
    · rintro ⟨s, z, hs, rfl⟩
      exact ⟨(s,z), ⟨abs_le.mp hs, Set.mem_univ z⟩, rfl⟩
    · rintro ⟨⟨s,z⟩, ⟨hs,_⟩, rfl⟩
      exact ⟨s,z, abs_le.mpr hs, rfl⟩
  rw [he]
  exact ((isCompact_Icc.prod isCompact_univ).image A.chart).isClosed

def Near (A : Tubes T P Z) (p q : X) (r : ℝ) : Prop :=
  ∀ z, ∃ m, (m = p ∨ m = q) ∧ ∀ s, |s| ≤ 2 → dist (A.ψ s z) m < 2*r

theorem Near.disjoint {p q : X} (hn : A.Near p q r) (hr : 0 < r)
    {K : Set X} (hK : ∀ x ∈ K, 4*r ≤ dist x p ∧ 4*r ≤ dist x q) :
    ∀ x ∈ K, x ∉ A.central := by
  rintro x hx ⟨s, z, hs, rfl⟩
  obtain ⟨m, he, hm⟩ := hn z
  rcases he with rfl | rfl <;> linarith [hm s hs, (hK _ hx).1, (hK _ hx).2]

theorem discrepancy (hP : 32 < P) (ha : 0 < a) (ha' : a < 1/4)
    (hf : A.Fast G) (hb : A.Slow B a) (x : X) (b : Bool) :
    move (conjugate T B) b x = move G b x ∨
      (x ∈ A.central ∧ ∃ t u z, |t| ≤ 2 ∧ |u| ≤ 2 ∧
        move (conjugate T B) b x = A.ψ t z ∧ move G b x = A.ψ u z) := by
  by_cases hx : A.Away x
  · left
    rw [move_conjugate, hb.1 _ hx.outside, hf.1 _ hx b, B.symm_apply_eq,
      hb.1 _ (hx.move b).outside]
  unfold Away at hx
  push Not at hx
  obtain ⟨s, z, rfl⟩ := hx
  obtain ⟨v, hv, hmod⟩ := window_rep (by linarith : 0 < P) s
  rw [A.eq_time hmod z, hf.2]
  obtain ⟨t, ht, hclock, hcase⟩ := clock_step hP (A.bounds z) ha ha' hv b
  have he : move (conjugate T B) b (A.ψ v z) = A.ψ t z := by
    rw [move_conjugate, B.symm_apply_eq, hb.2 _ _ hv, A.shift, hb.2 _ _ ht]
    exact (A.eq_time hclock z).symm
  rcases hcase with heq | ⟨hv', ht', hu'⟩
  · exact Or.inl (he.trans (A.eq_time heq z))
  · exact Or.inr ⟨⟨v, z, hv', rfl⟩, t, _, z, ht', hu', he, rfl⟩

theorem comparison [CompactSpace X] {p q : X} (hP : 32 < P) (hr : 0 < r)
    (hn : A.Near p q r) (ha : 0 < a) (ha' : a < 1/4)
    (hf : A.Fast G) (hb : A.Slow B a) :
    D (conjugate T B) G < 4*r ∧
    ∀ x ∉ A.central, ∀ b, move (conjugate T B) b x = move G b x := by
  constructor
  · apply D_lt (by linarith)
    intro x b
    rcases discrepancy hP ha ha' hf hb x b with h | ⟨_, t, u, z, ht, hu, he, he'⟩
    · rw [h, dist_self]
      linarith
    · obtain ⟨m, _, hm⟩ := hn z
      rw [he, he']
      linarith [hm t ht, hm u hu, dist_triangle_right (A.ψ t z) (A.ψ u z) m]
  · intro x hx b
    exact (discrepancy hP ha ha' hf hb x b).resolve_right (fun h => hx h.1)

end Tubes
end Scottish115
