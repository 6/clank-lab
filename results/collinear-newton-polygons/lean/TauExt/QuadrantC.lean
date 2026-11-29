import TauExt.InputsC

namespace TauNewton

private theorem wt_signedC (σ : Bool × Bool) (w p : PointC) :
    wt w p = signedC σ.1 w.1 * signedC σ.1 p.1 +
      signedC σ.2 w.2 * signedC σ.2 p.2 := by
  obtain ⟨x, y⟩ := σ
  cases x <;> cases y <;> simp [wt, signedC]

private theorem eq_of_dominatesC {S : Finset PointC} {σ : Bool × Bool} {p q : PointC}
    (hp : ExposedInC S σ p) (hq : q ∈ S)
    (hx : signedC σ.1 q.1 ≤ signedC σ.1 p.1)
    (hy : signedC σ.2 q.2 ≤ signedC σ.2 p.2) : q = p := by
  obtain ⟨_, w, hwx, hwy, hmin⟩ := hp
  by_contra hne
  have hle : wt w q ≤ wt w p := by
    rw [wt_signedC σ w q, wt_signedC σ w p]
    exact add_le_add (mul_le_mul_of_nonneg_left hx hwx.le)
      (mul_le_mul_of_nonneg_left hy hwy.le)
  exact (not_lt_of_ge hle) (hmin q hq hne)

/-- Exposed points in one quadrant have distinct row keys and a triangular zero pattern. -/
theorem quadrantC (S T : Finset PointC) (σ : Bool × Bool)
    (hT : ∀ p ∈ T, ExposedInC S σ p) :
    Set.InjOn (fun p => signedC σ.1 p.1) (↑T : Set PointC) ∧
    ∀ p ∈ T, ∀ q ∈ T, signedC σ.1 p.1 < signedC σ.1 q.1 → (p.1, q.2) ∉ S := by
  constructor
  · intro p hp q hq hx
    have ep := hT p hp
    have eq := hT q hq
    rcases le_total (signedC σ.2 p.2) (signedC σ.2 q.2) with hy | hy
    · exact eq_of_dominatesC eq ep.1 hx.le hy
    · exact (eq_of_dominatesC ep eq.1 hx.ge hy).symm
  · intro p hp q hq hx hcross
    have ep := hT p hp
    have eq := hT q hq
    have hy : signedC σ.2 q.2 < signedC σ.2 p.2 := by
      apply lt_of_not_ge
      intro hy
      have h := eq_of_dominatesC eq ep.1 hx.le hy
      exact (ne_of_lt hx) (congrArg (fun z : PointC => signedC σ.1 z.1) h)
    have hne : (p.1, q.2) ≠ p := by
      intro he
      have he' := congrArg (fun z : PointC => z.2) he
      exact hy.ne (congrArg (signedC σ.2) he')
    obtain ⟨_, w, _, hwy, hmin⟩ := ep
    have hlt : wt w (p.1, q.2) < wt w p := by
      rw [wt_signedC σ w (p.1, q.2), wt_signedC σ w p]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hy hwy)
    exact (not_lt_of_ge hlt.le) (hmin _ hcross hne)

end TauNewton
