import Bridge

/- The two analytic obligations are confined to
   a putative counterexample. The height and torus are chosen jointly. -/
namespace Potts
variable {d q N : Nat} {t : Odds}

/-- Exact conditional colour inequality, without replacing the denominator
    by a geometric mean. -/
def RowBound (d q : Nat) (t : Odds) : Prop :=
  ∀ a tail, (a :: tail).length = q → (a :: tail).sum = 2*d →
    125*q*a ≤ 2*d*(125+q) →
    100*2*d*t.u * localWeight d t a ≤
      99*(t.u+t.v) * ((a :: tail).map (localWeight d t)).sum

theorem row_of_branch (hq : 3 ≤ q) (hb : Branch d q t) : RowBound d q t := by
  intro a tail hl he ha
  have hm := natMean ((a :: tail).map (localWeight d t))
  rw [List.length_map, hl] at hm
  exact softNumerical hq (by rw [List.sum_cons] at he; omega) ha hb
    (rowProduct hq _ hl he) hm

/-- This is also necessary for a bound valid on all abstract slices.
    Take a single row with unit multiplicity and no surplus. -/
theorem row_iff_slices : RowBound d q t ↔
    ∀ X Y, Sliced d q t X Y → 100*2*d*t.u * X ≤ 99*(t.u+t.v) * Y := by
  constructor
  · intro h X Y hxy
    induction hxy with
    | empty => simp
    | @add X Y a ns w _ hl he ha ih =>
      rw [Nat.mul_add, Nat.mul_add]
      apply Nat.add_le_add ih
      rw [Nat.mul_left_comm, Nat.mul_left_comm (99*_)]
      exact Nat.mul_le_mul_left _ (h a ns hl he ha)
  · intro h a ns hl he ha
    simpa using h _ _ (.add ns 1 (.empty 0) hl he ha)

def AtRisk (d q : Nat) (t : Odds) : Prop :=
  Small d q t ∧ t.u+t.v ≤ 2*d*t.u

/-- Only the simultaneous pack estimates at one useful pair (k,N) are
    needed for each comparison cutoff. D is paid once per centre.
    M absorbs a common loss up to the full budget of the fork argument. -/
def PackBudget (d q : Nat) (t : Odds) : Prop :=
  ∀ (c : Nat) (cut : Nat → Nat), ∃ k N D M : Nat,
    c*M < 2^bits d k * mass d q t N (fun _ => True) ∧
    cut k ≤ N ∧ 2*R d k < N ∧ SkipFits d D ∧ PackedAt d q t k N D M

structure Estimates (d q : Nat) : Prop where
  pressure : ∀ t, AtRisk d q t → RowBound d q t
  domination : ∀ t, AtRisk d q t → RowBound d q t → PackBudget d q t

theorem estimates_of_original (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (pressure : ∀ t, Small d q t → Branch d q t)
    (domination : ∀ t : Odds, t.u+t.v ≤ 2*d*t.u → Small d q t →
      ∀ k, ∃ M : Nat, ∀ N ≥ M, Sparse d q t k N) : Estimates d q := by
  refine ⟨fun t ha => row_of_branch hq (pressure t ha.1), ?_⟩
  intro t ha _ c cut
  obtain ⟨M,hM⟩ := domination t ha.2 ha.1 c
  let N := M + cut c + 2*R d c + 1
  refine ⟨c, N, 2^(d/125000), mass d q t N (fun _ => True), ?_, by omega, by omega,
    fits_of_price (skipCost hd) tiltShort, hM _ (by omega)⟩
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (bits_gt hd c)))
    (mass_pos (by omega) t N)

theorem uniform_of_estimates (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (transfer : ∀ s t : Odds, s.u*t.v < t.u*s.v → RimTransfer d q s t)
    (slicing : ∀ t N, 0 < N → SiteLaw d q t N)
    (describe : ∀ k N, 2*R d k < N → Descriptions d q k N)
    (h : Estimates d q) : Claim d q := by
  intro s t hst ho n hn
  apply Nat.le_of_not_gt
  intro hfail
  obtain ⟨hl,c,lower⟩ := comparison_of_transfer hq (transfer s t hst) ho
  have ha : AtRisk d q t := ⟨⟨n,hn,hfail⟩,hl⟩
  have hr := h.pressure t ha
  have hh (k : Nat) := lower (R d k)
  let cut := fun k => Classical.choose (hh k)
  obtain ⟨k,N,D,M,hc,hN,hn',hD,hp⟩ := h.domination t ha hr c cut
  have hs : SiteBound d q t N := fun x H hx hH =>
    row_iff_slices.mp hr _ _ (slicing t N (by omega) x H hx hH)
  have hu := forkBudget (t := t) (N := N) hd k (zero d) (fun _ => True) 1 M (by
    intro xs hx
    simpa using pathsAt hd hD hs (bondPrice _ _ _ _) hp (describe k N hn') xs hx)
  simp only [Nat.one_mul, true_and] at hu
  have hlow := Classical.choose_spec (hh k) N hN
  exact Nat.not_le_of_gt hc (calc
    _ ≤ 2^bits d k * (c * mass d q t N (Cross (zero d) (R d k))) :=
      Nat.mul_le_mul_left _ hlow
    _ = c * (2^bits d k * mass d q t N (Cross (zero d) (R d k))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left c hu)

#print axioms row_iff_slices
#print axioms estimates_of_original
#print axioms uniform_of_estimates
end Potts
