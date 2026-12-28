import BoxPrice

/-! We may reduce the screen on the price side of the comparison, even
if that screen depends on the three sites that were just resampled. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Curl Response

variable {s : Params} {g : Grid} {Y : Prices g.m}
variable {i j k : Fin g.m} {x : Profile g.m} {a b c : ℕ}

def change (s : Params) (Y : Prices g.m) (x : Profile g.m) (i j : Fin g.m) :=
  delta i s.τ (fun y => Y.price y j) x

def Levels (s : Params) (g : Grid) := ∀ l : ℕ, 1 ≤ l → l ≤ s.L → s.p l ∈ g.S

theorem paid_of_r (h : s.r a ≠ 0) : s.Paid a := by
  by_contra hn
  exact h (by simpa only [outerW, one_mul] using (s.outer_off (fun _ => 1) hn).1)

theorem bump_has (hg : s.Levels g) (hx : g.has x) (hi : x i = s.p a) (ha : s.Paid a) :
    g.has (x + bump i s.τ) := by
  have := s.interior ha
  intro t
  by_cases h : t = i
  · subst t
    simpa only [Pi.add_apply, bump, ↓reduceIte, hi, s.succ]
      using hg (a+1) (by omega) (by omega)
  · simpa [bump, h] using hx t

theorem fwd (ht : Tests g Y) (hg : s.Levels g) (hx : g.has x)
    (hi : x i = s.p a) (ha : s.r a ≠ 0) (hij : i < j) : 0 ≤ s.change Y x i j :=
  sub_nonneg.mpr (forward_tie ht hx (bump_has hg hx hi (paid_of_r ha)) s.ht.le hij)

theorem rev (ht : Tests g Y) (hg : s.Levels g) (hx : g.has x)
    (hk : x k = s.p c) (hc : s.r c ≠ 0) (hjk : j < k) : s.change Y x k j ≤ 0 :=
  sub_nonpos.mpr (reverse_tie ht hx (bump_has hg hx hk (paid_of_r hc)) s.ht.le hjk)

theorem mono (ht : Tests g Y) (hg : s.Levels g) (hx : g.has x)
    (hi : x i = s.p a) (hk : x k = s.p c) (ha : s.r a ≠ 0) (hc : s.r c ≠ 0)
    (hik : i < k) (hj : j < i ∨ k < j) : s.change Y x i j ≤ s.change Y x k j :=
  sub_le_sub (compare_tie ht (bump_has hg hx hi (paid_of_r ha))
    (bump_has hg hx hk (paid_of_r hc)) s.ht.le hik hj) le_rfl

theorem force_nn (ht : Tests g Y) (hg : s.Levels g) (hx : g.has x)
    (hi : x i = s.p a) (hk : x k = s.p c) (hij : i < j) (hjk : j < k) (b : ℕ) :
    0 ≤ s.force a b c (s.change Y x i j - s.change Y x k j) := by
  by_cases ha : s.r a = 0
  · simp [force, ha]
  by_cases hc : s.r c = 0
  · simp [force, hc]
  have hb : 0 ≤ s.b b := θ_nonneg (s.p_nn _)
  exact mul_nonneg (mul_nonneg (mul_nonneg (s.r_unit a).1 hb) (s.r_unit c).1)
    (sub_nonneg.mpr ((rev ht hg hx hk hc hjk).trans (fwd ht hg hx hi ha hij)))

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.mono
#print axioms Traffic.V2.LevelWeights.Params.force_nn
