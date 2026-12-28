import Bsplit
import ForceSign

/-! Read the weighted cut at a site of an increasing list of grid coordinates.
Only sites with positive response need a sign or comparison. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset

variable {g : Grid}

/-- Weighted change between the nearest selected sites on either side of j. -/
def nearest (s : Params) (x : ℕ → ℕ) (Y : Prices g.m) (p : Profile g.m)
    (e : ℕ → Fin g.m) (n j : ℕ) : ℝ :=
  Bsplit.B (s.r ∘ x) (fun i => s.change Y p (e i) (e j)) 0 j n

variable {s : Params} {Y : Prices g.m} {p : Profile g.m}
  {e : ℕ → Fin g.m} {x : ℕ → ℕ} {n j : ℕ}
  (ht : Tests g Y) (hg : s.Levels g) (hp : g.has p)
  (he : StrictMonoOn e (Set.Iio n)) (hx : ∀ i < n, p (e i) = s.p (x i))
  (hj : j < n)

include ht hg hp he hx hj

private theorem nearest_left (a : ℕ) (ha : a ∈ Ico 0 j) (hr : 0 < (s.r ∘ x) a) :
    0 ≤ s.change Y p (e a) (e j) := by
  have haj := (mem_Ico.mp ha).2
  have han := haj.trans hj
  exact fwd ht hg hp (hx a han) hr.ne' (he han hj haj)

private theorem nearest_right (b : ℕ) (hb : b ∈ Ico (j + 1) n) (hr : 0 < (s.r ∘ x) b) :
    s.change Y p (e b) (e j) ≤ 0 := by
  obtain ⟨hjb, hbn⟩ := mem_Ico.mp hb
  exact rev ht hg hp (hx b hbn) hr.ne' (he hj hbn (Nat.lt_of_succ_le hjb))

private theorem nearest_mono {a b : ℕ} (ha : 0 < (s.r ∘ x) a) (hb : 0 < (s.r ∘ x) b)
    (hab : a ≤ b) (hbn : b < n) (hside : j < a ∨ b < j) :
    s.change Y p (e a) (e j) ≤ s.change Y p (e b) (e j) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have han := hab.trans hbn
  exact mono ht hg hp (hx a han) (hx b hbn) ha.ne' hb.ne' (he han hbn hab)
    (hside.imp (fun h => he hj han h) (fun h => he hbn hj h))

theorem nearest_nonneg : 0 ≤ s.nearest x Y p e n j :=
  Bsplit.B_nonneg (R := s.r ∘ x) (d := fun a => s.change Y p (e a) (e j))
    (fun a _ => s.r_unit (x a))
    (nearest_left ht hg hp he hx hj) (nearest_right ht hg hp he hx hj)

theorem nearest_forward {i : ℕ} (hij : i < j) (hi : s.r (x i) = 1)
    (hs : ∃ k > j, k < n ∧ s.r (x k) = 1) :
    s.change Y p (e i) (e j) ≤ s.nearest x Y p e n j := by
  obtain ⟨k, hjk, hkn, hk⟩ := hs
  refine Bsplit.forward (R := s.r ∘ x) (d := fun a => s.change Y p (e a) (e j))
    (fun a _ => s.r_unit (x a)) (nearest_left ht hg hp he hx hj)
    (nearest_right ht hg hp he hx hj) ?_ (i := i) (mem_Ico.mpr ⟨Nat.zero_le _, hij⟩) hi
    ⟨k, mem_Ico.mpr ⟨Nat.succ_le_of_lt hjk, hkn⟩, hk⟩
  intro a ha b hb hab
  have hbj := (mem_Ico.mp hb.1).2
  exact nearest_mono ht hg hp he hx hj ha.2 hb.2 hab (hbj.trans hj) (.inr hbj)

theorem nearest_reverse (hs : ∃ i < j, s.r (x i) = 1) {k : ℕ} (hjk : j < k) (hkn : k < n) :
    s.r (x k) * (-s.change Y p (e k) (e j)) ≤ s.nearest x Y p e n j := by
  obtain ⟨i, hij, hi⟩ := hs
  refine Bsplit.reverse (R := s.r ∘ x) (d := fun a => s.change Y p (e a) (e j))
    (fun a _ => s.r_unit (x a)) (nearest_left ht hg hp he hx hj)
    (nearest_right ht hg hp he hx hj) ?_ ⟨i, mem_Ico.mpr ⟨Nat.zero_le _, hij⟩, hi⟩
    (k := k) (mem_Ico.mpr ⟨Nat.succ_le_of_lt hjk, hkn⟩)
  intro a ha b hb hab
  exact nearest_mono ht hg hp he hx hj ha.2 hb.2 hab (mem_Ico.mp hb.1).2
    (.inl (Nat.lt_of_succ_le (mem_Ico.mp ha.1).1))

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.nearest_nonneg
#print axioms Traffic.V2.LevelWeights.Params.nearest_forward
#print axioms Traffic.V2.LevelWeights.Params.nearest_reverse
