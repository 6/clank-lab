import EventList

/-! Costs of affecting a later block. Before the block is
entered its price changes are all nonnegative and its slope
is still τ. Sum before applying any price bound. -/
namespace Traffic.V2
open Finset Curl Margins
open scoped Classical
noncomputable section

theorem sum_initial {n : ℕ} (f : ℕ → ℝ) (I : ℕ → Prop) [DecidablePred I]
    (hi : ∀ j < n, I j → ∀ l < j, I l)
    {H : ℝ} (hc : ∀ j ≤ n, f j ≤ H) :
    (∑ j ∈ range n, if I j then f (j+1) - f j else 0) ≤ H - f 0 := by
  induction n with
  | zero => simpa using hc 0 le_rfl
  | succ n ih =>
    by_cases hn : I n
    · have hm : ∀ j ∈ range (n+1), I j := by
        intro j hj
        rcases Nat.lt_succ_iff.mp (mem_range.mp hj) |>.eq_or_lt with e|e
        · exact e.symm ▸ hn
        · exact hi n (by omega) hn j e
      rw [sum_congr rfl (g := fun j => f (j+1) - f j)
        (fun j hj => ite_eq_left_iff.mpr (fun h => (h (hm j hj)).elim)), sum_range_sub]
      linarith [hc _ le_rfl]
    · rw [sum_range_succ, ite_eq_right hn, add_zero]
      exact ih (fun j hj => hi j (by omega)) (fun j hj => hc j (by omega))

namespace Schedule
variable {g : Grid} {α : Type} (C : Config g α) (B : Stage)
    (x : Fin g.m → α) (i : Fin g.m)

def older (e : Keys.Label g.m) := block C.D B.k e.1 < block C.D B.k i

theorem older_site {e : Keys.Label g.m} (h : older C B i e) : e.1 < i := by
  by_contra! he
  exact h.not_ge (Nat.div_le_div_right (Nat.sub_le_sub_right he C.D))

theorem older_slope {e : Keys.Label g.m} (h : older C B i e) :
    beforeKey C B x e i = C.τ := by
  have hi : C.D ≤ i.val := by
    by_contra! ht
    simp [older, block, Nat.sub_eq_zero_of_le ht.le] at h
  have hem : (E C x).filter (fun c => c.1 = i ∧
      Keys.key C.D B.k (y C x) B.v c < Keys.key C.D B.k (y C x) B.v e) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro c _ hc
    have he := (Keys.before ..).mp hc.2
    have hl : block C.D B.k c.1 ≤ block C.D B.k e.1 :=
      he.elim (fun hh => hh.le) (fun hh => hh.1.le)
    exact h.not_ge (hc.1 ▸ hl)
  simp [beforeKey, hem, start, not_lt.mpr hi]

theorem older_sum (P : Profile g.m → Profile g.m) {H : ℝ}
    (hc : ∀ j ≤ (path C B x).count, P ((path C B x).row j) i ≤ H) :
    (∑ e ∈ E C x, if older C B i e then priceStep C B x P e i else 0) ≤
      H - P (start C B) i := by
  let L := steps C B x
  let I := fun j => older C B i (Stairs.label g L j)
  have hi : ∀ j < L.length, I j → ∀ l < j, I l := by
    intro j hj ha l hl
    have h : L.Pairwise (fun e b => Keys.key C.D B.k (y C x) B.v e <
        Keys.key C.D B.k (y C x) B.v b) := Keys.ordered ..
    have e := (Keys.before ..).mp ((List.pairwise_iff_getElem.mp h) l j (hl.trans hj) hj hl)
    have hm := show block C.D B.k L[l].1 ≤ block C.D B.k L[j].1 from
      e.elim (fun h => h.le) (fun h => h.1.le)
    unfold I at *
    rw [Stairs.label_eq g L (hl.trans hj)]
    rw [Stairs.label_eq g L hj] at ha
    exact hm.trans_lt ha
  have hh := sum_initial (fun j => P ((path C B x).row j) i) I hi hc
  rw [Walk.first] at hh
  refine le_trans ?_ hh
  unfold priceStep
  rw [← sum_rows C B x (fun e p => if older C B i e then
    delta e.1 C.τ (fun q => P q i) p else 0)]
  refine sum_le_sum fun j _ => ?_
  rw [Walk.next]
  exact le_rfl


open ExRoads in
theorem initial_tail (Y : Prices g.m) (ht : Tests g Y) (hd : C.D ≤ g.m)
    (hs : g.has (start C B)) :
    0 ≤ ∑ i : Fin g.m, if C.D ≤ i.val then C.τ * Y.price (start C B) i else 0 := by
  let c : Cuts g.m := ⟨C.D,C.D,C.D,le_rfl,le_rfl,hd⟩
  let p := flat g.m g.s
  have hp : g.has p := fun _ => g.botMem
  have hdiff (j k : ℕ) (hj : j ≤ k) (hk : k ≤ g.m) :
      stamp (start C B) j - stamp p j ≤ stamp (start C B) k - stamp p k := by
    have h : stamp p k - stamp p j ≤ stamp (start C B) k - stamp (start C B) j :=
      Ordered.stretch_le hj hk (fun a _ _ => g.least _ (hs a))
    linarith only [h]
  have h := tail_test ht c hp hs (fun j hj => hdiff j _ hj hd)
    (fun j hj hm => hdiff _ j hj hm)
  rw [← c.sum_tail (fun i => start C B i * (Y.price (start C B) i - Y.price p i))] at h
  refine h.trans (sum_le_sum fun j _ => ?_)
  change (if C.D ≤ j.val then _ else _) ≤ _
  split
  · rename_i hj
    simp [p, ht.2.1, flat, start, not_lt.mpr hj]
  · exact le_rfl

end Schedule

open DyadLaw Schedule ExRoads
namespace Dyadic.Data
variable (d : Data) (Y : Prices d.g.m) (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ)

def oldCost :=
  ∑ e ∈ E d.C x, keep d.C (d.B w) x e *
    ∑ i, if older d.C (d.B w) i e then d.laterAt Y w x e i else 0

variable {Y w x} {K J L : ℕ} {c a t A : ℝ}
theorem later_nn (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hs : d.screens K J) (hx : d.good x) {e : Keys.Label d.g.m}
    (he : e ∈ E d.C x) {i : Fin d.g.m} (hi : e.1 < i) :
    0 ≤ priceStep d.C (d.B w) x Y.price e i := by
  obtain ⟨h₁,h₂⟩ := d.at_event hw hs hx he
  exact sub_nonneg.mpr (forward_tie ht h₁.grid h₂.grid d.sizes.ht.le hi)

theorem old_site (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hs : d.screens K J) (hx : d.good x) (r : d.MarginsOK K J L c a t)
    (i : Fin d.g.m) :
    (∑ e ∈ E d.C x, keep d.C (d.B w) x e *
      (if older d.C (d.B w) i e then d.laterAt Y w x e i else 0)) ≤
      d.C.τ * d.capPrice Y K L a t i -
      (if d.C.D ≤ i.val then d.C.τ * Y.price (start d.C (d.B w)) i else 0) := by
  let B := d.B w
  by_cases hi : d.C.D ≤ i.val
  · have hz : B.z ∈ Set.Icc (1/4:ℝ) (1/2) :=
      ⟨(ranges d.hd hw).2.1,(ranges d.hd hw).2.2.le⟩
    have hu (j) (hj : j ≤ (path d.C B x).count) :=
      Row.late d (d.row hs hx B hz (d.prefix_mem w hw) hj) ht r i (r.fit.trans hi)
    rw [ite_eq_left hi, ← mul_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (older_sum d.C B x i Y.price hu) d.sizes.ht.le)
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    change keep d.C B x e * (if older d.C B i e then _ else _) ≤ _
    split
    · rename_i ho
      have eq := older_slope d.C B x i ho
      have hn := d.later_nn ht hw hs hx he (older_site d.C B i ho)
      change keep d.C B x e * (beforeKey d.C B x e i * priceStep d.C B x Y.price e i) ≤ _
      rw [eq]
      exact mul_le_of_le_one_left (mul_nonneg d.sizes.ht.le hn)
        (bounded d.C B x d.sizes.toRegular e).2
    · simp
  · rw [ite_eq_right hi, sub_zero]
    have hm (e : Keys.Label d.g.m) (he : e ∈ E d.C x) : ¬older d.C (d.B w) i e :=
      fun h => hi (((memE ..).mp he).1.1.trans (older_site _ _ _ h).le)
    rw [sum_eq_zero (fun e he => by rw [ite_eq_right (hm e he), mul_zero])]
    exact mul_nonneg d.sizes.ht.le ((d.prices_on_rows ht r).wide i)


theorem old_bound (ht : Tests d.g Y) (hw : w ∈ d.Q.S)
    (hs : d.screens K J) (ho : d.OffsetRange A) (hK : A+1 < d.clip * d.C.ν)
    (r : d.MarginsOK K J L c a t) (x : Fin d.g.m → ℕ) :
    d.oldCost Y w x ≤ d.C.τ * bufferBound K L (base t) t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.sum_capPrice ht r) d.sizes.ht.le)
  by_cases hx : d.good x
  · have hg := (Schedule.valid d.C (d.B w) x d.sizes.toRegular (d.prefix_mem w hw)).grid 0
      (Nat.zero_le _)
    rw [Walk.first] at hg
    have h := initial_tail d.C (d.B w) Y ht (Nat.le_add_right _ _) hg
    unfold oldCost
    simp only [mul_sum]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i _ => d.old_site ht hw hs hx r i) ?_
    rw [sum_sub_distrib]
    exact sub_le_self _ h
  · have hz (e) : keep d.C (d.B w) x e = 0 :=
      le_antisymm (le_of_not_gt fun h => hx (d.kept_safe ho hK h).count)
        (bounded _ _ _ d.sizes.toRegular _).1
    simp only [oldCost, hz, zero_mul, sum_const_zero]
    exact mul_nonneg d.sizes.ht.le (sum_nonneg fun i _ => (d.prices_on_rows ht r).wide i)

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Schedule.older_sum
#print axioms Traffic.V2.Schedule.initial_tail
#print axioms Traffic.V2.Dyadic.Data.old_bound
