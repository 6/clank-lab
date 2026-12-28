import SwapScore

/-!
# Charging marked inversions

Labels distinguish visits, even at a common site. A marked pair is adjacent
in the old order and reversed in the target. Disjointness lets us make all
the marked swaps first. No condition on the other labels' motion is needed.
-/

namespace Traffic.PairGain
noncomputable section

variable {α : Type*}

private theorem no_return {x y : α} {ys : List α} (hn : ys.Nodup)
    (hyx : [y, x].Sublist ys) (hxy : [x, y].Sublist ys) : False := by
  induction ys with
  | nil => cases hyx
  | cons a ys ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    rcases List.sublist_cons_iff.mp hyx with htail | ⟨r, he, hr⟩
    · rcases List.sublist_cons_iff.mp hxy with hxy | ⟨r, he, _⟩
      · exact ih hn htail hxy
      · cases he
        exact ha (htail.mem (List.mem_cons_of_mem _ List.mem_cons_self))
    · cases he
      rcases List.sublist_cons_iff.mp hxy with hxy | ⟨s, he, _⟩
      · exact ha (hxy.mem (List.mem_cons_of_mem _ List.mem_cons_self))
      · cases he
        exact ha (List.singleton_sublist.mp hr)

private theorem swap_pairwise {x y : α} {U V : List α} {R : α → α → Prop}
    (h : (U ++ x :: y :: V).Pairwise R) (hyx : R y x) :
    (U ++ y :: x :: V).Pairwise R := by
  obtain ⟨hU, hxy, hcross⟩ := List.pairwise_append.mp h
  obtain ⟨hx, hyV⟩ := List.pairwise_cons.mp hxy
  obtain ⟨hy, hV⟩ := List.pairwise_cons.mp hyV
  refine List.pairwise_append.mpr ⟨hU, List.pairwise_cons.mpr ⟨?_,
    List.pairwise_cons.mpr ⟨?_, hV⟩⟩, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hyx
    · exact hy b hb
  · exact fun b hb => hx b (List.mem_cons_of_mem _ hb)
  · exact fun a ha b hb => hcross a ha b ((List.Perm.swap x y V).mem_iff.mp hb)

private theorem adjacent_sublist (x y : α) (U V : List α) :
    [x, y].Sublist (U ++ x :: y :: V) :=
  (List.sublist_append_left [x, y] V).trans (List.sublist_append_right U _)

/-- In a decomposition at a second disjoint pair, the intervening list
starts with both labels of the first pair. -/
private theorem strip_pair {x y a b : α} {V W B : List α}
    (h : x :: y :: V = W ++ a :: b :: B) (hxa : x ≠ a) (hya : y ≠ a) :
    ∃ T, W = x :: y :: T ∧ V = T ++ a :: b :: B := by
  match W with
  | [] => exact (hxa (List.cons.inj h).1).elim
  | [_] => exact (hya (List.cons.inj (List.cons.inj h).2).1).elim
  | _ :: _ :: T =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨T, by rw [h.1, h.2.1], h.2.2⟩

private theorem take_before [DecidableEq α] {x : α} {U V : List α}
    (hn : (U ++ x :: V).Nodup) :
    (U ++ x :: V).takeWhile (fun z => decide (z ≠ x)) = U := by
  induction U with
  | nil => simp
  | cons a U ih =>
    obtain ⟨ha, h⟩ := List.nodup_cons.mp hn
    have hax : a ≠ x := by
      rintro rfl
      exact ha (List.mem_append_right _ List.mem_cons_self)
    rw [List.cons_append, List.takeWhile_cons, ite_eq_left (decide_eq_true hax), ih h]

open SwapScore Curl

variable {m : ℕ}

/-- Swapping one pair preserves the adjacency and starting profile of the
other. When the other pair is later, the two increments commute. -/
private theorem preserve (site : α → Fin m) (τ : ℝ) (p : Profile m)
    {U V A B : List α} {x y a b : α}
    (he : U ++ x :: y :: V = A ++ a :: b :: B)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) :
    ∃ C E, U ++ y :: x :: V = C ++ a :: b :: E ∧
      finish τ p (C.map site) = finish τ p (A.map site) := by
  rcases List.append_eq_append_iff.mp he with ⟨W, rfl, hw⟩ | ⟨W, rfl, hw⟩
  · obtain ⟨T, rfl, rfl⟩ := strip_pair hw hxa hya
    refine ⟨U ++ y :: x :: T, B, by simp, ?_⟩
    simp only [List.map_append, List.map_cons, finish_append, finish]
    rw [add_right_comm _ (bump (site y) τ) (bump (site x) τ)]
  · obtain ⟨T, rfl, rfl⟩ := strip_pair hw hxa.symm hxb.symm
    exact ⟨A, T ++ y :: x :: V, by simp, rfl⟩

/-- Exact score increment for reversing a pair with sites j, i in
that order at profile q. This includes both signed terms. -/
def gain (Y : Prices m) (τ : ℝ) (q : Profile m) (j i : Fin m) : ℝ :=
  τ * D Y q i j τ + τ * (-D Y q j i τ)

/-- Marked pairs share no label. -/
def Separate (S : Finset (α × α)) : Prop :=
  Set.Pairwise (↑S : Set (α × α)) fun r s =>
    r.1 ≠ s.1 ∧ r.1 ≠ s.2 ∧ r.2 ≠ s.1 ∧ r.2 ≠ s.2

variable {g : Grid} {Y : Prices g.m} {τ : ℝ} {p : Profile g.m}

/-- Charge full gains at specified starting profiles. The witnesses for
these profiles use only the old list. Every reversed two-element sublist
must be a strict site inversion, as in `SwapScore.sorts_map`. -/
theorem sum_gain_le_of_prefix (site : α → Fin g.m) {xs ys : List α}
    (ht : Tests g Y) (hτ : 0 < τ) (hp : xs.Perm ys) (hn : ys.Nodup)
    (hrev : ∀ x y, [x, y].Sublist xs → [y, x].Sublist ys → site y < site x)
    (hlegal : Legal g τ p (xs.map site))
    (S : Finset (α × α)) (hd : Separate S) (q : α × α → Profile g.m)
    (hmark : ∀ r ∈ S, [r.2, r.1].Sublist ys ∧
      ∃ U V, xs = U ++ r.1 :: r.2 :: V ∧ q r = finish τ p (U.map site)) :
    ∑ r ∈ S, gain Y τ (q r) (site r.1) (site r.2) ≤
      score Y τ p (ys.map site) - score Y τ p (xs.map site) := by
  classical
  induction S using Finset.induction_on generalizing xs with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (Sorts.budget ht hτ (sorts_map site hp hrev) hlegal).2.2
  | @insert r S hr ih =>
    obtain ⟨x, y⟩ := r
    obtain ⟨hyx, U, V, rfl, hq⟩ := hmark (x, y) (Finset.mem_insert_self ..)
    have hlt := hrev x y (adjacent_sublist x y U V) hyx
    have hp' := ((List.Perm.swap x y V).append_left U).trans hp
    have hw : (U ++ x :: y :: V).Pairwise
        (fun a b => [b, a].Sublist ys → site b < site a) :=
      List.pairwise_iff_forall_sublist.mpr fun {a b} hab => hrev a b hab
    have hw' := swap_pairwise hw fun hxy => (no_return hn hyx hxy).elim
    have hrev' : ∀ a b, [a, b].Sublist (U ++ y :: x :: V) →
        [b, a].Sublist ys → site b < site a :=
      fun _ _ hab => hw'.forall_sublist hab
    simp only [List.map_append, List.map_cons] at hlegal
    have hleg' : Legal g τ p ((U ++ y :: x :: V).map site) := by
      simp only [List.map_append, List.map_cons]
      exact (swap_budget ht hτ hlt hlegal).1
    have hsub : S ⊆ insert (x, y) S := Finset.subset_insert _ _
    have hd' : Separate S := Set.Pairwise.mono (show (↑S : Set (α × α)) ⊆
      ↑(insert (x, y) S) from hsub) hd
    have hrest := ih hp' hrev' hleg' hd' (by
      intro s hs
      obtain ⟨hsrev, A, B, he, hqs⟩ := hmark s (hsub hs)
      have hne : (x, y) ≠ s := fun h => hr (h.symm ▸ hs)
      obtain ⟨hxa, hxb, hya, _⟩ := hd (Finset.mem_insert_self ..) (hsub hs) hne
      obtain ⟨C, E, he', hfinish⟩ := preserve site τ p he hxa hxb hya
      exact ⟨hsrev, C, E, he', hqs.trans hfinish.symm⟩)
    rw [Finset.sum_insert hr, hq]
    simp only [List.map_append, List.map_cons] at hrest ⊢
    unfold gain
    rw [← gain_eq Y τ p (U.map site) (V.map site) (site y) (site x)]
    exact (add_le_add le_rfl hrest).trans_eq (by ring)

/-- The summand really is the difference of the two whole-list scores. -/
theorem gain_eq_sub (Z : Prices m) (t : ℝ) (z : Profile m)
    (U V : List (Fin m)) (j i : Fin m) :
    gain Z t (finish t z U) j i =
      score Z t z (U ++ i :: j :: V) - score Z t z (U ++ j :: i :: V) :=
  (SwapScore.gain_eq Z t z U V i j).symm

variable [DecidableEq α]

/-- Profile just before label x in the old list. -/
def before (site : α → Fin m) (t : ℝ) (z : Profile m) (xs : List α) (x : α) :
    Profile m :=
  finish t z ((xs.takeWhile fun a => decide (a ≠ x)).map site)

theorem before_eq (site : α → Fin m) (t : ℝ) (z : Profile m)
    {x : α} {U V : List α} (hn : (U ++ x :: V).Nodup) :
    before site t z (U ++ x :: V) x = finish t z (U.map site) := by
  rw [before, take_before hn]

/-- Simultaneous charges evaluated directly on the initial list. Only
that list must be legal. The terminal list need not be fully sorted. -/
theorem sum_gain_le (site : α → Fin g.m) {xs ys : List α}
    (ht : Tests g Y) (hτ : 0 < τ) (hp : xs.Perm ys) (hn : xs.Nodup)
    (hrev : ∀ x y, [x, y].Sublist xs → [y, x].Sublist ys → site y < site x)
    (hlegal : Legal g τ p (xs.map site))
    (S : Finset (α × α)) (hd : Separate S)
    (hadj : ∀ r ∈ S, ∃ U V, xs = U ++ r.1 :: r.2 :: V)
    (hflip : ∀ r ∈ S, [r.2, r.1].Sublist ys) :
    ∑ r ∈ S, gain Y τ (before site τ p xs r.1) (site r.1) (site r.2) ≤
      score Y τ p (ys.map site) - score Y τ p (xs.map site) := by
  refine sum_gain_le_of_prefix site ht hτ hp (hp.nodup_iff.mp hn) hrev hlegal S hd
    (fun r => before site τ p xs r.1) ?_
  intro r hr
  obtain ⟨U, V, rfl⟩ := hadj r hr
  exact ⟨hflip r hr, U, V, rfl, before_eq site τ p hn⟩

/-- Adapter for the same order certificates as `SwapScore.sorts_of_key`. -/
theorem sum_gain_le_of_key {β : Type*} (site : α → Fin g.m) (key : α → β)
    (lt : β → β → Prop) {xs ys : List α}
    (ht : Tests g Y) (hτ : 0 < τ) (hp : xs.Perm ys) (hn : xs.Nodup)
    (hkeep : xs.Pairwise (fun x y => site x ≤ site y → ¬ lt (key y) (key x)))
    (hsorted : ys.Pairwise (fun x y => lt (key x) (key y)))
    (hlegal : Legal g τ p (xs.map site))
    (S : Finset (α × α)) (hd : Separate S)
    (hadj : ∀ r ∈ S, ∃ U V, xs = U ++ r.1 :: r.2 :: V)
    (hflip : ∀ r ∈ S, [r.2, r.1].Sublist ys) :
    ∑ r ∈ S, gain Y τ (before site τ p xs r.1) (site r.1) (site r.2) ≤
      score Y τ p (ys.map site) - score Y τ p (xs.map site) := by
  refine sum_gain_le site ht hτ hp hn ?_ hlegal S hd hadj hflip
  exact fun _ _ hxy hyx => lt_of_not_ge fun hle =>
    hkeep.forall_sublist hxy hle (hsorted.forall_sublist hyx)

end
end Traffic.PairGain

#print axioms Traffic.PairGain.gain_eq_sub
#print axioms Traffic.PairGain.before_eq
#print axioms Traffic.PairGain.sum_gain_le_of_prefix
#print axioms Traffic.PairGain.sum_gain_le
#print axioms Traffic.PairGain.sum_gain_le_of_key
