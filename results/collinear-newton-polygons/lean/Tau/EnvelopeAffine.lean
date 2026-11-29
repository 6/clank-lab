import Tau.EnvelopeCount

namespace TauNewton
namespace Envelope

def line (a b t : ℚ) : ℚ := a + b * t

private theorem line_mono {a b : ℚ} (hb : 0 ≤ b) : Monotone (line a b) := by
  intro x y hxy
  exact add_le_add_right (mul_le_mul_of_nonneg_left hxy hb) a

private theorem line_slope_pos {a b u v : ℚ} (huv : u < v)
    (hu : line a b u ≤ 0) (hv : 0 < line a b v) : 0 < b := by
  by_contra! hb
  have h := mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr huv.le)
  unfold line at hu hv
  rw [mul_sub] at h
  linarith

theorem line_positive_after {a b u v x : ℚ} (huv : u < v) (hvx : v ≤ x)
    (hu : line a b u ≤ 0) (hv : 0 < line a b v) : 0 < line a b x :=
  hv.trans_le (line_mono (line_slope_pos huv hu hv).le hvx)

private theorem line_sub (a b c d t : ℚ) :
    line (a - c) (b - d) t = line a b t - line c d t := by
  unfold line
  ring

variable {α : Type*}

def Best (M : Finset α) (a b : α → ℚ) (t : ℚ) (q : α) : Prop :=
  q ∈ M ∧ 0 < line (a q) (b q) t ∧
    ∀ r ∈ M, 0 < line (a r) (b r) t → line (a q) (b q) t ≤ line (a r) (b r) t

def BestOption (M : Finset α) (a b : α → ℚ) (t : ℚ) : Option α → Prop
  | some q => Best M a b t q
  | none => ∀ r ∈ M, line (a r) (b r) t ≤ 0

theorem exists_bestOption (M : Finset α) (a b : α → ℚ) (t : ℚ) :
    ∃ q, BestOption M a b t q := by
  let P := M.filter fun q => 0 < line (a q) (b q) t
  by_cases hp : P.Nonempty
  · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image P (fun q => line (a q) (b q) t) hp
    exact ⟨some q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2,
      fun r hr hpos => hmin r (Finset.mem_filter.mpr ⟨hr, hpos⟩)⟩
  · exact ⟨none, fun r hr => le_of_not_gt fun h => hp ⟨r, Finset.mem_filter.mpr ⟨hr, h⟩⟩⟩

theorem Best.unique {M : Finset α} {a b : α → ℚ} {t : ℚ} {p q : α}
    (hinj : Set.InjOn (fun r => line (a r) (b r) t) (M : Set α))
    (hp : Best M a b t p) (hq : Best M a b t q) : p = q :=
  hinj hp.1 hq.1 ((hp.2.2 _ hq.1 hq.2.1).antisymm (hq.2.2 _ hp.1 hp.2.1))

variable [DecidableEq α]

/-- A new winner was either previously ineligible, or it has just overtaken the old
winner. In the second case both remain eligible and the old winner cannot return. -/
private theorem card_increasing_family {n : ℕ} (M : Finset α) (a b : α → ℚ)
    (hb : ∀ q ∈ M, 0 ≤ b q)
    (t : Fin (n + 1) → ℚ) (ht : StrictMono t)
    (chooseBest : Fin (n + 1) → Option α)
    (hbest : ∀ i, BestOption M a b (t i) (chooseBest i))
    (hinj : ∀ i, Set.InjOn (fun r => line (a r) (b r) (t i)) (M : Set α)) :
    (Finset.univ.filter fun i : Fin n => chooseBest i.castSucc ≠ chooseBest i.succ).card
      ≤ 2 * M.card := by
  have hsome (i : Fin (n + 1)) (q : α) (he : chooseBest i = some q) :
      Best M a b (t i) q := by simpa only [he, BestOption] using hbest i
  have hnone (i : Fin (n + 1)) (he : chooseBest i = none) :
      ∀ q ∈ M, line (a q) (b q) (t i) ≤ 0 := by simpa only [he, BestOption] using hbest i
  apply card_changes M chooseBest (fun i q hq => (hsome i q hq).1)
  intro i hne
  have hlt : t i.castSucc < t i.succ := ht (by
    change i.val < i.val + 1
    omega)
  cases hnew : chooseBest i.succ with
  | none =>
    cases hold : chooseBest i.castSucc with
    | none => exact (hne (hold.trans hnew.symm)).elim
    | some q =>
      have hq := hsome _ _ hold
      have hpos := hq.2.1.trans_le (line_mono (hb _ hq.1) hlt.le)
      exact False.elim ((hnone _ hnew _ hq.1).not_gt hpos)
  | some r =>
    have hr := hsome _ _ hnew
    by_cases hpos : 0 < line (a r) (b r) (t i.castSucc)
    · right
      cases hold : chooseBest i.castSucc with
      | none => exact False.elim ((hnone _ hold _ hr.1).not_gt hpos)
      | some q =>
        have hq := hsome _ _ hold
        have hqr : q ≠ r := by
          intro he
          exact hne (hold.trans ((congrArg some he).trans hnew.symm))
        have hle := hq.2.2 r hr.1 hpos
        have hqlater := hq.2.1.trans_le (line_mono (hb q hq.1) hlt.le)
        have hrlater := hr.2.2 q hq.1 hqlater
        have hstrict := hrlater.lt_of_ne (fun he => hqr ((hinj i.succ hr.1 hq.1 he).symm))
        refine ⟨by simp, ?_⟩
        intro k hk hke
        have hz := hsome k q hke
        have hrpos := hr.2.1.trans_le (line_mono (hb r hr.1) (ht.monotone hk))
        have hlast := hz.2.2 r hr.1 hrpos
        have hstay := line_positive_after hlt (ht.monotone hk)
          (by rw [line_sub]; exact sub_nonpos.mpr hle)
          (by rw [line_sub]; exact sub_pos.mpr hstrict)
        rw [line_sub] at hstay
        exact (sub_pos.mp hstay).not_ge hlast
    · left
      refine ⟨by simp, ?_⟩
      intro k hk he
      exact hpos ((hsome k r he).2.1.trans_le
        (line_mono (hb r hr.1) (ht.monotone hk)))

theorem count_family {n : ℕ} (M : Finset α) (a b : α → ℚ)
    (hb : (∀ q ∈ M, 0 ≤ b q) ∨ (∀ q ∈ M, b q ≤ 0))
    (t : Fin (n + 1) → ℚ) (ht : StrictMono t)
    (chooseBest : Fin (n + 1) → Option α)
    (hbest : ∀ i, BestOption M a b (t i) (chooseBest i))
    (hinj : ∀ i, Set.InjOn (fun r => line (a r) (b r) (t i)) (M : Set α)) :
    (Finset.univ.filter fun i : Fin n => chooseBest i.castSucc ≠ chooseBest i.succ).card
      ≤ 2 * M.card := by
  rcases hb with hb | hb
  · exact card_increasing_family M a b hb t ht chooseBest hbest hinj
  let t' := fun i : Fin (n + 1) => -t i.rev
  let b' := fun q => -b q
  let chooseBest' := fun i : Fin (n + 1) => chooseBest i.rev
  have hline (q : α) (i : Fin (n + 1)) : line (a q) (b' q) (t' i) =
      line (a q) (b q) (t i.rev) := by simp [line, b', t']
  have ht' : StrictMono t' := by
    intro i j hij
    exact neg_lt_neg (ht (Fin.rev_lt_rev.mpr hij))
  have hbest' (i : Fin (n + 1)) : BestOption M a b' (t' i) (chooseBest' i) := by
    have h := hbest i.rev
    cases he : chooseBest i.rev <;>
      simpa only [chooseBest', he, BestOption, Best, hline] using h
  have hinj' (i : Fin (n + 1)) : Set.InjOn (fun q => line (a q) (b' q) (t' i)) (M : Set α) := by
    simpa only [hline] using hinj i.rev
  have hcard := card_increasing_family M a b' (fun q hq => neg_nonneg.mpr (hb q hq))
    t' ht' chooseBest' hbest' hinj'
  apply le_trans _ hcard
  apply Finset.card_le_card_of_injOn Fin.rev
  · intro i hi
    have hleft : i.rev.castSucc.rev = i.succ := by
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      omega
    have hright : i.rev.succ.rev = i.castSucc := by
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [chooseBest', hleft, hright, ne_comm] using (Finset.mem_filter.mp hi).2
  · intro i _ j _ h
    simpa using congrArg Fin.rev h

end Envelope
end TauNewton
