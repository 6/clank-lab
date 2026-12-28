import Flags

/-! The same outside test controls the full walk after either offset
in a retained pair is varied within the support of the cutoff. -/
namespace Traffic.V2
open Finset Law
open scoped Classical
noncomputable section

structure Screen (ι α : Type) where
  extreme : α → Prop
  high : α → Prop
  anchor : α → Prop
  short : Finset (Finset ι)
  long : Finset (Finset ι)
  J : ℕ

namespace Screen
variable {ι α : Type} [DecidableEq ι] (R : Screen ι α)

def ok (e : Finset ι) (r : ℕ) (x : ι → α) : Prop :=
  (∀ i ∉ e, ¬R.extreme (x i)) ∧
  (∀ s ∈ R.short, hits (s \ e) R.high x ≤ R.J) ∧
  (∀ s ∈ R.long, r ≤ hits (s \ e) R.anchor x)

lemma diff (s e : Finset ι) (p : α → Prop) (x : ι → α) :
    hits (s \ e) p x = ((s.filter fun i => p (x i)) \ e).card := by
  unfold hits
  congr 1
  ext i
  simp only [mem_filter, mem_sdiff]
  tauto

lemma leave_out {e : Finset ι} (he : e.card ≤ 2) {x : ι → α} (h : R.ok ∅ 6 x) :
    R.ok e 4 x := by
  simp only [ok, sdiff_empty, notMem_empty, not_false_eq_true, forall_true_left] at h
  refine ⟨fun i _ => h.1 i, ?_, ?_⟩
  · intro s hs
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (h.2.1 s hs)
  · intro s hs
    have hm := h.2.2 s hs
    rw [diff]
    unfold hits at hm
    have hl := le_card_sdiff e (s.filter fun i => R.anchor (x i))
    omega

lemma restore {e : Finset ι} {x : ι → α} (h : R.ok e 4 x)
    (he : ∀ i ∈ e, ¬R.extreme (x i) ∧ ¬R.high (x i)) :
    R.ok ∅ 4 x := by
  simp only [ok, sdiff_empty, notMem_empty, not_false_eq_true, forall_true_left]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ e
    · exact (he i hi).1
    · exact h.1 _ hi
  · intro s hs
    apply le_trans _ (h.2.1 s hs)
    apply card_le_card
    intro i hi
    obtain ⟨his,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨his, fun hie => (he i hie).2 hp⟩, hp⟩
  · intro s hs
    exact (h.2.2 s hs).trans (card_le_card (filter_subset_filter _ sdiff_subset))

lemma fixed {e : Finset ι} {x y : ι → α} (he : ∀ i ∉ e, x i = y i)
    (r : ℕ) : R.ok e r x ↔ R.ok e r y := by
  have h (s : Finset ι) (p : α → Prop) : hits (s \ e) p x = hits (s \ e) p y := by
    unfold hits
    congr 1
    apply filter_congr
    intro i hi
    rw [he i (mem_sdiff.mp hi).2]
  have h' : (∀ i ∉ e, ¬R.extreme (x i)) ↔ (∀ i ∉ e, ¬R.extreme (y i)) :=
    forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
  simp_rw [ok, h', h]

variable [Fintype ι] (P : Law α)

def bound (t : ℝ) : ℝ :=
  Fintype.card ι * P.chance R.extreme +
    ((∑ s ∈ R.short, (1 + (t - 1) * P.chance R.high) ^ s.card / t ^ (R.J + 1)) +
    ∑ s ∈ R.long, (1 + (1/2 - 1) * P.chance R.anchor) ^ s.card / (1/2) ^ 5)

theorem loss {e : Finset ι} (he : e.card ≤ 2) {t : ℝ} (ht : 1 ≤ t) :
    (P.iid ι).chance (fun x => ¬R.ok e 4 x) ≤ R.bound P t := by
  let a (x : ι → α) := ∃ i ∈ (univ : Finset ι), R.extreme (x i)
  let b (x : ι → α) := ∃ s ∈ R.short, R.J + 1 ≤ hits s R.high x
  let c (x : ι → α) := ∃ s ∈ R.long, hits s R.anchor x ≤ 5
  let Q := P.iid ι
  have h (x : ι → α) (_ : x ∈ Q.S) (hx : ¬R.ok e 4 x) : a x ∨ b x ∨ c x := by
    by_contra! hn
    apply hx
    apply R.leave_out he
    simp only [ok, sdiff_empty]
    exact ⟨fun i _ hi => hn.1 ⟨i,mem_univ i,hi⟩,
      fun s hs => Nat.le_of_not_gt fun h' => hn.2.1 ⟨s,hs,h'⟩,
      fun s hs => Nat.le_of_not_gt fun h' => hn.2.2 ⟨s,hs,Nat.le_of_lt_succ h'⟩⟩
  refine (Q.sub h).trans ((Q.either a (fun x => b x ∨ c x)).trans (add_le_add ?_
    ((Q.either b c).trans (add_le_add ?_ ?_))))
  · refine (Q.union univ (fun i x => R.extreme (x i))).trans ?_
    have hm (i : ι) : Q.chance (fun x => R.extreme (x i)) = P.chance R.extreme :=
      P.marginal i (fun a => flag (R.extreme a))
    simp [hm]
  · exact (Q.union R.short (fun s x => R.J + 1 ≤ hits s R.high x)).trans
      (sum_le_sum fun s _ => P.many s R.high _ ht)
  · exact (Q.union R.long (fun s x => hits s R.anchor x ≤ 5)).trans
      (sum_le_sum fun s _ => P.few s R.anchor _ (by norm_num) (by norm_num))

end Screen
end
end Traffic.V2

#print axioms Traffic.V2.Screen.fixed
#print axioms Traffic.V2.Screen.restore
#print axioms Traffic.V2.Screen.loss
