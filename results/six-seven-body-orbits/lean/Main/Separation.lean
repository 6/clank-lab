import Main.Monopole
import Common.Geometry

noncomputable section
namespace SixSeven.Triple
open NBody
variable {n : ℕ} (t : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) [Setting]
    {q : Config (Fin n)} {R Q : ℝ}

lemma collapse_separation (hq : t.Qge hm q Q) (hr : R ≤ Q) :
    WeakSeparation (t.collapse hm q) R := by
  have he (l : Fin n) : t.collapse hm q l = if l = t.i ∨ l = t.j ∨ l = t.k
      then t.cm hm q else q l := rfl
  intro l b
  rw [he,he]
  split <;> split
  · exact Or.inl rfl
  · right
    rw [norm_sub_rev]
    exact hr.trans (hq.1 l (by unfold Outside; tauto))
  · exact Or.inr (hr.trans (hq.1 b (by unfold Outside; tauto)))
  · by_cases h : b = l
    · exact Or.inl (congrArg q h)
    · exact Or.inr (hr.trans (hq.2 b l (by unfold Outside; tauto)
        (by unfold Outside; tauto) h))

lemma slab_apart (hq : t.Qge hm q Q) (hc : t.Closest q)
    (hr : R ≤ Q) (hr' : R + t.upper hm * t.S hm q ≤ Q)
    (hs : R ≤ t.S hm q / t.lower hm) : t.Apart q R := by
  have he (l b : Fin n) (hl : t.Outside l) (hb : ¬ t.Outside b) : R ≤ ‖q l - q b‖ := by
    have h := (hq.1 l hl).trans (norm_sub_le_norm_sub_add_norm_sub _ (q b) _)
    linarith [t.member_le hm hb q]
  intro l b h hp
  by_cases hl : t.Outside l
  · by_cases hb : t.Outside b
    · exact hr.trans (hq.2 b l hb hl h.symm)
    · rw [norm_sub_rev]
      exact he l b hl hb
  by_cases hb : t.Outside b
  · exact he b l hb hl
  obtain ⟨hi,hj⟩ := t.closest_separation hm hc
  have hi' := hs.trans hi
  have hj' := hs.trans hj
  simp only [Outside,not_and_or,not_not] at hl hb
  unfold Pair at hp
  rcases hl with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact hi' | exact hj' | exact (h rfl).elim | exact (hp (Or.inl ⟨rfl,rfl⟩)).elim
          | exact (hp (Or.inr ⟨rfl,rfl⟩)).elim | rwa [norm_sub_rev]

lemma slab_energy (hα : α = 1) (hR : 0 < R)
    (hq : t.Qge hm q Q) (hc : t.Closest q)
    (hr : R ≤ Q) (hr' : R + t.upper hm * t.S hm q ≤ Q)
    (hs : R ≤ t.S hm q / t.lower hm) (u : Config (Fin n)) :
    |t.Hstar hm q u - t.e hm q u - ‖t.p hm u‖^2 / (2*(t.my hm).μ)| ≤
      (∑ l, m l)^2 / R :=
  t.Hstar_bound hm hα hR (t.slab_apart hm hq hc hr hr' hs)
    (t.collapse_separation hm hq hr) u

end SixSeven.Triple
