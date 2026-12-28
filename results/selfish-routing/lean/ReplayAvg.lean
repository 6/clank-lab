import Law

/-! Pay a rectangular sum by two independent draws. Only terms
with positive cost need a witness set. -/
namespace Traffic.V2.Law
open Finset
open scoped Classical
noncomputable section
variable {α : Type} (P : Law α) {c : ℝ}

theorem price_cells {S : Finset ℕ} (hc : 0 ≤ c) (k : α → ℕ)
    (f : ℕ → ℝ) (G : α → ℝ) (hg : ∀ a ∈ P.S, 0 ≤ G a)
    (pay : ∀ l ∈ S, 0 < f l → ∃ U : Finset α,
      c ≤ (∑ a ∈ U, P.μ a) ∧ ∀ a ∈ U, a ∈ P.S ∧ k a = l ∧ f l ≤ G a) :
    c * ∑ l ∈ S, f l ≤ P.avg G := by
  rw [mul_sum]
  calc
    _ ≤ ∑ l ∈ S, ∑ a ∈ P.S, if k a = l then P.μ a * G a else 0 := by
      refine sum_le_sum fun l hl => ?_
      have hn (a : α) (ha : a ∈ P.S) :
          0 ≤ if k a = l then P.μ a * G a else 0 :=
        by split
           · exact mul_nonneg (P.prob a ha) (hg a ha)
           · exact le_rfl
      rcases le_or_gt (f l) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos hc h).trans (sum_nonneg hn)
      obtain ⟨U,hU,hu⟩ := pay l hl h
      refine (mul_le_mul_of_nonneg_right hU h.le).trans ?_
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show U ⊆ P.S from fun a ha => (hu a ha).1) (fun a ha _ => hn a ha))
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha',hk,hg'⟩ := hu a ha
      rw [ite_eq_left hk]
      exact mul_le_mul_of_nonneg_left hg' (P.prob a ha')
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      by_cases hk : k a ∈ S
      · simp [hk]
      · simpa [hk] using mul_nonneg (P.prob a ha) (hg a ha)

theorem price_boxes {S R : Finset ℕ} (hc : 0 < c) (k j : α → ℕ)
    (f : ℕ → ℕ → ℝ) (G : α → α → ℝ) (hg : ∀ a ∈ P.S, ∀ b ∈ P.S, 0 ≤ G a b)
    (U V : ℕ → Finset α)
    (pay : ∀ l ∈ S, ∀ m ∈ R, 0 < f l m →
      c ≤ (∑ a ∈ U l, P.μ a) ∧ (∀ a ∈ U l, a ∈ P.S ∧ k a = l) ∧
      c ≤ (∑ b ∈ V m, P.μ b) ∧ (∀ b ∈ V m, b ∈ P.S ∧ j b = m) ∧
      ∀ a ∈ U l, ∀ b ∈ V m, f l m ≤ G a b) :
    c * (c * ∑ l ∈ S, ∑ m ∈ R, f l m) ≤ P.avg (fun a => P.avg (G a)) := by
  rw [mul_sum]
  refine P.price_cells hc.le k (fun l => c * ∑ m ∈ R, f l m) _
    (fun a ha => sum_nonneg fun b hb => mul_nonneg (P.prob b hb) (hg a ha b hb)) ?_
  intro l hl hf
  have hex : ∃ m ∈ R, 0 < f l m := by
    by_contra! h
    exact hf.not_ge (mul_nonpos_of_nonneg_of_nonpos hc.le (sum_nonpos h))
  obtain ⟨m,hm,hf'⟩ := hex
  obtain ⟨hU,hu,_⟩ := pay l hl m hm hf'
  refine ⟨U l,hU,fun a ha => ⟨(hu a ha).1,(hu a ha).2,?_⟩⟩
  refine P.price_cells hc.le j (f l) _ (hg a (hu a ha).1) ?_
  intro t ht hf''
  obtain ⟨_,_,hV,hv,hp⟩ := pay l hl t ht hf''
  exact ⟨V t,hV,fun b hb => ⟨(hv b hb).1,(hv b hb).2,hp a ha b hb⟩⟩

end
end Traffic.V2.Law

#print axioms Traffic.V2.Law.price_cells
#print axioms Traffic.V2.Law.price_boxes
