import Flight.SoloHit
import Flight.WideCover
import NBody.Select

/-! # Choosing the contact chart, retaining the original triple in the short-edge test -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter

variable [Setting] {n : ℕ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {R v : ℝ} {q u : Config (Fin n)}

/-- The choice in NBody.select_pair, with an additional witness that
the anchor belongs to the initial triple. -/
lemma select_anchor (d : Triple n) (hs : Safe hm 1 v q u) (hr : len v ≤ R)
    (h : diameter q d.i d.j d.k ≤ R) :
    ∃ μ : Matching (Fin n), μ.Covers 1 v q ∧ (μ.i = d.i ∨ μ.i = d.j) ∧
      ‖q μ.j-q μ.i‖ ≤ R ∧ ‖q μ.k-q μ.i‖ ≤ R := by
  have build (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (ha : i = d.i ∨ i = d.j) (hx : ‖q j-q i‖ ≤ R) (hy : ‖q k-q i‖ ≤ R)
      (hi : ∀ a, Tight 1 v q i a → a = j) (hj : ∀ a, Tight 1 v q j a → a = i) :
      ∃ μ : Matching (Fin n), μ.Covers 1 v q ∧ (μ.i = d.i ∨ μ.i = d.j) ∧
        ‖q μ.j-q μ.i‖ ≤ R ∧ ‖q μ.k-q μ.i‖ ≤ R :=
    ⟨_,tightMatching_covers hs hij hik hjk hi hj,ha,hx,hy⟩
  obtain ⟨h₁,h₂,_⟩ := diameter_le h
  have hr' : 1 * len v ≤ R := by simpa
  by_cases hi : ∃ l, Tight 1 v q d.i l
  · obtain ⟨l,hl⟩ := hi
    obtain ⟨g₁,g₂⟩ := hl.alone hs
    by_cases hj : l = d.j
    · subst l
      exact build _ _ _ d.hij d.hik d.hjk (Or.inl rfl) h₁ h₂ g₁ g₂
    exact build _ _ _ hl.1 d.hij hj (Or.inl rfl) (hl.2.le.trans hr') h₁ g₁ g₂
  by_cases hj : ∃ l, Tight 1 v q d.j l
  · obtain ⟨l,hl⟩ := hj
    obtain ⟨g₁,g₂⟩ := hl.alone hs
    have hli : l ≠ d.i := by rintro rfl; exact hi ⟨_,hl.symm⟩
    exact build _ _ _ hl.1 d.hij.symm hli (Or.inr rfl) (hl.2.le.trans hr')
      (by rw [norm_sub_rev];exact h₁) g₁ g₂
  exact build _ _ _ d.hij d.hik d.hjk (Or.inl rfl) h₁ h₂ (fun _ h => absurd ⟨_,h⟩ hi)
    (fun _ h => absurd ⟨_,h⟩ hj)

lemma anchor_short (d w : Triple n) (hr : R ≤ qScale n v) (hq : 5*qScale n v < 1)
    (ha : w.i = d.i ∨ w.i = d.j) (hd : diameter q d.i d.j d.k ≤ R)
    (hs : separation d hm q ≤ 5*qScale n v)
    (hx : ‖q w.j-q w.i‖ ≤ R) (hy : ‖q w.k-q w.i‖ ≤ R) :
    ∃ i j : w.Merged, i ≠ j ∧ ‖w.merged hm q j - w.merged hm q i‖ ≤ 5*qScale n v := by
  by_cases he : w.Same d
  · exact short_merged w hm hq ((same_separation w hm he q).le.trans hs)
  obtain ⟨l,hl,hi⟩ := outside_member he
  refine ⟨none,some ⟨l,hl⟩,by simp,?_⟩
  change ‖q l-w.cm hm q‖ ≤ _
  have h₀ := (norm_nonneg _).trans hx
  have hl' : l = d.i ∨ l = d.j ∨ l = d.k := by unfold Triple.Outside at hi;tauto
  obtain ⟨h₁,h₂,h₃⟩ := diameter_le hd
  have ht : ‖q l-q w.i‖ ≤ R := by
    rcases hl' with rfl | rfl | rfl <;> rcases ha with ha | ha <;>
      rw [ha] <;> first | exact h₁ | exact h₂ | exact h₃ | simpa | rw [norm_sub_rev];exact h₁
  have h₄ := center_far (w.mx hm) (q w.i) (q w.j) (q l)
  have h₅ := center_far (w.mx hm) (q w.i) (q w.j) (q w.k)
  refine (center_far (w.my hm) (w.g hm q) (q w.k) (q l)).trans ?_
  unfold Triple.g
  linarith

end SixSeven.Flight
