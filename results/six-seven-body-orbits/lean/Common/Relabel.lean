import Common.Jacobi

/-! Relabeling a triple at different times need not preserve which pair
is closest. Its center, radius and collapsed energy are invariant. -/
noncomputable section
namespace SixSeven.Triple
open NBody
variable {n : ℕ} {t w : Triple n}

instance : Finite (Triple n) := Finite.of_injective (fun t : Triple n => (t.i,t.j,t.k)) (by
  rintro ⟨i,j,k,_,_,_⟩ ⟨i',j',k',_,_,_⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl)

lemma Same.sum {E : Type*} [AddCommMonoid E] (h : t.Same w) (f : Fin n → E) :
    f t.i + f t.j + f t.k = f w.i + f w.j + f w.k := by
  classical
  have he (b : Triple n) :
      (∑ l, if b.Outside l then 0 else f l) = f b.i + f b.j + f b.k := by
    rw [b.sum_inside _ (by intro l hl; simp [hl])]
    simp [Outside]
  rw [← he t,← he w]
  exact Finset.sum_congr rfl fun l _ => if_congr (h l) rfl rfl

variable [Setting] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma Same.cm_eq (h : t.Same w) (q : Config (Fin n)) : t.cm hm q = w.cm hm q := by
  have hp := add_pos (add_pos (hm t.i) (hm t.j)) (hm t.k)
  apply smul_right_injective Space hp.ne'
  dsimp only
  rw [t.center_eq, h.sum m, w.center_eq]
  exact h.sum (fun l => m l • q l)

lemma Same.S_eq (h : t.Same w) (q : Config (Fin n)) : t.S hm q = w.S hm q := by
  have ht := t.inertia_eq hm q
  have he := h.sum (fun l => m l * ‖q l‖^2)
  rw [he, h.sum m, h.cm_eq hm, w.inertia_eq hm] at ht
  exact congrArg Real.sqrt (add_left_cancel ht).symm

lemma Same.collapse_eq (h : t.Same w) (q : Config (Fin n)) :
    t.collapse hm q = w.collapse hm q := by
  funext l
  have he : (l = t.i ∨ l = t.j ∨ l = t.k) ↔ (l = w.i ∨ l = w.j ∨ l = w.k) := by
    simpa only [Outside,not_and_or,not_not] using not_congr (h l)
  simp only [collapse, he, h.cm_eq hm]

lemma Same.energy_eq (h : t.Same w) (q u : Config (Fin n)) :
    t.Hstar hm q u = w.Hstar hm q u := by
  simp only [Hstar,h.collapse_eq hm]

lemma Same.separated (h : t.Same w) {q : Config (Fin n)} {Q : ℝ}
    (hq : t.Qge hm q Q) : w.Qge hm q Q :=
  ⟨fun l hl => by rw [← h.cm_eq hm]; exact hq.1 l ((h l).mpr hl),
   fun l b hl hb => hq.2 l b ((h l).mpr hl) ((h b).mpr hb)⟩

theorem closest_exists (t : Triple n) (q : Config (Fin n)) :
    ∃ w, t.Same w ∧ w.Closest q := by
  rcases le_total ‖q t.k - q t.i‖ ‖q t.k - q t.j‖ with h|h
  · rcases le_total ‖t.x q‖ ‖q t.k - q t.i‖ with he|he
    · exact ⟨t, fun _ => Iff.rfl, he, he.trans h⟩
    refine ⟨⟨t.i,t.k,t.j,t.hik,t.hij,t.hjk.symm⟩,?_,he,?_⟩
    · intro l; simp only [Outside]; tauto
    · rwa [norm_sub_rev (q t.j) (q t.k)]
  · rcases le_total ‖t.x q‖ ‖q t.k - q t.j‖ with he|he
    · exact ⟨t, fun _ => Iff.rfl, he.trans h, he⟩
    refine ⟨⟨t.j,t.k,t.i,t.hjk,t.hij.symm,t.hik.symm⟩,?_,?_,?_⟩
    · intro l; simp only [Outside]; tauto
    · change ‖q t.k - q t.j‖ ≤ ‖q t.i - q t.j‖
      rw [norm_sub_rev (q t.i)]
      exact he
    · change ‖q t.k - q t.j‖ ≤ ‖q t.i - q t.k‖
      rwa [norm_sub_rev (q t.i)]

end SixSeven.Triple
