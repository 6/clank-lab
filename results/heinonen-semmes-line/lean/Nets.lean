import Reduction

open scoped Classical

noncomputable section

namespace LineCase

universe u
variable {X : Type u} [MetricSpace X]

theorem net (F : Finset X) {s : ℝ} (hs : 0 < s) :
    ∃ S : Finset X, S ⊆ F ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y) ∧
      ∀ x ∈ F, ∃ y ∈ S, dist x y < s := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨S, hSF, hsep, hcover⟩ := ih
    by_cases ha : ∃ y ∈ S, dist a y < s
    · refine ⟨S, fun x hx => Finset.mem_insert_of_mem (hSF hx), hsep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hcover x hx
    · refine ⟨insert a S, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hSF hx)
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa | hx
        · subst x
          rcases Finset.mem_insert.mp hy with hya | hy
          · subst y
            exact (hxy rfl).elim
          · exact le_of_not_gt fun h => ha ⟨y, hy, h⟩
        · rcases Finset.mem_insert.mp hy with hya | hy
          · subst y
            rw [dist_comm]
            exact le_of_not_gt fun h => ha ⟨x, hx, h⟩
          · exact hsep x hx y hy hxy
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx
        · subst x
          exact ⟨a, Finset.mem_insert_self _ _, by simpa only [dist_self] using hs⟩
        · obtain ⟨y, hy, hxy⟩ := hcover x hx
          exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩

theorem color (S : Finset X) (r : ℝ) (P : ℕ)
    (hp : ∀ x ∈ S, (S.filter (fun y => dist x y ≤ r)).card ≤ P) :
    ∃ g : X → Fin (P + 1), ∀ x ∈ S, ∀ y ∈ S,
      dist x y ≤ r → g x = g y → x = y := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert a S ha ih =>
    have hsub (x : X) :
        S.filter (fun y => dist x y ≤ r) ⊆ (insert a S).filter (fun y => dist x y ≤ r) := by
      intro y hy
      obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy, hxy⟩
    obtain ⟨g, hg⟩ := ih fun x hx =>
      (Finset.card_le_card (hsub x)).trans (hp x (Finset.mem_insert_of_mem hx))
    let used := (S.filter (fun y => dist a y ≤ r)).image g
    have hused : used.card ≤ P :=
      Finset.card_image_le.trans <|
        (Finset.card_le_card (hsub a)).trans (hp a (Finset.mem_insert_self _ _))
    obtain ⟨c, hc⟩ : ∃ c : Fin (P + 1), c ∉ used := by
      by_contra! h
      have huniv : (Finset.univ : Finset (Fin (P + 1))) ⊆ used := fun c _ => h c
      have hcard : P + 1 ≤ used.card := by simpa using Finset.card_le_card huniv
      exact Nat.not_succ_le_self P (hcard.trans hused)
    refine ⟨fun x => if x = a then c else g x, ?_⟩
    have hne : ∀ y ∈ S, dist a y ≤ r → g y ≠ c := by
      intro y hy hay he
      exact hc (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hay⟩, he⟩)
    have hya : ∀ y ∈ S, y ≠ a := fun y hy he => ha (he ▸ hy)
    intro x hx y hy hxy he
    rcases Finset.mem_insert.mp hx with hxa | hx
    · subst x
      rcases Finset.mem_insert.mp hy with h | hy
      · exact h.symm
      · exact (hne y hy hxy (by simpa [hya y hy] using he.symm)).elim
    · rcases Finset.mem_insert.mp hy with h | hy
      · subst y
        exact (hne x hx (by rwa [dist_comm]) (by simpa [hya x hx] using he)).elim
      · exact hg x hx y hy hxy (by simpa [hya x hx, hya y hy] using he)

/-- Dyadic scales based at the diameter bracket every positive distance in a finite sample. -/
theorem scales (F : Finset X) (hF : 1 < F.card) :
    ∃ (s : ℕ → ℝ) (N : ℕ),
      (∀ i, 0 < s i) ∧
      (∀ i, s (i + 1) = s i / 2) ∧
      (∃ a ∈ F, ∃ b ∈ F, s 0 ≤ dist a b) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y →
        ∃ i < N, s i ≤ dist x y ∧ dist x y < 2 * s i) ∧
      s 0 = Metric.diam (F : Set X) ∧
      (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ s 0) ∧
      (∀ i j, s (i + j) = s i / 2 ^ j) ∧ Antitone s := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hF
  let D := Metric.diam (F : Set X)
  have hle (x : X) (hx : x ∈ F) (y : X) (hy : y ∈ F) : dist x y ≤ D :=
    Metric.dist_le_diam_of_mem (Finset.finite_toSet F).isCompact.isBounded hx hy
  have hD : 0 < D := (dist_pos.mpr hab).trans_le (hle a ha b hb)
  let s (i : ℕ) : ℝ := D / 2 ^ i
  have hs0 : s 0 = D := by simp [s]
  have hspos (i : ℕ) : 0 < s i := div_pos hD (pow_pos zero_lt_two _)
  have hsadd (i j : ℕ) : s (i + j) = s i / 2 ^ j := by
    simp only [s, pow_add, div_mul_eq_div_div]
  have hsucc (i : ℕ) : s (i + 1) = s i / 2 := by simpa using hsadd i 1
  have hanti : Antitone s := antitone_nat_of_succ_le fun i => by
    rw [hsucc]
    linarith [hspos i]
  obtain ⟨⟨a', b'⟩, hp, hmax⟩ :=
    Finset.exists_max_image (F ×ˢ F) (fun p => dist p.1 p.2)
      ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
  obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hp
  have hdiam : D ≤ dist a' b' :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
      hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hex (x y : X) (hxy : x ≠ y) : ∃ i, s i ≤ dist x y := by
    obtain ⟨i, hi⟩ :=
      pow_unbounded_of_one_lt (D / dist x y) (by norm_num : (1 : ℝ) < 2)
    refine ⟨i, (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) i)).2 ?_⟩
    rw [mul_comm]
    exact ((div_lt_iff₀ (dist_pos.mpr hxy)).1 hi).le
  let k (x y : X) : ℕ := if h : x ≠ y then Nat.find (hex x y h) else 0
  let N := (F ×ˢ F).sup (fun p => k p.1 p.2) + 1
  refine ⟨s, N, hspos, hsucc, ⟨a', ha', b', hb', hs0.trans_le hdiam⟩,
    ?_, hs0, ?_, hsadd, hanti⟩
  · intro x hx y hy hxy
    let i := Nat.find (hex x y hxy)
    have hik : k x y = i := by simp [k, hxy, i]
    have hikN : k x y < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p => k p.1 p.2) (b := (x, y))
        (Finset.mem_product.mpr ⟨hx, hy⟩))
    have hlow : s i ≤ dist x y := Nat.find_spec (hex x y hxy)
    refine ⟨i, hik ▸ hikN, hlow, ?_⟩
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hi, hs0]
      linarith [hle x hx y hy]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      have hprev : dist x y < s j :=
        lt_of_not_ge (Nat.find_min (hex x y hxy) (show j < i by omega))
      rw [hj, hsucc]
      linarith
  · intro x hx y hy
    rw [hs0]
    exact hle x hx y hy

end LineCase
