import TauW.ExpressionsW

/-! Counting exposed vertices while eliminating one member of the sum at a time. -/

namespace TauNewton.W

variable {R : Type*} [CommRing R]

noncomputable def vertices (g : Poly R) : Finset Point :=
  exposed Set.univ g

theorem mem_vertices {g : Poly R} {p : Point} :
    p ∈ vertices g ↔ IsVertex g.coeff.support p := by
  classical
  simp only [vertices, exposed, Finset.mem_filter, Set.mem_univ, true_and, IsVertex, Exposes]

/-- All differences whose perpendiculars could cause a tie in the support. -/
def cuts (g : Poly R) : Finset Point :=
  ((g.coeff.support ×ˢ g.coeff.support).image fun ab => ab.1 - ab.2).erase 0

def Avoids (E : Finset Point) (w : Point) : Prop :=
  ∀ e ∈ E, wt w e ≠ 0

theorem Avoids.mono {E F : Finset Point} {w : Point} (h : Avoids F w) (hsub : E ⊆ F) :
    Avoids E w := fun e he => h e (hsub he)

theorem cuts_ne_zero {g : Poly R} {x : Point} (hx : x ∈ cuts g) : x ≠ 0 :=
  (Finset.mem_erase.mp hx).1

theorem exists_lowest {g : Poly R} (hg : g ≠ 0) {w : Point} (hw : Avoids (cuts g) w) :
    ∃ p, Lowest w g p := by
  have hne : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hg (AddMonoidAlgebra.coeff_eq_zero.mp h))
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image g.coeff.support (wt w) hne
  refine ⟨a, ha, fun b hb hba => ?_⟩
  have hcut : b - a ∈ cuts g := Finset.mem_erase.mpr
    ⟨sub_ne_zero.mpr hba, Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, rfl⟩⟩
  have hdiff := hw _ hcut
  rw [wt_sub_point] at hdiff
  exact (hmin b hb).lt_of_ne (Ne.symm (sub_ne_zero.mp hdiff))

theorem expose_avoids {E : Finset Point} (hE : ∀ e ∈ E, e ≠ 0)
    {g : Poly R} {p : Point} (hp : p ∈ vertices g) :
    ∃ w, Avoids E w ∧ Lowest w g p := by
  obtain ⟨w, hw, he⟩ := expose_input (fun e : E => e.val)
    (fun e => hE e e.property) _ _ (mem_vertices.mp hp)
  exact ⟨w, fun e he' => hw ⟨e, he'⟩, (mem_vertices.mp hp).1, he⟩

private theorem rolle_count [IsDomain R] (Q : Powers R) {d z : Point} {U : Set Point}
    {P g : Poly R} (hP : P ≠ 0)
    (hker : ∀ x, wt d x = 0 → Parallel z x)
    (hU : ∀ w ∈ U, 0 < wt w z)
    (hcut : ∀ w ∈ U, Avoids (cuts P) w) :
    (exposed U g).card ≤ (vertices P).card *
      ((exposed U (bracket Q d P g)).card + 1) := by
  classical
  let Ue (e : Point) : Set Point := {w | w ∈ U ∧ Lowest w P e}
  let C := (vertices P).biUnion fun e => exposed (Ue e) g
  have hsub : exposed U g ⊆ C := by
    intro v hv
    obtain ⟨w, hw, hgv⟩ := mem_exposed.mp hv
    obtain ⟨e, he⟩ := exists_lowest hP (hcut w hw)
    refine Finset.mem_biUnion.mpr ⟨e, ?_, mem_exposed.mpr ⟨w, ⟨hw, he⟩, hgv⟩⟩
    exact mem_exposed.mpr ⟨w, Set.mem_univ w, he⟩
  have hpiece (e : Point) :
      (exposed (Ue e) g).card ≤ (exposed U (bracket Q d P g)).card + 1 := by
    have h := rolle (P := P) (g := g) (U := Ue e) Q hker
      (fun w hw => hU w hw.1) (fun _ hw => hw.2)
    exact h.trans (Nat.add_le_add_right (Finset.card_le_card
      (exposed_mono (fun _ hw => hw.1) _)) 1)
  calc
    _ ≤ C.card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ vertices P, (exposed (Ue e) g).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ vertices P, ((exposed U (bracket Q d P g)).card + 1) :=
      Finset.sum_le_sum (fun e _ => hpiece e)
    _ = _ := by simp

noncomputable def weighted (l : List (Poly R × Poly R)) : Poly R :=
  (l.map fun bg => bg.1 * bg.2).sum

noncomputable def bracketMembers (Q : Powers R) (d : Point) (P : Poly R) (l : List (Poly R × Poly R)) :
    List (Poly R × Poly R) :=
  l.map fun bg => (bg.1, bracket Q d P bg.2)

private theorem bracket_weighted (Q : Powers R) (d : Point) (P : Poly R)
    (l : List (Poly R × Poly R)) (hb : ∀ bg ∈ l, shift Q d bg.1 = bg.1) :
    bracket Q d P (weighted l) = weighted (bracketMembers Q d P l) := by
  induction l with
  | nil => simp [weighted, bracketMembers]
  | cons bg l ih =>
    simp only [weighted, bracketMembers, List.map_cons, List.sum_cons, map_add]
    rw [bracket_mul_fixed Q d P bg.1 bg.2 (hb bg (List.mem_cons_self ..))]
    have h := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    exact congrArg (bg.1 * bracket Q d P bg.2 + ·) h

/-- The bound for a chain with `r` remaining members of at most `a` products each. -/
def chainBound (B : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, a => max 1 (B a) * (chainBound B r (2 * a * a) + 1)

private theorem nextSize_ge (a : ℕ) : a ≤ 2 * a * a := by
  cases a with
  | zero => simp
  | succ a =>
    simpa only [one_mul] using Nat.mul_le_mul_right (a + 1)
      (show 1 ≤ 2 * (a + 1) by omega)

theorem chain [IsDomain R] (Q : Powers R) (d : Point) (D : Finset Point)
    (B : ℕ → ℕ) (hB : ∀ a (g : Poly R), SumOf D a g → (vertices g).card ≤ B a)
    (r a : ℕ) (l : List (Poly R × Poly R)) (hl : l.length ≤ r)
    (hb : ∀ bg ∈ l, shift Q d bg.1 = bg.1)
    (hg : ∀ bg ∈ l, SumOf D a bg.2) :
    ∃ E : Finset Point, (∀ x ∈ E, x ≠ 0) ∧
      ∀ (U : Set Point) (z : Point), (∀ x, wt d x = 0 → Parallel z x) →
        (∀ w ∈ U, Avoids E w) → (∀ w ∈ U, 0 < wt w z) →
        (exposed U (weighted l)).card ≤ chainBound B r a := by
  classical
  induction r generalizing a l with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    refine ⟨∅, by simp, ?_⟩
    intros
    simp [weighted, chainBound]
  | succ r ih =>
    cases l with
    | nil =>
      refine ⟨∅, by simp, ?_⟩
      intros
      simp [weighted]
    | cons bg l =>
      have hlen : l.length ≤ r := by simpa using hl
      have hb' : ∀ x ∈ l, shift Q d x.1 = x.1 :=
        fun x hx => hb x (List.mem_cons_of_mem _ hx)
      have hg' : ∀ x ∈ l, SumOf D a x.2 :=
        fun x hx => hg x (List.mem_cons_of_mem _ hx)
      by_cases hp : bg.2 = 0
      · obtain ⟨E, hE, hcount⟩ := ih (2 * a * a) l hlen hb'
          (fun x hx => (hg' x hx).mono (nextSize_ge a))
        refine ⟨E, hE, fun U z hker hcut hz => ?_⟩
        have hc := hcount U z hker hcut hz
        have hle : chainBound B r (2 * a * a) + 1 ≤
            max 1 (B a) * (chainBound B r (2 * a * a) + 1) := by
          simpa only [one_mul] using Nat.mul_le_mul_right
            (chainBound B r (2 * a * a) + 1) (le_max_left 1 (B a))
        simpa [weighted, hp, chainBound] using hc.trans ((Nat.le_succ _).trans hle)
      · let P := bg.2
        let l' := bracketMembers Q d P l
        have hP := hg bg (List.mem_cons_self ..)
        have hlen' : l'.length ≤ r := by simpa [l', bracketMembers] using hlen
        have hfixed' : ∀ x ∈ l', shift Q d x.1 = x.1 := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hb' y hy
        have hsize' : ∀ x ∈ l', SumOf D (2 * a * a) x.2 := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hP.bracket (hg' y hy) Q d
        obtain ⟨E, hE, hcount⟩ := ih (2 * a * a) l' hlen' hfixed' hsize'
        refine ⟨cuts P ∪ E, ?_, fun U z hker hcut hz => ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact cuts_ne_zero hx
          · exact hE x hx
        have hc := hcount U z hker
          (fun w hw => (hcut w hw).mono Finset.subset_union_right) hz
        have heq : bracket Q d P (weighted (bg :: l)) = weighted l' := by
          have h := bracket_weighted Q d P (bg :: l) hb
          change bracket Q d P (weighted (bg :: l)) =
            bg.1 * bracket Q d P P + weighted l' at h
          simpa using h
        have hr := rolle_count Q (P := P) (g := weighted (bg :: l)) hp hker hz
          (fun w hw => (hcut w hw).mono Finset.subset_union_left)
        rw [heq] at hr
        exact hr.trans (Nat.mul_le_mul ((hB a P hP).trans (le_max_right 1 (B a)))
          (Nat.add_le_add_right hc 1))

end TauNewton.W
