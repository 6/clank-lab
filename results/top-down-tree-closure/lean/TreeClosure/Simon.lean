import TreeClosure.Published

/-!
# Simon's theorem on path congruences

Proves `Cited.SimonPaths`, as stated in `Published.lean`.

Write `x ~ y` for `R p q x y`. Steps, for a walk `x` from `p` to `q`:
* `back`: a walk `y` from `q` inside the edges of `x` has a return `y'` inside
  the edges of `x` with `x ~ x y y'`;
* `absorb`: `x c ~ x` for a loop `c` at `q` inside the edges of `x`;
* `step`, `main`: if `y` has the ends and edges of `x`, then each prefix `y₁` of
  `y` has `x ~ y₁ z` for some `z`, by induction on the prefix.
-/
namespace Cited

section
variable {V E : Type} {src tgt : E → V}

theorem walk_append {a b : List E} : ∀ {p q : V},
    Walk src tgt p (a ++ b) q ↔ ∃ r, Walk src tgt p a r ∧ Walk src tgt r b q := by
  induction a with
  | nil => intro p q; simp [Walk]
  | cons e a ih =>
    intro p q
    simp only [List.cons_append, Walk, ih]
    constructor
    · rintro ⟨h, r, h1, h2⟩; exact ⟨r, ⟨h, h1⟩, h2⟩
    · rintro ⟨r, ⟨h, h1⟩, h2⟩; exact ⟨h, r, h1, h2⟩

theorem Walk.append {a b : List E} {p q r : V} (h : Walk src tgt p a q)
    (h' : Walk src tgt q b r) : Walk src tgt p (a ++ b) r :=
  walk_append.2 ⟨q, h, h'⟩

/-- The hypotheses of Simon's theorem. -/
structure PathCong (src tgt : E → V) (R : V → V → List E → List E → Prop) : Prop where
  refl : ∀ p q l, Walk src tgt p l q → R p q l l
  symm : ∀ p q l l', R p q l l' → R p q l' l
  trans : ∀ p q l l' l'', R p q l l' → R p q l' l'' → R p q l l''
  ctx : ∀ p q r s u l l' w, Walk src tgt p u q → Walk src tgt q l r →
      Walk src tgt q l' r → Walk src tgt r w s → R q r l l' →
      R p s (u ++ l ++ w) (u ++ l' ++ w)
  idem : ∀ p l, Walk src tgt p l p → R p p (l ++ l) l
  comm : ∀ p l l', Walk src tgt p l p → Walk src tgt p l' p → R p p (l ++ l') (l' ++ l)

variable {R : V → V → List E → List E → Prop}

theorem PathCong.right (H : PathCong src tgt R) {p q s : V} {l l' w : List E}
    (h : Walk src tgt p l q) (h' : Walk src tgt p l' q) (hw : Walk src tgt q w s)
    (hR : R p q l l') : R p s (l ++ w) (l' ++ w) := by
  simpa using H.ctx p p q s [] l l' w rfl h h' hw hR

theorem PathCong.left (H : PathCong src tgt R) {p q s : V} {l l' u : List E}
    (hu : Walk src tgt p u q) (h : Walk src tgt q l s) (h' : Walk src tgt q l' s)
    (hR : R q s l l') : R p s (u ++ l) (u ++ l') := by
  simpa using H.ctx p q s s u l l' [] hu h h' rfl hR

/-- A walk can be continued by any of its own edges and then return. -/
theorem PathCong.edge (H : PathCong src tgt R) {p : V} {x : List E} {e : E}
    (hx : Walk src tgt p x (src e)) (he : e ∈ x) :
    ∃ y, Walk src tgt (tgt e) y (src e) ∧ (∀ g ∈ y, g ∈ x) ∧
      R p (src e) x (x ++ e :: y) := by
  obtain ⟨x1, x2, rfl⟩ := List.append_of_mem he
  obtain ⟨r, h1, h2⟩ := walk_append.1 hx
  obtain ⟨rfl, h3⟩ := h2
  have hl : Walk src tgt (src e) (e :: x2) (src e) := ⟨rfl, h3⟩
  refine ⟨x2, h3, by simp +contextual, ?_⟩
  have := H.left h1 (hl.append hl) hl (H.idem _ _ hl)
  simpa using H.symm _ _ _ _ this

theorem PathCong.back (H : PathCong src tgt R) {p : V} (y : List E) :
    ∀ {x : List E} {q r : V}, Walk src tgt p x q → Walk src tgt q y r →
      (∀ g ∈ y, g ∈ x) →
      ∃ y', Walk src tgt r y' q ∧ (∀ g ∈ y', g ∈ x) ∧ R p q x (x ++ (y ++ y')) := by
  induction y with
  | nil =>
    intro x q r hx hy _
    cases hy
    exact ⟨[], rfl, by simp, by simpa using H.refl _ _ _ hx⟩
  | cons e y ih =>
    intro x q r hx hy hs
    obtain ⟨rfl, hy⟩ := hy
    have he : e ∈ x := hs e (by simp)
    obtain ⟨z, hz, hzs, hR⟩ := H.edge hx he
    have hx' : Walk src tgt p (x ++ [e]) (tgt e) := hx.append ⟨rfl, rfl⟩
    obtain ⟨y', hy', hys, hR'⟩ := ih hx' hy (fun g hg => by
      have := hs g (by simp [hg]); simp [this])
    refine ⟨y' ++ z, hy'.append hz, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with h | h
      · have := hys g h
        simp only [List.mem_append, List.mem_singleton] at this
        rcases this with h | rfl
        · exact h
        · exact he
      · exact hzs g h
    · have := H.right hx' (hx'.append (hy.append hy')) hz hR'
      exact H.trans _ _ _ _ _ hR (by simpa using this)

theorem PathCong.absorb (H : PathCong src tgt R) {p q : V} {x c : List E}
    (hx : Walk src tgt p x q) (hc : Walk src tgt q c q) (hs : ∀ g ∈ c, g ∈ x) :
    R p q (x ++ c) x := by
  obtain ⟨d, hd, _, hR⟩ := H.back c hx hc hs
  have hcd := hc.append hd
  -- x c ~ x c d c ~ x c c d ~ x c d ~ x
  have h1 : R p q (x ++ c) ((x ++ (c ++ d)) ++ c) := H.right hx (hx.append hcd) hc hR
  have h2 : R q q ((c ++ d) ++ c) (c ++ (c ++ d)) := H.comm _ _ _ hcd hc
  have h3 : R q q (c ++ (c ++ d)) (c ++ d) := by
    simpa using H.right (hc.append hc) hc hd (H.idem _ _ hc)
  have h4 := H.left hx (hcd.append hc) hcd (H.trans _ _ _ _ _ h2 h3)
  refine H.trans _ _ _ _ _ h1 (H.trans _ _ _ _ _ ?_ (H.symm _ _ _ _ hR))
  simpa using h4

/-- Cut a walk at its last vertex with property `P`. -/
theorem cut_last (P : V → Prop) (z : List E) : ∀ {s q : V}, Walk src tgt s z q →
    (P s ∨ ∃ g ∈ z, P (tgt g)) →
    ∃ z1 z2 k, z = z1 ++ z2 ∧ Walk src tgt s z1 k ∧ Walk src tgt k z2 q ∧ P k ∧
      ∀ g ∈ z2, ¬ P (tgt g) := by
  induction z with
  | nil =>
    intro s q h hs
    exact ⟨[], [], s, rfl, rfl, h, by simpa using hs, by simp⟩
  | cons e z ih =>
    intro s q h hs
    by_cases hP : P (tgt e) ∨ ∃ g ∈ z, P (tgt g)
    · obtain ⟨rfl, h⟩ := h
      obtain ⟨z1, z2, k, rfl, h1, h2, h3, h4⟩ := ih h hP
      exact ⟨e :: z1, z2, k, rfl, ⟨rfl, h1⟩, h2, h3, h4⟩
    · have hn : ∀ g ∈ e :: z, ¬ P (tgt g) := by
        intro g hg hPg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hP (Or.inl hPg)
        · exact hP (Or.inr ⟨g, hg, hPg⟩)
      refine ⟨[], e :: z, s, rfl, rfl, h, ?_, hn⟩
      rcases hs with hs | ⟨g, hg, hPg⟩
      · exact hs
      · exact absurd hPg (hn g hg)

/-- Move the next edge `e` of the target walk to the front of the rest. -/
theorem PathCong.step (H : PathCong src tgt R) {p q : V} {y1 y2 z : List E} {e : E}
    (hy1 : Walk src tgt p y1 (src e)) (hy2 : Walk src tgt (tgt e) y2 q)
    (hz : Walk src tgt (src e) z q)
    (hE : ∀ g, g ∈ y1 ++ z ↔ g ∈ y1 ++ e :: y2) :
    ∃ z', Walk src tgt (tgt e) z' q ∧ R p q (y1 ++ z) (y1 ++ e :: z') ∧
      ∀ g, g ∈ y1 ++ e :: z' ↔ g ∈ y1 ++ e :: y2 := by
  by_cases he : e ∈ y1
  · -- `e` was used before: insert `e` and a return
    obtain ⟨w, hw, hws, hR⟩ := H.edge hy1 he
    refine ⟨w ++ z, hw.append hz, ?_, ?_⟩
    · simpa using H.right hy1 (hy1.append (show Walk src tgt (src e) (e :: w) _ from ⟨rfl, hw⟩)) hz hR
    · intro g
      rw [← hE g]
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | rfl | h | h)
        · exact Or.inl h
        · exact Or.inl he
        · exact Or.inl (hws g h)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
  · have hez : e ∈ z := by
      have := (hE e).2 (by simp)
      exact (List.mem_append.1 this).resolve_left he
    obtain ⟨z1, z2, rfl⟩ := List.append_of_mem hez
    obtain ⟨r, hz1, hr, hz2⟩ := walk_append.1 hz
    subst hr
    by_cases hsub : ∀ g ∈ z1, g ∈ y1
    · -- the loop `z1` is absorbed by `y1`
      have hez2 : Walk src tgt (src e) (e :: z2) q := ⟨rfl, hz2⟩
      refine ⟨z2, hz2, ?_, ?_⟩
      · simpa using H.right (hy1.append hz1) hy1 hez2 (H.absorb hy1 hz1 hsub)
      · intro g
        rw [← hE g]
        simp only [List.mem_append]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inl (hsub g h)
          · exact Or.inr h
    · -- otherwise `src e` can be reached again after `e`
      let P : V → Prop := fun v => ∃ d, Walk src tgt v d (src e) ∧
        ∀ g ∈ d, g ∈ y1 ++ (z1 ++ e :: z2)
      have hreach : P (tgt e) := by
        have ⟨g, hg, hgy⟩ : ∃ g ∈ z1, g ∉ y1 :=
          Classical.byContradiction fun h => hsub fun g hg =>
            Classical.byContradiction fun h' => h ⟨g, hg, h'⟩
        obtain ⟨a, b, hab⟩ := List.append_of_mem hg
        have hzz := hz1
        rw [hab] at hzz
        obtain ⟨_, _, rfl, hb⟩ := walk_append.1 hzz
        have hbs : ∀ f ∈ b, f ∈ y1 ++ (z1 ++ e :: z2) := by
          intro f hf; simp [hab, hf]
        have hgy2 : g ∈ e :: y2 := by
          have := (hE g).1 (by simp [hg])
          exact (List.mem_append.1 this).resolve_left hgy
        rcases List.mem_cons.1 hgy2 with rfl | hgy2
        · exact ⟨b, hb, hbs⟩
        · obtain ⟨c, d, hcd⟩ := List.append_of_mem hgy2
          have hyy := hy2
          rw [hcd] at hyy
          obtain ⟨_, hc, rfl, _⟩ := walk_append.1 hyy
          refine ⟨c ++ g :: b, hc.append ⟨rfl, hb⟩, ?_⟩
          intro f hf
          rcases List.mem_append.1 hf with h | h
          · exact (hE f).2 (by simp [hcd, h])
          · rcases List.mem_cons.1 h with rfl | h
            · simp [hg]
            · exact hbs f h
      obtain ⟨z3, z4, k, rfl, hz3, hz4, ⟨d, hd, hds⟩, hlast⟩ :=
        cut_last P z2 hz2 (Or.inl hreach)
      have hd' : ∀ g ∈ d, g ∈ y1 ++ (z1 ++ e :: z3) := by
        intro g hg
        obtain ⟨a, b, hab⟩ := List.append_of_mem hg
        have hdd := hd
        rw [hab] at hdd
        obtain ⟨_, _, _, hb⟩ := walk_append.1 hdd
        have hPg : P (tgt g) := ⟨b, hb, fun f hf => hds f (by simp [hab, hf])⟩
        have h4 : g ∉ z4 := fun h => hlast g h hPg
        have := hds g hg
        simp only [List.mem_append, List.mem_cons] at this ⊢
        rcases this with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd h h4
      have hez3 : Walk src tgt (src e) (e :: z3) k := ⟨rfl, hz3⟩
      have hx : Walk src tgt p (y1 ++ (z1 ++ e :: z3)) k := hy1.append (hz1.append hez3)
      obtain ⟨d', hd'w, hd's, hR⟩ := H.back d hx hd hd'
      have hl : Walk src tgt (src e) (e :: z3 ++ d) (src e) := hez3.append hd
      have h1 := H.right hx (hx.append (hd.append hd'w)) hz4 hR
      have h2 := H.ctx p _ _ q y1 _ _ (d' ++ z4) hy1 (hz1.append hl) (hl.append hz1)
        (hd'w.append hz4) (H.comm _ _ _ hz1 hl)
      refine ⟨z3 ++ d ++ z1 ++ d' ++ z4,
        (((hz3.append hd).append hz1).append hd'w).append hz4, ?_, ?_⟩
      · refine H.trans _ _ _ _ _ (by simpa using h1) (by simpa using h2)
      · intro g
        rw [← hE g]
        have a1 := hd' g
        have a2 := hd's g
        simp only [List.mem_append, List.mem_cons] at a1 a2 ⊢
        constructor
        · rintro (h | h | (((h | h) | h) | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · rcases a1 h with h | h | h | h <;> simp [h]
          · exact Or.inr (Or.inl h)
          · rcases a2 h with h | h | h | h <;> simp [h]
          · simp [h]
        · rintro (h | h | h | h | h) <;> simp [h]

theorem PathCong.main (H : PathCong src tgt R) {p q : V} (y2 : List E) :
    ∀ {r : V} {y1 z : List E}, Walk src tgt p y1 r → Walk src tgt r y2 q →
      Walk src tgt r z q → (∀ g, g ∈ y1 ++ z ↔ g ∈ y1 ++ y2) →
      R p q (y1 ++ z) (y1 ++ y2) := by
  induction y2 with
  | nil =>
    intro r y1 z h1 h2 hz hE
    cases h2
    simpa using H.absorb h1 hz (fun g hg => by simpa using (hE g).1 (by simp [hg]))
  | cons e y2 ih =>
    intro r y1 z h1 h2 hz hE
    obtain ⟨rfl, h2⟩ := h2
    obtain ⟨z', hz', hR, hE'⟩ := H.step h1 h2 hz hE
    have := ih (y1 := y1 ++ [e]) (h1.append ⟨rfl, rfl⟩) h2 hz' (by simpa using hE')
    exact H.trans _ _ _ _ _ hR (by simpa using this)

end

/-- **I. Simon's theorem.** -/
theorem simonPaths : SimonPaths := by
  intro V E src tgt R h1 h2 h3 h4 h5 h6 p q l l' hl hl' hE
  exact PathCong.main (R := R) ⟨h1, h2, h3, h4, h5, h6⟩ l' (y1 := []) rfl hl' hl (by simpa using hE)

end Cited
