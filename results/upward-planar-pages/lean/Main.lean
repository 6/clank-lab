import Drawing

/-!
# Upward planar digraphs need arbitrarily many pages
-/

namespace UpwardBooks

open Upward (Sweep Layout)

/-- The digraph of a picture. -/
def Picture.graph (P : Picture) : Digraph (Fin P.N) where
  Adj u v := P.Arc u v

/-- A picture is an upward planar drawing of its digraph. -/
theorem Good.upwardPlanar {P : Picture} (G : Good P) : UpwardPlanar P.graph := by
  classical
  choose e he hu hv using fun (u v : Fin P.N) (h : P.graph.Adj u v) => h
  let H : ∀ u v : Fin P.N, unitInterval → ℝ := fun u v t => P.y u + t * (P.y v - P.y u)
  have up : ∀ u v (h : P.graph.Adj u v), P.y u < P.y v := fun u v h => by
    have := G.up _ (he u v h); rwa [hu, hv] at this
  have lo : ∀ u v (_ : P.graph.Adj u v) t, P.y u ≤ H u v t := fun u v h t => by
    have := up u v h
    have := mul_nonneg t.2.1 (sub_nonneg.mpr this.le)
    simp only [H]; linarith
  have hi : ∀ u v (_ : P.graph.Adj u v) t, H u v t ≤ P.y v := fun u v h t => by
    have := up u v h
    have := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr this.le)
    simp only [H]; linarith
  refine ⟨{
    point := fun v => (P.x v, P.y v)
    point_injective := fun u v h => Fin.ext (G.inj u u.2 v v.2 (congrArg Prod.fst h)
      (congrArg Prod.snd h))
    curve := fun u v h =>
      { toFun := fun t => ((e u v h).c (H u v t), H u v t)
        continuous_toFun := by
          have := G.c_cont _ (he u v h)
          fun_prop
        source' := by
          have := G.c_start _ (he u v h)
          rw [hu] at this
          simp [H, this]
        target' := by
          have := G.c_end _ (he u v h)
          rw [hv] at this
          simp [H, this] }
    rising := ?_
    avoids := ?_
    planar := ?_ }⟩
  · intro u v h s t st
    have := mul_lt_mul_of_pos_right (show (s : ℝ) < t from st) (sub_pos.mpr (up u v h))
    change H u v s < H u v t
    simp only [H]; linarith
  · intro u v h t w eq
    have e1 : (e u v h).c (H u v t) = P.x w := congrArg Prod.fst eq
    have e2 : H u v t = P.y w := congrArg Prod.snd eq
    have := G.avoid _ (he u v h) w w.2 (by rw [hu, ← e2]; exact lo u v h t)
      (by rw [hv, ← e2]; exact hi u v h t) (by rw [← e2, e1])
    rw [hu, hv] at this
    exact this.imp Fin.ext Fin.ext
  · intro u v h u' v' h' s t ne eq
    have e1 : (e u v h).c (H u v s) = (e u' v' h').c (H u' v' t) := congrArg Prod.fst eq
    have e2 : H u v s = H u' v' t := congrArg Prod.snd eq
    have dif : e u v h ≠ e u' v' h' := by
      intro eq'
      apply ne
      have a1 := hu u v h
      have a2 := hv u v h
      rw [eq', hu] at a1
      rw [eq', hv] at a2
      rw [Prod.mk.injEq]
      exact ⟨Fin.ext a1.symm, Fin.ext a2.symm⟩
    obtain ⟨a, ha, h1, h2⟩ := G.planar _ (he u v h) _ (he u' v' h') dif (H u v s)
      (by rw [hu]; exact lo u v h s) (by rw [hv]; exact hi u v h s)
      (by rw [hu, e2]; exact lo u' v' h' t) (by rw [hv, e2]; exact hi u' v' h' t)
      (by rw [e1, e2])
    exact ⟨⟨a, ha⟩, Prod.ext h2.symm h1.symm⟩

/-- The initial picture: a vertical directed path. -/
def line (n : ℕ) : Picture where
  N := n
  x := fun _ => 0
  y := fun a => a
  arcs := {e | ∃ k, k + 1 < n ∧ e = ⟨k, k + 1, fun _ => 0⟩}
  f := fun _ => 0
  l := List.range n

theorem line_good (n : ℕ) : Good (line n) where
  mem := by rintro _ ⟨k, hk, rfl⟩; exact ⟨by simp only [line]; omega, hk⟩
  front_mem := fun a ha => ⟨List.mem_range.mp ha, rfl⟩
  front_up := List.pairwise_lt_range.imp fun h => by simpa [line] using h
  front_arc := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [line, List.length_range] at hi
    simp only [line, List.getElem_range]
    exact ⟨_, ⟨i, hi, rfl⟩, rfl, rfl⟩
  f_cont := continuous_const
  c_cont := by rintro _ ⟨k, hk, rfl⟩; exact continuous_const
  up := by rintro _ ⟨k, hk, rfl⟩; simp [line]
  c_start := by rintro _ ⟨k, hk, rfl⟩; rfl
  c_end := by rintro _ ⟨k, hk, rfl⟩; rfl
  below := by rintro _ ⟨k, hk, rfl⟩ h _ _; exact le_rfl
  left := fun _ _ => le_rfl
  inj := fun a _ b _ _ h => by simpa [line] using h
  avoid := by
    rintro _ ⟨k, hk, rfl⟩ a ha h1 h2 _
    simp only [line, Nat.cast_le] at h1 h2
    change a = k ∨ a = k + 1
    omega
  planar := by
    have key : ∀ k k' : ℕ, k < k' → k' + 1 < n → ∀ h : ℝ, h ≤ ((k + 1 : ℕ) : ℝ) → (k' : ℝ) ≤ h →
        ∃ a < n, (a : ℝ) = h ∧ (0 : ℝ) = 0 := by
      intro k k' lt hk' h h1 h2
      have : ((k + 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast lt
      exact ⟨k', by omega, by linarith, rfl⟩
    rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ ne h h1 h2 h3 h4 _
    rcases lt_trichotomy k k' with lt | rfl | lt
    · exact key k k' lt hk' h h2 h3
    · exact absurd rfl ne
    · exact key k' k lt hk h h4 h1

theorem two_le {m n : ℕ} (w : Sweep m n) : 2 ≤ m := by
  induction w with
  | face i j => omega
  | pad a w b ih => omega
  | join w z ih _ => exact ih

/-- For every `p` there is a finite upward planar digraph with no upward book
embedding on `p` pages. -/
theorem upwardPlanar_pages_unbounded : Statement := by
  classical
  intro p
  obtain ⟨n, w, impossible⟩ := Upward.no_constant p
  have hn := two_le w
  obtain ⟨P, r, G, -, -, -, sub, -, tr⟩ := realize w (line n) (line_good n) [] (List.range n) []
    (by simp [line]) (by simp)
  refine ⟨P.N, P.graph, G.upwardPlanar, ⟨fun B => impossible ?_⟩⟩
  -- the drawing has an arc, so there is at least one page
  have first : (⟨0, 1, fun _ => 0⟩ : Drawn) ∈ P.arcs := sub ⟨0, by omega, rfl⟩
  have p0 : Nonempty (Fin p) := ⟨B.page ⟨0, (G.mem _ first).1⟩ ⟨1, (G.mem _ first).2⟩
    ⟨_, first, rfl, rfl⟩⟩
  let g : Layout p :=
    { E := fun s t => ∃ u v, ∃ _ : P.graph.Adj u v, B.position u = s ∧ B.position v = t
      page := fun s t =>
        if h : ∃ u v, ∃ _ : P.graph.Adj u v, B.position u = s ∧ B.position v = t then
          B.page h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
        else p0.some
      up := by rintro _ _ ⟨u, v, h, rfl, rfl⟩; exact B.forward u v h
      legal := by
        intro a b c d h1 h2 ab bc cd
        rw [dite_eq_left h1, dite_eq_left h2]
        obtain ⟨e1, e2⟩ := h1.choose_spec.choose_spec.choose_spec
        obtain ⟨e3, e4⟩ := h2.choose_spec.choose_spec.choose_spec
        apply B.noncrossing
        · rw [e1, e3]; exact ab
        · rw [e3, e2]; exact bc
        · rw [e2, e4]; exact cd }
  let σ : ℕ → ℕ := fun a => if h : a < P.N then B.position ⟨a, h⟩ else 0
  have hσ : ∀ a (h : a < P.N), σ a = B.position ⟨a, h⟩ := fun a h => dite_eq_left h
  refine ⟨g, _, _, _, tr p g σ ?_ ?_⟩
  · intro a ha b hb e
    rw [hσ a ha, hσ b hb] at e
    exact congrArg Fin.val (B.position_injective e)
  · intro e he
    exact ⟨⟨e.u, (G.mem e he).1⟩, ⟨e.v, (G.mem e he).2⟩, ⟨e, he, rfl, rfl⟩,
      (hσ _ _).symm, (hσ _ _).symm⟩

/-- No constant number of pages is enough. -/
theorem no_constant_number_of_pages :
    ¬ ∃ p : ℕ, ∀ (n : ℕ) (G : Digraph (Fin n)), UpwardPlanar G → Nonempty (UpwardBook G p) := by
  rintro ⟨p, h⟩
  obtain ⟨n, G, planar, none⟩ := upwardPlanar_pages_unbounded p
  exact (h n G planar).elim none.false

end UpwardBooks
