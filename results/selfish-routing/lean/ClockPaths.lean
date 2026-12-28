import Reduction

/-! Earliest clocks with a lower bound on the time at each vertex. -/

namespace Traffic.ClockPaths

open Finset
noncomputable section

variable (G : Network)

/-- Access at a fixed rank using only edges that fit between the clocks. -/
inductive Reach (T : G.V → ℝ → ℝ) (z : ℝ) : G.V → Prop
  | start : Reach T z G.src
  | step {e : G.E} : Reach T z (G.tail e) →
      T (G.tail e) z + G.delay e ≤ T (G.head e) z → Reach T z (G.head e)

variable (L : G.V → ℝ → ℝ)

private def advance (e : G.E) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  max (L (G.head e) z) (f z + G.delay e)

/-- A simple path, recording the visited vertices and its entire arrival function. -/
private inductive Path : G.V → Finset G.V → (ℝ → ℝ) → Prop
  | start : Path G.src {G.src} (L G.src)
  | step {vset : Finset G.V} {f : ℝ → ℝ} {e : G.E} :
      Path (G.tail e) vset f → G.head e ∉ vset →
      Path (G.head e) (insert (G.head e) vset) (advance G L e f)

variable {G L} {v : G.V} {s : Finset G.V} {f : ℝ → ℝ}

private theorem nondecreasing_step (e : G.E) (f : ℝ → ℝ) (z : ℝ) :
    f z ≤ advance G L e f z :=
  (le_add_of_nonneg_right (G.delayNN e)).trans (le_max_right _ _)

private theorem pathPrefix (p : Path G L v s f) (w : G.V) (hw : w ∈ s) :
    ∃ t g, Path G L w t g ∧ ∀ z, g z ≤ f z := by
  induction p with
  | start =>
    obtain rfl := mem_singleton.mp hw
    exact ⟨_, _, .start, fun _ => le_rfl⟩
  | @step s f e p fresh ih =>
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨_, _, .step p fresh, fun _ => le_rfl⟩
    obtain ⟨t, g, q, h⟩ := ih hw
    exact ⟨t, g, q, fun z => (h z).trans (nondecreasing_step e f z)⟩

/-- Extending a simple path might close a cycle. Its earlier prefix then suffices. -/
private theorem extend {e : G.E} (p : Path G L (G.tail e) s f) :
    ∃ t g, Path G L (G.head e) t g ∧ ∀ z, g z ≤ advance G L e f z := by
  by_cases h : G.head e ∈ s
  · obtain ⟨t, g, q, hq⟩ := pathPrefix p _ h
    exact ⟨t, g, q, fun z => (hq z).trans (nondecreasing_step e f z)⟩
  exact ⟨_, _, .step p h, fun _ => le_rfl⟩

private theorem hasPath (L : G.V → ℝ → ℝ) (a : Access G v) :
    ∃ s f, Path G L v s f := by
  induction a with
  | start => exact ⟨_, _, .start⟩
  | @step e _ ih =>
    obtain ⟨s, f, p⟩ := ih
    obtain ⟨t, g, q, _⟩ := extend (e := e) p
    exact ⟨t, g, q⟩

/-- A common finite pool for arrival functions of paths visiting at most n vertices. -/
private theorem finitePool (G : Network) (L : G.V → ℝ → ℝ) (n : ℕ) :
    ∃ P : Finset (ℝ → ℝ), ∀ {v s f}, Path G L v s f → s.card ≤ n → f ∈ P := by
  classical
  induction n with
  | zero =>
    refine ⟨{L G.src}, ?_⟩
    intro v s f p hs
    cases p with
    | start => exact mem_singleton_self _
    | step _ fresh => simp [card_insert_of_notMem fresh] at hs
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨insert (L G.src) (univ.biUnion fun e => P.image (advance G L e)), ?_⟩
    intro v s f p hs
    cases p with
    | start => exact mem_insert_self _ _
    | @step s f e p fresh =>
      rw [card_insert_of_notMem fresh] at hs
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨e, mem_univ _, mem_image_of_mem _ (hP p (Nat.le_of_succ_le_succ hs))⟩)


private theorem path_regular
    (hL : ∀ v, ContinuousOn (L v) (Set.Icc 0 1) ∧ StrictMonoOn (L v) (Set.Icc 0 1))
    (p : Path G L v s f) :
    ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) := by
  induction p with
  | start => exact hL _
  | @step s f e _ _ ih =>
    refine ⟨(hL (G.head e)).1.sup (ih.1.add continuousOn_const), ?_⟩
    intro a ha b hb hab
    exact max_lt_max ((hL _).2 ha hb hab) (add_lt_add_left (ih.2 ha hb hab) _)

private structure Optimal (G : Network) (L T : G.V → ℝ → ℝ) : Prop where
  least : ∀ {v s f}, Path G L v s f → ∀ z, T v z ≤ f z
  attained : ∀ v z, ∃ s f, Path G L v s f ∧ T v z = f z

private theorem exists_optimal (G : Network) (ha : ∀ v, Access G v) (L : G.V → ℝ → ℝ)
    (hL : ∀ v, ContinuousOn (L v) (Set.Icc 0 1) ∧ StrictMonoOn (L v) (Set.Icc 0 1)) :
    ∃ T : G.V → ℝ → ℝ, Optimal G L T ∧
      ∀ v, ContinuousOn (T v) (Set.Icc 0 1) ∧ StrictMonoOn (T v) (Set.Icc 0 1) := by
  classical
  obtain ⟨P, hP⟩ := finitePool G L (Fintype.card G.V)
  let A (v : G.V) := P.filter fun f => ∃ s, Path G L v s f
  have mem {v s f} (p : Path G L v s f) : f ∈ A v :=
    mem_filter.mpr ⟨hP p (card_le_univ _), s, p⟩
  have ne (v) : (A v).Nonempty := by
    obtain ⟨s, f, p⟩ := hasPath L (ha v)
    exact ⟨f, mem p⟩
  have reg (v) (f) (hf : f ∈ A v) :
      ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) := by
    obtain ⟨s, p⟩ := (mem_filter.mp hf).2
    exact path_regular hL p
  let T (v : G.V) (z : ℝ) := (A v).inf' (ne v) fun f => f z
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro v s f p z
    exact inf'_le (fun g => g z) (mem p)
  · intro v z
    obtain ⟨f, hf, he⟩ := exists_mem_eq_inf' (ne v) (fun g => g z)
    obtain ⟨s, p⟩ := (mem_filter.mp hf).2
    exact ⟨s, f, p, he⟩
  · intro v
    refine ⟨ContinuousOn.finset_inf'_apply (f := fun f => f) (ne v)
      (fun f hf => (reg v f hf).1), ?_⟩
    intro a ha b hb hab
    exact (lt_inf'_iff (ne v)).mpr fun f hf =>
      lt_of_le_of_lt (inf'_le (fun g => g a) hf) ((reg v f hf).2 ha hb hab)


variable {T : G.V → ℝ → ℝ}

private theorem raw_le (h : Optimal G L T) (v : G.V) (z : ℝ) :
    L v z ≤ T v z := by
  obtain ⟨s, f, p, he⟩ := h.attained v z
  rw [he]
  cases p with
  | start => exact le_rfl
  | step => exact le_max_left _ _

private theorem edge_le (h : Optimal G L T) (e : G.E) (z : ℝ) :
    T (G.head e) z ≤ max (L (G.head e) z) (T (G.tail e) z + G.delay e) := by
  obtain ⟨s, f, p, he⟩ := h.attained (G.tail e) z
  obtain ⟨t, g, q, hq⟩ := extend (e := e) p
  rw [he]
  exact (h.least q z).trans (hq z)

/-- A path finishing no later than any missing vertex can never leave the
reachable set. This also handles ties along zero-delay cycles. -/
private theorem reach_below (h : Optimal G L T) (z b : ℝ)
    (hb : ∀ w, ¬ Reach G T z w → b ≤ T w z)
    (p : Path G L v s f) (hf : f z ≤ b) : Reach G T z v := by
  classical
  induction p with
  | start => exact .start
  | @step s f e p _ ih =>
    by_contra missing
    apply missing
    apply Reach.step (e := e) (ih ((nondecreasing_step e f z).trans hf))
    calc
      T (G.tail e) z + G.delay e ≤ f z + G.delay e := by
        gcongr
        exact h.least p z
      _ ≤ advance G L e f z := le_max_right _ _
      _ ≤ b := hf
      _ ≤ T (G.head e) z := hb _ missing

private theorem reachable (h : Optimal G L T) (z : ℝ) (v : G.V) : Reach G T z v := by
  classical
  by_contra hv
  let missing := univ.filter fun w => ¬ Reach G T z w
  have mem (w) (hw : ¬ Reach G T z w) : w ∈ missing :=
    mem_filter.mpr ⟨mem_univ _, hw⟩
  obtain ⟨w, hw, hmin⟩ := missing.exists_min_image (fun u => T u z) ⟨v, mem v hv⟩
  obtain ⟨s, f, p, he⟩ := h.attained w z
  exact (mem_filter.mp hw).2
    (reach_below h z (T w z) (fun u hu => hmin u (mem u hu)) p he.ge)

/-- Raise the raw clocks just enough to give a path from the source to
each vertex at every rank. The edge bound controls the cost of this repair. -/
theorem exists_clocks (G : Network) (ha : ∀ v, Access G v) (L : G.V → ℝ → ℝ)
    (hL : ∀ v, ContinuousOn (L v) (Set.Icc 0 1) ∧ StrictMonoOn (L v) (Set.Icc 0 1)) :
    ∃ T : G.V → ℝ → ℝ,
      (∀ v, ContinuousOn (T v) (Set.Icc 0 1) ∧ StrictMonoOn (T v) (Set.Icc 0 1)) ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        T G.src z = L G.src z ∧
        (∀ v, L v z ≤ T v z) ∧
        (∀ e, T (G.head e) z ≤ max (L (G.head e) z) (T (G.tail e) z + G.delay e)) ∧
        ∀ v, Reach G T z v := by
  obtain ⟨T, h, reg⟩ := exists_optimal G ha L hL
  refine ⟨T, reg, fun z _ _ => ⟨?_, fun v => raw_le h v z, fun e => edge_le h e z,
    reachable h z⟩⟩
  exact le_antisymm (h.least .start z) (raw_le h _ z)

end
end Traffic.ClockPaths

#print axioms Traffic.ClockPaths.exists_clocks
