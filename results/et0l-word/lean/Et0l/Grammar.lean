import Et0l.Defs

/-! # Layers of a derivation

A derivation of a terminal word `W` cuts `W` at each layer into segments, one for each symbol
occurrence. A segment is `(c, r, r')`: the symbol `c` yields the letters of `W` from position `r`
to position `r'`. -/

namespace Et0l

section Steps
variable {S : Type*}

theorem step_nil {t : Finset (S × List S)} {v : List S} (h : Step t [] v) : v = [] := by
  obtain ⟨ys, h1, rfl⟩ := h
  cases h1; rfl

theorem step_cons {t : Finset (S × List S)} {c : S} {u v : List S} (h : Step t (c :: u) v) :
    ∃ y v', (c, y) ∈ t ∧ Step t u v' ∧ v = y ++ v' := by
  obtain ⟨ys, h1, rfl⟩ := h
  cases h1 with
  | cons h2 h3 => exact ⟨_, _, h2, ⟨_, h3, rfl⟩, by simp⟩

theorem step_single {t : Finset (S × List S)} {c : S} {v : List S} (h : Step t [c] v) :
    (c, v) ∈ t := by
  obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
  rw [step_nil h2]; simpa using h1

theorem step_append {t : Finset (S × List S)} {u u' v v' : List S} (h : Step t u v)
    (h' : Step t u' v') : Step t (u ++ u') (v ++ v') := by
  obtain ⟨ys, h1, rfl⟩ := h
  obtain ⟨ys', h1', rfl⟩ := h'
  exact ⟨ys ++ ys', List.rel_append h1 h1', by simp⟩

theorem step_append_inv {t : Finset (S × List S)} : ∀ {u u' v : List S}, Step t (u ++ u') v →
    ∃ v₁ v₂, Step t u v₁ ∧ Step t u' v₂ ∧ v = v₁ ++ v₂
  | [], u', v, h => ⟨[], v, ⟨[], .nil, rfl⟩, h, rfl⟩
  | c :: u, u', v, h => by
      obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
      obtain ⟨v₁, v₂, h3, h4, rfl⟩ := step_append_inv h2
      obtain ⟨ys, h5, rfl⟩ := h3
      exact ⟨y ++ ys.flatten, v₂, ⟨y :: ys, .cons h1 h5, by simp⟩, h4, by simp⟩

theorem steps_append {ts : List (Finset (S × List S))} : ∀ {u u' v v' : List S}, Steps ts u v →
    Steps ts u' v' → Steps ts (u ++ u') (v ++ v') := by
  induction ts with
  | nil => intro u u' v v' h h'; simp only [Steps] at *; rw [h, h']
  | cons t ts ih =>
    intro u u' v v' ⟨w, h1, h2⟩ ⟨w', h1', h2'⟩
    exact ⟨_, step_append h1 h1', ih h2 h2'⟩

theorem steps_append_inv {ts : List (Finset (S × List S))} : ∀ {u u' v : List S},
    Steps ts (u ++ u') v → ∃ v₁ v₂, Steps ts u v₁ ∧ Steps ts u' v₂ ∧ v = v₁ ++ v₂ := by
  induction ts with
  | nil => intro u u' v h; simp only [Steps] at *; exact ⟨u, u', rfl, rfl, h.symm⟩
  | cons t ts ih =>
    intro u u' v ⟨w, h1, h2⟩
    obtain ⟨w₁, w₂, h3, h4, rfl⟩ := step_append_inv h1
    obtain ⟨v₁, v₂, h5, h6, rfl⟩ := ih h2
    exact ⟨v₁, v₂, ⟨_, h3, h5⟩, ⟨_, h4, h6⟩, rfl⟩

theorem steps_nil {ts : List (Finset (S × List S))} {v : List S} (h : Steps ts [] v) : v = [] := by
  induction ts generalizing v with
  | nil => exact h.symm
  | cons t ts ih =>
    obtain ⟨w, h1, h2⟩ := h
    rw [step_nil h1] at h2; exact ih h2

theorem steps_nil' (ts : List (Finset (S × List S))) : Steps ts [] [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ⟨[], ⟨[], .nil, rfl⟩, ih⟩

theorem steps_trans {ts ts' : List (Finset (S × List S))} {u v w : List S} (h : Steps ts u v)
    (h' : Steps ts' v w) : Steps (ts ++ ts') u w := by
  induction ts generalizing u with
  | nil => simp only [Steps] at h; subst h; exact h'
  | cons t ts ih =>
    obtain ⟨x, h1, h2⟩ := h
    exact ⟨x, h1, ih h2⟩

/-- Independent choices: replace every symbol of `u` by a word it yields. -/
theorem steps_flatMap {ts : List (Finset (S × List S))} {ι : Type*} (f : ι → S) (g : ι → List S) :
    ∀ l : List ι, (∀ i ∈ l, Steps ts [f i] (g i)) → Steps ts (l.map f) (l.flatMap g)
  | [], _ => steps_nil' ts
  | i :: l, h => by
      have := steps_append (h i (by simp)) (steps_flatMap f g l fun j hj => h j (by simp [hj]))
      simpa using this

end Steps

/-- The letters of `W` from position `r` to position `r'`. -/
def slice {A : Type*} (W : List A) (r r' : ℕ) : List A := (W.drop r).take (r' - r)

/-- `L` is a list of consecutive segments from `r` to `r'`. -/
def Segs {S : Type*} : ℕ → List (S × ℕ × ℕ) → ℕ → Prop
  | r, [], r' => r = r'
  | r, (_, s, s') :: L, r' => s = r ∧ s ≤ s' ∧ Segs s' L r'

theorem Segs.le {S : Type*} : ∀ {r : ℕ} {L : List (S × ℕ × ℕ)} {r' : ℕ}, Segs r L r' → r ≤ r'
  | _, [], _, h => le_of_eq h
  | _, (_, _, _) :: _, _, ⟨h1, h2, h3⟩ => h1 ▸ h2.trans h3.le

theorem Segs.append {S : Type*} : ∀ {r : ℕ} {L L' : List (S × ℕ × ℕ)} {s r' : ℕ}, Segs r L s →
    Segs s L' r' → Segs r (L ++ L') r'
  | _, [], _, _, _, h, h' => by simp only [Segs] at h; subst h; exact h'
  | _, (_, _, _) :: _, _, _, _, ⟨h1, h2, h3⟩, h' => ⟨h1, h2, h3.append h'⟩

theorem Segs.mem {S : Type*} : ∀ {r : ℕ} {L : List (S × ℕ × ℕ)} {r' : ℕ}, Segs r L r' →
    ∀ x ∈ L, r ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ r'
  | _, [], _, _, x, hx => by simp at hx
  | _, (_, _, _) :: _, _, ⟨h1, h2, h3⟩, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h1.ge, h2, h3.le⟩
      · obtain ⟨h4, h5, h6⟩ := h3.mem x hx
        exact ⟨h1 ▸ h2.trans h4, h5, h6⟩

theorem Segs.pairwise {S : Type*} : ∀ {r : ℕ} {L : List (S × ℕ × ℕ)} {r' : ℕ}, Segs r L r' →
    L.Pairwise fun x y => x.2.2 ≤ y.2.1
  | _, [], _, _ => .nil
  | _, (_, _, _) :: _, _, ⟨_, _, h3⟩ => .cons (fun x hx => (h3.mem x hx).1) h3.pairwise

/-- `L'` arises from `L` by cutting each segment into at most `B` consecutive segments. -/
def Refines {S : Type*} (B : ℕ) (L L' : List (S × ℕ × ℕ)) : Prop :=
  ∃ f : S × ℕ × ℕ → List (S × ℕ × ℕ), L' = L.flatMap f ∧
    ∀ x ∈ L, (f x).length ≤ B ∧ Segs x.2.1 (f x) x.2.2

section Layers
variable {A V : Type*}

theorem slice_split (W : List A) {r r' ℓ : ℕ} (h : r + ℓ ≤ r') :
    slice W r r' = slice W r (r + ℓ) ++ slice W (r + ℓ) r' := by
  unfold slice
  rw [show r' - r = ℓ + (r' - (r + ℓ)) by omega, List.take_add, List.drop_drop]
  simp

theorem slice_length (W : List A) {r r' : ℕ} (h : r' ≤ W.length) :
    (slice W r r').length = r' - r := by
  unfold slice; simp; omega

/-- Splitting the yield of a word of symbols into the segments of its symbols. -/
theorem split_yield (W : List A) (ts : List (Finset ((A ⊕ V) × List (A ⊕ V)))) :
    ∀ (w : List (A ⊕ V)) (r r' : ℕ), r ≤ r' → r' ≤ W.length →
      Steps ts w ((slice W r r').map Sum.inl) →
      ∃ L, Segs r L r' ∧ L.map Prod.fst = w ∧
        ∀ x ∈ L, Steps ts [x.1] ((slice W x.2.1 x.2.2).map Sum.inl)
  | [], r, r', h, h', hs => by
      have := steps_nil hs
      have h2 : (slice W r r').length = 0 := by simpa using congrArg List.length this
      rw [slice_length W h'] at h2
      exact ⟨[], by simp only [Segs]; omega, rfl, by simp⟩
  | c :: w, r, r', h, h', hs => by
      obtain ⟨v₁, v₂, h1, h2, h3⟩ := steps_append_inv (u := [c]) (u' := w) hs
      have hl : (slice W r r').length = v₁.length + v₂.length := by
        simpa using congrArg List.length h3
      rw [slice_length W h'] at hl
      have hle : r + v₁.length ≤ r' := by omega
      rw [slice_split W hle, List.map_append] at h3
      have hlen : ((slice W r (r + v₁.length)).map (Sum.inl : A → A ⊕ V)).length = v₁.length := by
        rw [List.length_map, slice_length W (by omega)]; omega
      obtain ⟨e1, e2⟩ := List.append_inj h3 hlen
      obtain ⟨L, h4, h5, h6⟩ := split_yield W ts w (r + v₁.length) r' hle h' (e2 ▸ h2)
      refine ⟨(c, r, r + v₁.length) :: L, ⟨rfl, by omega, h4⟩, by simp [h5], ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa [e1] using h1
      · exact h6 x hx

variable (H : System A V)

/-- Symbol words that can be reached from an axiom. -/
def Reach (u : List (A ⊕ V)) : Prop :=
  ∃ a ∈ H.axioms, ∃ ts, (∀ t ∈ ts, t ∈ H.tables) ∧ Steps ts a u

/-- A layer of a derivation of `W`, with the tables that remain. -/
structure Layer (W : List A) (ts : List (Finset ((A ⊕ V) × List (A ⊕ V))))
    (L : List ((A ⊕ V) × ℕ × ℕ)) : Prop where
  segs : Segs 0 L W.length
  reach : Reach H (L.map Prod.fst)
  valid : ∀ t ∈ ts, t ∈ H.tables
  yield : ∀ x ∈ L, Steps ts [x.1] ((slice W x.2.1 x.2.2).map Sum.inl)

theorem segs_flatMap {S : Type*} (f : S × ℕ × ℕ → List (S × ℕ × ℕ)) :
    ∀ {r : ℕ} {L : List (S × ℕ × ℕ)} {r' : ℕ}, Segs r L r' →
      (∀ x ∈ L, Segs x.2.1 (f x) x.2.2) → Segs r (L.flatMap f) r'
  | _, [], _, h, _ => h
  | _, (c, s, s') :: L, _, ⟨h1, _, h3⟩, hf => by
      subst h1
      exact (hf (c, s, s') (by simp)).append
        (segs_flatMap f h3 fun x hx => hf x (by simp [hx]))

/-- One step of the derivation. -/
theorem Layer.next {W : List A} {t : Finset ((A ⊕ V) × List (A ⊕ V))} {ts} {L}
    (h : Layer H W (t :: ts) L) {B : ℕ} (hB : ∀ t ∈ H.tables, ∀ x ∈ t, x.2.length ≤ B) :
    ∃ L', Layer H W ts L' ∧ Refines B L L' := by
  classical
  have key : ∀ x ∈ L, ∃ M, Segs x.2.1 M x.2.2 ∧ (x.1, M.map Prod.fst) ∈ t ∧
      ∀ y ∈ M, Steps ts [y.1] ((slice W y.2.1 y.2.2).map Sum.inl) := by
    intro x hx
    obtain ⟨w, h1, h2⟩ := h.yield x hx
    obtain ⟨-, h3, h4⟩ := h.segs.mem x hx
    obtain ⟨M, h5, h6, h7⟩ := split_yield W ts w _ _ h3 h4 h2
    exact ⟨M, h5, h6 ▸ step_single h1, h7⟩
  let f : (A ⊕ V) × ℕ × ℕ → List ((A ⊕ V) × ℕ × ℕ) := fun x =>
    if hx : x ∈ L then (key x hx).choose else []
  have hf : ∀ x ∈ L, Segs x.2.1 (f x) x.2.2 ∧ (x.1, (f x).map Prod.fst) ∈ t ∧
      ∀ y ∈ f x, Steps ts [y.1] ((slice W y.2.1 y.2.2).map Sum.inl) := by
    intro x hx
    have : f x = (key x hx).choose := by simp [f, hx]
    rw [this]; exact (key x hx).choose_spec
  have ht : t ∈ H.tables := h.valid t (by simp)
  refine ⟨L.flatMap f, ⟨segs_flatMap f h.segs fun x hx => (hf x hx).1, ?_, ?_, ?_⟩,
    f, rfl, fun x hx => ⟨?_, (hf x hx).1⟩⟩
  · obtain ⟨a, ha, ts₀, h1, h2⟩ := h.reach
    refine ⟨a, ha, ts₀ ++ [t], ?_, steps_trans h2 ?_⟩
    · intro t' ht'
      rcases List.mem_append.1 ht' with h' | h'
      · exact h1 _ h'
      · rw [List.mem_singleton.1 h']; exact ht
    · refine ⟨_, ⟨L.map fun x => (f x).map Prod.fst, ?_, rfl⟩, ?_⟩
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun x hx => (hf x hx).2.1
      · simp only [Steps]
        rw [List.map_flatMap, List.flatMap_def]
  · exact fun t' ht' => h.valid t' (by simp [ht'])
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    exact (hf x hx).2.2 y hy
  · simpa using hB t ht _ (hf x hx).2.1

theorem layers_from {W : List A} {B : ℕ} (hB : ∀ t ∈ H.tables, ∀ x ∈ t, x.2.length ≤ B) :
    ∀ (ts) (L), Layer H W ts L → ∃ (m : ℕ) (lay : ℕ → List ((A ⊕ V) × ℕ × ℕ)), lay 0 = L ∧
      (∀ i ≤ m, ∃ ts, Layer H W ts (lay i)) ∧
      (∀ i < m, Refines B (lay i) (lay (i + 1))) ∧ ∀ x ∈ lay m, x.2.2 ≤ x.2.1 + 1
  | [], L, h => by
      refine ⟨0, fun _ => L, rfl, fun i _ => ⟨_, h⟩, fun i hi => by omega, fun x hx => ?_⟩
      have h1 := congrArg List.length (h.yield x hx)
      have h2 := h.segs.mem x hx
      rw [List.length_map, slice_length W h2.2.2] at h1
      simp at h1; omega
  | t :: ts, L, h => by
      obtain ⟨L', h1, h2⟩ := h.next H hB
      obtain ⟨m, lay, h3, h4, h5, h6⟩ := layers_from hB ts L' h1
      refine ⟨m + 1, fun i => if i = 0 then L else lay (i - 1), by simp, ?_, ?_, by simpa using h6⟩
      · intro i hi
        rcases i with _ | i
        · exact ⟨_, by simpa using h⟩
        · simpa using h4 i (by omega)
      · intro i hi
        rcases i with _ | i
        · simpa [h3] using h2
        · simpa using h5 i (by omega)

/-- A bound for the lengths of all axioms and all right-hand sides. -/
theorem exists_branching : ∃ B : ℕ, (∀ a ∈ H.axioms, a.length ≤ B) ∧
    ∀ t ∈ H.tables, ∀ x ∈ t, x.2.length ≤ B := by
  classical
  refine ⟨H.axioms.sup List.length + (H.tables.map fun t => t.sup fun x => x.2.length).sum,
    fun a ha => ?_, fun t ht x hx => ?_⟩
  · exact (Finset.le_sup (f := List.length) ha).trans (Nat.le_add_right _ _)
  · exact ((Finset.le_sup (f := fun x : (A ⊕ V) × List (A ⊕ V) => x.2.length) hx).trans
      (List.single_le_sum (by simp) _ (List.mem_map.2 ⟨t, ht, rfl⟩))).trans (Nat.le_add_left _ _)

/-- All layers of a derivation, with bounds that do not depend on the word. -/
theorem exists_layers : ∃ B : ℕ, ∀ W ∈ H.language,
    ∃ (m : ℕ) (lay : ℕ → List ((A ⊕ V) × ℕ × ℕ)),
      (∀ i ≤ m, ∃ ts, Layer H W ts (lay i)) ∧ (lay 0).length ≤ B ∧
      (∀ i < m, Refines B (lay i) (lay (i + 1))) ∧ ∀ x ∈ lay m, x.2.2 ≤ x.2.1 + 1 := by
  obtain ⟨B, h1, h2⟩ := exists_branching H
  refine ⟨B, fun W ⟨a, ha, ts, hts, hs⟩ => ?_⟩
  obtain ⟨L, h3, h4, h5⟩ := split_yield W ts a 0 W.length (Nat.zero_le _) le_rfl
    (by simpa [slice] using hs)
  obtain ⟨m, lay, h6, h7, h8, h9⟩ := layers_from H h2 ts L
    ⟨h3, ⟨a, ha, [], by simp, h4.symm⟩, hts, h5⟩
  refine ⟨m, lay, h7, ?_, h8, h9⟩
  rw [h6, ← List.length_map (f := Prod.fst), h4]; exact h1 a ha

theorem flatMap_slice (W : List A) : ∀ {r : ℕ} {L : List ((A ⊕ V) × ℕ × ℕ)} {r' : ℕ},
    Segs r L r' → r' ≤ W.length → (L.flatMap fun x => slice W x.2.1 x.2.2) = slice W r r'
  | r, [], r', h, _ => by simp only [Segs] at h; subst h; simp [slice]
  | r, (c, s, s') :: L, r', ⟨h1, h2, h3⟩, h => by
      subst h1
      have := h3.le
      have h4 := slice_split W (r := s) (r' := r') (ℓ := s' - s) (by omega)
      rw [show s + (s' - s) = s' by omega] at h4
      rw [List.flatMap_cons, flatMap_slice W h3 h, h4]

variable {H}

/-- Finishing the derivation from a layer with other tables and other choices. -/
theorem Layer.subst {W : List A} {ts} {L} (h : Layer H W ts L) {ts'} (hts' : ∀ t ∈ ts', t ∈ H.tables)
    {w : List A} (hw : Steps ts' (L.map Prod.fst) (w.map Sum.inl)) : w ∈ H.language := by
  obtain ⟨a, ha, ts₀, h1, h2⟩ := h.reach
  refine ⟨a, ha, ts₀ ++ ts', fun t ht => ?_, steps_trans h2 hw⟩
  rcases List.mem_append.1 ht with h' | h'
  exacts [h1 t h', hts' t h']

variable {G : Type*} [Group G] {φ : A → G}

theorem eval_append (u v : List A) : eval φ (u ++ v) = eval φ u * eval φ v := by simp [eval]
theorem eval_nil : eval φ [] = 1 := rfl

theorem eval_flatMap {ι : Type*} (f : ι → List A) : ∀ l : List ι,
    eval φ (l.flatMap f) = (l.map fun i => eval φ (f i)).prod
  | [] => rfl
  | i :: l => by rw [List.flatMap_cons, eval_append, eval_flatMap f l]; simp

/-- New yields for the symbols of a layer give a word of value one. -/
theorem Layer.prod_eq_one (hH : H.language = wordProblem φ) {W : List A} {ts} {L}
    (h : Layer H W ts L) {ts'} (hts' : ∀ t ∈ ts', t ∈ H.tables) (y : A ⊕ V → List A)
    (hy : ∀ x ∈ L, Steps ts' [x.1] ((y x.1).map Sum.inl)) :
    (L.map fun x => eval φ (y x.1)).prod = 1 := by
  have h1 := steps_flatMap (ts := ts') Prod.fst (fun x => (y x.1).map Sum.inl) L hy
  rw [← List.map_flatMap] at h1
  have h2 := h.subst hts' h1
  rw [hH] at h2
  rw [← eval_flatMap]; exact h2

/-- Occurrences of one symbol in a layer have the same value. -/
theorem Layer.val_eq (hH : H.language = wordProblem φ) {W : List A} {ts} {L}
    (h : Layer H W ts L) {x x' : (A ⊕ V) × ℕ × ℕ} (hx : x ∈ L) (hx' : x' ∈ L) (e : x.1 = x'.1) :
    eval φ (slice W x.2.1 x.2.2) = eval φ (slice W x'.2.1 x'.2.2) := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hx
  have key : ∀ x'' : (A ⊕ V) × ℕ × ℕ, x''.1 = x.1 → x'' ∈ L₁ ++ x :: L₂ →
      eval φ (L₁.flatMap fun x => slice W x.2.1 x.2.2) * eval φ (slice W x''.2.1 x''.2.2) *
        eval φ (L₂.flatMap fun x => slice W x.2.1 x.2.2) = 1 := by
    intro x'' e' hx''
    have h1 := steps_flatMap (ts := ts) Prod.fst (fun x => (slice W x.2.1 x.2.2).map Sum.inl) L₁
      fun i hi => h.yield i (by simp [hi])
    have h2 := steps_flatMap (ts := ts) Prod.fst (fun x => (slice W x.2.1 x.2.2).map Sum.inl) L₂
      fun i hi => h.yield i (by simp [hi])
    have h3 := h.yield x'' hx''
    rw [e'] at h3
    have h4 := steps_append h1 (steps_append h3 h2)
    rw [← List.map_flatMap, ← List.map_flatMap, ← List.map_append, ← List.map_append] at h4
    have h5 := h.subst h.valid (w := _ ++ (_ ++ _)) (by
      rw [List.map_append, List.map_cons]; exact h4)
    rw [hH] at h5
    simpa [wordProblem, eval_append, mul_assoc] using h5
  have h1 := key x rfl hx
  have h2 := key x' e.symm hx'
  rw [← h2] at h1
  simpa using h1

end Layers

theorem Segs.cover {S : Type*} : ∀ {r : ℕ} {L : List (S × ℕ × ℕ)} {r' p : ℕ}, Segs r L r' →
    r ≤ p → p < r' → ∃ x ∈ L, x.2.1 ≤ p ∧ p < x.2.2
  | r, [], r', p, h, h1, h2 => by simp only [Segs] at h; omega
  | r, (c, s, s') :: L, r', p, ⟨h1, h2, h3⟩, h4, h5 => by
      by_cases h6 : p < s'
      · exact ⟨_, List.mem_cons_self, by simp only; omega, h6⟩
      · obtain ⟨x, hx, h7⟩ := h3.cover (by omega) h5
        exact ⟨x, List.mem_cons_of_mem _ hx, h7⟩

end Et0l
