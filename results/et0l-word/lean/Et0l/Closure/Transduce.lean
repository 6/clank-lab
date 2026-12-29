import Et0l.Grammar

/-!
# ET0L languages are closed under finite-state translations

Used for the easy direction of Theorem 1.1 and for the change of the generating set. If `L` is
ET0L and `out q b` are nonempty words, the words `w` that a finite automaton with output reads from
the state `q₀` back to `q₀`, with output in `L`, form an ET0L language. This contains the closure
under inverse homomorphisms that do not erase letters.
-/

namespace Et0l

section Rename
variable {S S' : Type*}

/-- Renaming the symbols in a table. -/
noncomputable def renT (r : S → S') (t : Finset (S × List S)) : Finset (S' × List S') :=
  (t.finite_toSet.image fun x => (r x.1, x.2.map r)).toFinset

theorem mem_renT {r : S → S'} {t : Finset (S × List S)} {y : S' × List S'} :
    y ∈ renT r t ↔ ∃ x ∈ t, (r x.1, x.2.map r) = y := by simp [renT]

theorem step_ren (r : S → S') {t : Finset (S × List S)} {u v : List S} (h : Step t u v) :
    Step (renT r t) (u.map r) (v.map r) := by
  induction u generalizing v with
  | nil => rw [step_nil h]; exact ⟨[], .nil, rfl⟩
  | cons c u ih =>
    obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
    have h3 : Step (renT r t) [r c] (y.map r) :=
      ⟨[y.map r], .cons (mem_renT.2 ⟨_, h1, rfl⟩) .nil, by simp⟩
    simpa using step_append h3 (ih h2)

theorem step_ren_inv {r : S → S'} (hr : Function.Injective r) {t : Finset (S × List S)}
    {u : List S} {v : List S'} (h : Step (renT r t) (u.map r) v) :
    ∃ v', v = v'.map r ∧ Step t u v' := by
  induction u generalizing v with
  | nil => exact ⟨[], step_nil h, [], .nil, rfl⟩
  | cons c u ih =>
    obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
    obtain ⟨v'', rfl, h3⟩ := ih h2
    obtain ⟨⟨c', y'⟩, h4, h5⟩ := mem_renT.1 h1
    simp only [Prod.mk.injEq] at h5
    obtain ⟨h5, rfl⟩ := h5
    rw [hr h5] at h4
    exact ⟨y' ++ v'', by simp, step_append (u := [c]) ⟨[y'], .cons h4 .nil, by simp⟩ h3⟩

theorem steps_ren {r : S → S'} (hr : Function.Injective r) {ts : List (Finset (S × List S))}
    {u : List S} {v : List S'} :
    Steps (ts.map (renT r)) (u.map r) v ↔ ∃ v', v = v'.map r ∧ Steps ts u v' := by
  induction ts generalizing u with
  | nil => simp only [List.map_nil, Steps]; exact ⟨fun h => ⟨u, h.symm, rfl⟩, by rintro ⟨_, rfl, rfl⟩; rfl⟩
  | cons t ts ih =>
    constructor
    · rintro ⟨w, h1, h2⟩
      obtain ⟨w', rfl, h3⟩ := step_ren_inv hr h1
      obtain ⟨v', h4, h5⟩ := ih.1 h2
      exact ⟨v', h4, w', h3, h5⟩
    · rintro ⟨v', h1, w, h2, h3⟩
      exact ⟨w.map r, step_ren r h2, ih.2 ⟨v', h1, h3⟩⟩

end Rename

/-- Any finite type of further symbols may be used. -/
theorem isET0L_of {A V : Type*} [Finite V] (H : System A V) : IsET0L H.language := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let r : A ⊕ V → A ⊕ Fin k := Sum.map id e
  have hr : Function.Injective r := Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩
  have hs : Function.Surjective r := Sum.map_surjective.2 ⟨Function.surjective_id, e.surjective⟩
  refine ⟨k, ⟨H.tables.map (renT r), ?_, (H.axioms.finite_toSet.image (List.map r)).toFinset⟩, ?_⟩
  · intro t ht c
    obtain ⟨t', h1, rfl⟩ := List.mem_map.1 ht
    obtain ⟨c', rfl⟩ := hs c
    obtain ⟨y, hy⟩ := H.total t' h1 c'
    exact ⟨y.map r, mem_renT.2 ⟨_, hy, rfl⟩⟩
  · have hl : ∀ w : List A, (w.map Sum.inl : List (A ⊕ Fin k)) = (w.map Sum.inl).map r := by
      intro w; simp [r]
    ext w
    constructor
    · rintro ⟨u, hu, ts, hts, h⟩
      obtain ⟨u', h1, rfl⟩ := (Set.Finite.mem_toFinset _).1 hu
      have : ∃ ts' : List (Finset ((A ⊕ V) × List (A ⊕ V))), (∀ t ∈ ts', t ∈ H.tables) ∧ ts = ts'.map (renT r) := by
        clear h
        induction ts with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons t ts ih =>
          obtain ⟨ts', h2, rfl⟩ := ih fun t ht => hts t (by simp [ht])
          obtain ⟨t', h3, rfl⟩ := List.mem_map.1 (hts t (by simp))
          exact ⟨t' :: ts', by simpa using ⟨h3, h2⟩, rfl⟩
      obtain ⟨ts', h2, rfl⟩ := this
      obtain ⟨v', h3, h4⟩ := (steps_ren hr).1 h
      rw [hl] at h3
      rw [← List.map_injective_iff.2 hr h3] at h4
      exact ⟨u', h1, ts', h2, h4⟩
    · rintro ⟨u, hu, ts, hts, h⟩
      refine ⟨u.map r, (Set.Finite.mem_toFinset _).2 ⟨u, hu, rfl⟩, ts.map (renT r), ?_, ?_⟩
      · intro t ht
        obtain ⟨t', h1, rfl⟩ := List.mem_map.1 ht
        exact List.mem_map.2 ⟨t', hts t' h1, rfl⟩
      · exact (steps_ren hr).2 ⟨_, hl w, h⟩

section Transduce
variable {A B R : Type*} {V : Type*}

/-- `Reads E p u w q`: a path from `p` to `q` reads `u` and writes `w`. -/
def Reads (E : Set (R × A × List B × R)) : R → List A → List B → R → Prop
  | p, [], w, q => p = q ∧ w = []
  | p, a :: u, w, q => ∃ r x w', (p, a, x, r) ∈ E ∧ Reads E r u w' q ∧ w = x ++ w'

/-- Consecutive triples from `p` to `q`. -/
def Path {S : Type*} : R → List (R × S × R) → R → Prop
  | p, [], q => p = q
  | p, x :: l, q => x.1 = p ∧ Path x.2.2 l q

theorem path_append {S : Type*} {l l' : List (R × S × R)} {p q : R} :
    Path p (l ++ l') q ↔ ∃ r, Path p l r ∧ Path r l' q := by
  induction l generalizing p with
  | nil => simp [Path]
  | cons x l ih => simp [Path, ih, and_assoc]

/-- The new symbols: terminals `B`, triples, and a dead symbol. -/
abbrev Sy (A B R V : Type*) := B ⊕ Option (R × (A ⊕ V) × R)

/-- A triple as a symbol. -/
def ns (x : R × (A ⊕ V) × R) : Sy A B R V := .inr (some x)

/-- The dead symbol. -/
def dead : Sy A B R V := .inr none

/-- The label of a triple. -/
def lab (x : R × (A ⊕ V) × R) : A ⊕ V := x.2.1

/-- The rules for a table `t`. -/
def ruleT (B R : Type*) (t : Finset ((A ⊕ V) × List (A ⊕ V))) : Set (Sy A B R V × List (Sy A B R V)) :=
  {x | (∃ y l, x = (ns y, l.map ns) ∧ (lab y, l.map lab) ∈ t ∧ Path y.1 l y.2.2) ∨ x.2 = [dead]}

/-- The rules of the last table. -/
def ruleF (V : Type*) (E : Set (R × A × List B × R)) : Set (Sy A B R V × List (Sy A B R V)) :=
  {x | (∃ p a w q, (p, a, w, q) ∈ E ∧ x = (ns (p, .inl a, q), w.map .inl)) ∨ x.2 = [dead]}

theorem finite_dead [Finite A] [Finite B] [Finite R] [Finite V] :
    {x : Sy A B R V × List (Sy A B R V) | x.2 = [dead]}.Finite :=
  (Set.finite_range fun c : Sy A B R V => (c, [dead])).subset (by rintro ⟨c, y⟩ rfl; exact ⟨c, rfl⟩)

theorem finite_ruleT [Finite A] [Finite B] [Finite R] [Finite V]
    (t : Finset ((A ⊕ V) × List (A ⊕ V))) : (ruleT B R t).Finite := by
  refine Set.Finite.union ?_ finite_dead
  refine ((Set.finite_univ (α := R × (A ⊕ V) × R)).prod
    (List.finite_length_le (R × (A ⊕ V) × R) (t.sup fun x => x.2.length)) |>.image
      fun x => ((ns x.1 : Sy A B R V), x.2.map ns)).subset ?_
  rintro _ ⟨y, l, rfl, h, -⟩
  refine ⟨(y, l), ⟨trivial, ?_⟩, rfl⟩
  simpa using Finset.le_sup (f := fun x : (A ⊕ V) × List (A ⊕ V) => x.2.length) h

theorem finite_ruleF [Finite A] [Finite B] [Finite R] [Finite V] {E : Set (R × A × List B × R)}
    (hE : E.Finite) : (ruleF V E).Finite := by
  refine Set.Finite.union ?_ finite_dead
  refine (hE.image fun x => ((ns (x.1, .inl x.2.1, x.2.2.2) : Sy A B R V), x.2.2.1.map .inl)).subset ?_
  rintro _ ⟨p, a, w, q, h, rfl⟩
  exact ⟨_, h, rfl⟩

theorem step_dead {t : Finset (Sy A B R V × List (Sy A B R V))} {c : Sy A B R V}
    (ht : ∀ y, (c, y) ∈ t → y = [dead]) {u v : List (Sy A B R V)} (hc : c ∈ u) (h : Step t u v) :
    dead ∈ v := by
  induction u generalizing v with
  | nil => simp at hc
  | cons d u ih =>
    obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [ht y h1]
    · simp [ih hc h2]

theorem step_ruleT {t : Finset ((A ⊕ V) × List (A ⊕ V))}
    {T : Finset (Sy A B R V × List (Sy A B R V))} (hT : ∀ x, x ∈ T ↔ x ∈ ruleT B R t)
    {l : List (R × (A ⊕ V) × R)} {v : List (Sy A B R V)} (h : Step T (l.map ns) v) :
    dead ∈ v ∨ ∃ l', v = l'.map ns ∧ Step t (l.map lab) (l'.map lab) ∧
      ∀ p q, Path p l q → Path p l' q := by
  induction l generalizing v with
  | nil => exact .inr ⟨[], step_nil h, ⟨[], .nil, rfl⟩, fun _ _ h => h⟩
  | cons x l ih =>
    obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
    rcases ih h2 with h3 | ⟨l', rfl, h3, h4⟩
    · exact .inl (by simp [h3])
    rcases (hT _).1 h1 with ⟨x', m, h5, h6, h7⟩ | h5
    · simp only [Prod.mk.injEq, ns, Sum.inr.injEq, Option.some.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine .inr ⟨m ++ l', by simp, ?_, ?_⟩
      · simpa using step_append (u := [lab x]) ⟨[m.map lab], .cons h6 .nil, by simp⟩ h3
      · rintro p q ⟨rfl, h8⟩
        exact path_append.2 ⟨_, h7, h4 _ _ h8⟩
    · simp only at h5; exact .inl (by simp [h5])

theorem step_ruleF {E : Set (R × A × List B × R)}
    {T : Finset (Sy A B R V × List (Sy A B R V))} (hT : ∀ x, x ∈ T ↔ x ∈ ruleF V E)
    {l : List (R × (A ⊕ V) × R)} {v : List (Sy A B R V)} (h : Step T (l.map ns) v) :
    dead ∈ v ∨ ∃ (w : List B) (u : List A), v = w.map .inl ∧ l.map lab = u.map .inl ∧
      ∀ p q, Path p l q → Reads E p u w q := by
  induction l generalizing v with
  | nil => exact .inr ⟨[], [], step_nil h, rfl, fun _ _ h => ⟨h, rfl⟩⟩
  | cons x l ih =>
    obtain ⟨y, v', h1, h2, rfl⟩ := step_cons h
    rcases ih h2 with h3 | ⟨w, u, rfl, h3, h4⟩
    · exact .inl (by simp [h3])
    rcases (hT _).1 h1 with ⟨p, a, z, q, h6, h5⟩ | h5
    · simp only [Prod.mk.injEq, ns, Sum.inr.injEq, Option.some.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine .inr ⟨z ++ w, a :: u, by simp, by simp [lab, h3], ?_⟩
      rintro p' q' ⟨rfl, h8⟩
      exact ⟨q, z, w, h6, h4 _ _ h8, rfl⟩
    · simp only at h5; exact .inl (by simp [h5])

theorem pull_ruleT {t : Finset ((A ⊕ V) × List (A ⊕ V))}
    {T : Finset (Sy A B R V × List (Sy A B R V))} (hT : ∀ x, x ∈ T ↔ x ∈ ruleT B R t)
    {u : List (A ⊕ V)} {l : List (R × (A ⊕ V) × R)} (h : Step t u (l.map lab)) {p q : R}
    (hl : Path p l q) : ∃ k, k.map lab = u ∧ Path p k q ∧ Step T (k.map ns) (l.map ns) := by
  induction u generalizing l p with
  | nil =>
    obtain rfl : l = [] := by simpa using step_nil h
    exact ⟨[], rfl, hl, [], .nil, rfl⟩
  | cons c u ih =>
    obtain ⟨y, v', h1, h2, h3⟩ := step_cons h
    obtain ⟨l₁, l₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h3
    obtain ⟨r, h4, h5⟩ := path_append.1 hl
    obtain ⟨k, rfl, h6, h7⟩ := ih h2 h5
    refine ⟨(p, c, r) :: k, rfl, ⟨rfl, h6⟩, ?_⟩
    have : ((ns (p, c, r) : Sy A B R V), l₁.map ns) ∈ T := (hT _).2 (.inl ⟨_, l₁, rfl, h1, h4⟩)
    simpa using step_append (u := [ns (p, c, r)]) ⟨[l₁.map ns], .cons this .nil, by simp⟩ h7

theorem pull_ruleF {E : Set (R × A × List B × R)}
    {T : Finset (Sy A B R V × List (Sy A B R V))} (hT : ∀ x, x ∈ T ↔ x ∈ ruleF V E)
    {u : List A} {w : List B} {p q : R} (h : Reads E p u w q) :
    ∃ k : List (R × (A ⊕ V) × R), k.map lab = u.map .inl ∧ Path p k q ∧
      Step T (k.map ns) (w.map .inl) := by
  induction u generalizing p w with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨[], rfl, rfl, [], .nil, rfl⟩
  | cons a u ih =>
    obtain ⟨r, x, w', h1, h2, rfl⟩ := h
    obtain ⟨k, h3, h4, h5⟩ := ih h2
    refine ⟨(p, .inl a, r) :: k, by simp [lab, ← h3], ⟨rfl, h4⟩, ?_⟩
    have : ((ns (p, .inl a, r) : Sy A B R V), x.map .inl) ∈ T :=
      (hT _).2 (.inl ⟨p, a, x, r, h1, rfl⟩)
    simpa using step_append (u := [ns (p, .inl a, r)]) ⟨[x.map .inl], .cons this .nil, by simp⟩ h5

/-- Closure under translations by a finite automaton that reads letters and writes words. -/
theorem IsET0L.transduce [Finite A] [Finite B] [Finite R] {L : Set (List A)} (hL : IsET0L L)
    {E : Set (R × A × List B × R)} (hE : E.Finite) (r₀ : R) :
    IsET0L {w | ∃ u ∈ L, Reads E r₀ u w r₀} := by
  obtain ⟨n, H, rfl⟩ := hL
  let T := fun t => (finite_ruleT (B := B) (R := R) (V := Fin n) (A := A) t).toFinset
  let F := (finite_ruleF (V := Fin n) hE).toFinset
  have hT : ∀ t x, x ∈ T t ↔ x ∈ ruleT B R t := fun t x => Set.Finite.mem_toFinset _
  have hF : ∀ x, x ∈ F ↔ x ∈ ruleF (Fin n) E := fun x => Set.Finite.mem_toFinset _
  have hfin : {l' : List (Sy A B R (Fin n)) | ∃ l, l' = l.map ns ∧ l.map lab ∈ H.axioms ∧
      Path r₀ l r₀}.Finite := by
    refine ((List.finite_length_le (R × (A ⊕ Fin n) × R)
      (H.axioms.sup List.length)).image (List.map ns)).subset ?_
    rintro _ ⟨l, rfl, h, -⟩
    refine ⟨l, ?_, rfl⟩
    simpa using Finset.le_sup (f := List.length) h
  let H' : System B (Option (R × (A ⊕ Fin n) × R)) :=
    { tables := F :: H.tables.map T
      total := by
        intro t ht c
        refine ⟨[dead], ?_⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · exact (hF _).2 (.inr rfl)
        · obtain ⟨t', -, rfl⟩ := List.mem_map.1 ht
          exact (hT _ _).2 (.inr rfl)
      axioms := hfin.toFinset }
  convert isET0L_of H' using 1
  have hdead : ∀ t ∈ H'.tables, ∀ c : Sy A B R (Fin n), (c = dead ∨ ∃ b, c = .inl b) →
      ∀ y, (c, y) ∈ t → y = [dead] := by
    intro t ht c hc y hy
    have : (∀ z, c ≠ ns z) := by
      rintro z rfl; rcases hc with h | ⟨b, h⟩ <;> simp [ns, dead] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · rcases (hF _).1 hy with ⟨p, a, w, q, -, h⟩ | h
      · exact absurd (Prod.ext_iff.1 h).1 (this _)
      · exact h
    · obtain ⟨t', -, rfl⟩ := List.mem_map.1 ht
      rcases (hT _ _).1 hy with ⟨z, l, h, -⟩ | h
      · exact absurd (Prod.ext_iff.1 h).1 (this _)
      · exact h
  ext w
  constructor
  · rintro ⟨u, ⟨a, ha, ts, hts, hu⟩, hw⟩
    obtain ⟨k, h1, h2, h3⟩ := pull_ruleF (V := Fin n) hF hw
    have key : ∀ (ts : List _), (∀ t ∈ ts, t ∈ H.tables) → ∀ (a : List (A ⊕ Fin n))
        (k : List (R × (A ⊕ Fin n) × R)), Steps ts a (k.map lab) → Path r₀ k r₀ →
        ∃ k', k'.map lab = a ∧ Path r₀ k' r₀ ∧
          Steps (ts.map T) (k'.map ns) (k.map (ns : _ → Sy A B R (Fin n))) := by
      intro ts
      induction ts with
      | nil => intro _ a k h h'; exact ⟨k, h.symm, h', rfl⟩
      | cons t ts ih =>
        rintro hts a k ⟨b, h4, h5⟩ h'
        obtain ⟨k₁, rfl, h6, h7⟩ := ih (fun t ht => hts t (by simp [ht])) b k h5 h'
        obtain ⟨k₂, h8, h9, h10⟩ := pull_ruleT (hT t) h4 h6
        exact ⟨k₂, h8, h9, _, h10, h7⟩
    rw [← h1] at hu
    obtain ⟨k', rfl, h5, h6⟩ := key ts hts a k hu h2
    refine ⟨k'.map ns, hfin.mem_toFinset.2 ⟨k', rfl, ha, h5⟩, ts.map T ++ [F], ?_,
      steps_trans h6 ⟨_, h3, rfl⟩⟩
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨t', h, rfl⟩ := List.mem_map.1 ht
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨t', hts t' h, rfl⟩)
    · rw [List.mem_singleton.1 ht]; exact List.mem_cons_self
  · rintro ⟨a, ha, ts, hts, h⟩
    let L' := {w | ∃ u ∈ H.language, Reads E r₀ u w r₀}
    let Inv : List (Sy A B R (Fin n)) → Prop := fun z => dead ∈ z ∨
      (∃ l, z = l.map ns ∧ Path r₀ l r₀ ∧ Reach H (l.map lab)) ∨ ∃ w ∈ L', z = w.map .inl
    have hstep : ∀ t ∈ H'.tables, ∀ u v, Inv u → Step t u v → Inv v := by
      rintro t ht u v (h1 | ⟨l, rfl, h1, h2⟩ | ⟨w, hw, rfl⟩) h3
      · exact .inl (step_dead (hdead t ht _ (.inl rfl)) h1 h3)
      · rcases List.mem_cons.1 ht with rfl | ht
        · rcases step_ruleF hF h3 with h4 | ⟨w, u, rfl, h4, h5⟩
          · exact .inl h4
          · obtain ⟨a, h6, ts, h7, h8⟩ := h2
            exact .inr (.inr ⟨w, ⟨u, ⟨a, h6, ts, h7, h4 ▸ h8⟩, h5 _ _ h1⟩, rfl⟩)
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
          rcases step_ruleT (hT t') h3 with h4 | ⟨l', rfl, h4, h5⟩
          · exact .inl h4
          · obtain ⟨a, h6, ts, h7, h8⟩ := h2
            refine .inr (.inl ⟨l', rfl, h5 _ _ h1, a, h6, ts ++ [t'], ?_,
              steps_trans h8 ⟨_, h4, rfl⟩⟩)
            intro s hs
            rcases List.mem_append.1 hs with hs | hs
            · exact h7 s hs
            · rw [List.mem_singleton.1 hs]; exact ht'
      · cases w with
        | nil => exact .inr (.inr ⟨[], hw, step_nil h3⟩)
        | cons b w => exact .inl (step_dead (hdead t ht (.inl b) (.inr ⟨b, rfl⟩)) (by simp) h3)
    have hsteps : ∀ ts : List _, (∀ t ∈ ts, t ∈ H'.tables) → ∀ u v, Inv u → Steps ts u v → Inv v := by
      intro ts
      induction ts with
      | nil => rintro _ u v h1 rfl; exact h1
      | cons t ts ih =>
        rintro hts u v h1 ⟨z, h2, h3⟩
        exact ih (fun t ht => hts t (by simp [ht])) z v (hstep t (hts t (by simp)) u z h1 h2) h3
    have h0 : Inv a := by
      obtain ⟨l, h1, h2, h3⟩ := hfin.mem_toFinset.1 ha
      exact .inr (.inl ⟨l, h1, h3, _, h2, [], by simp, rfl⟩)
    rcases hsteps ts hts _ _ h0 h with h1 | ⟨l, h1, h2, h3⟩ | ⟨w', h1, h2⟩
    · simp [dead] at h1
    · cases w with
      | nil =>
        obtain rfl : l = [] := by simpa using h1.symm
        obtain ⟨a, h6, ts, h7, h8⟩ := h3
        exact ⟨[], ⟨a, h6, ts, h7, h8⟩, rfl, rfl⟩
      | cons b w => cases l <;> simp [ns] at h1
    · rw [List.map_injective_iff.2 Sum.inl_injective h2]; exact h1

end Transduce

section Machine
variable {A B Q : Type*}

/-- The state after reading a word. -/
def endS (δ : Q → B → Q) : Q → List B → Q
  | q, [] => q
  | q, b :: w => endS δ (δ q b) w

/-- The output of a word. -/
def outW (δ : Q → B → Q) (out : Q → B → List A) : Q → List B → List A
  | _, [] => []
  | q, b :: w => out q b ++ outW δ out (δ q b) w

/-- Closure under inverse images of a finite automaton with nonempty outputs. -/
theorem IsET0L.machine [Finite A] [Finite B] [Finite Q] {L : Set (List A)} (hL : IsET0L L)
    (δ : Q → B → Q) (out : Q → B → List A) (hout : ∀ q b, out q b ≠ []) (q₀ : Q) :
    IsET0L {w | endS δ q₀ w = q₀ ∧ outW δ out q₀ w ∈ L} := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ q b, (out q b).length ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range fun x : Q × B => (out x.1 x.2).length).bddAbove
    exact ⟨N, fun q b => hN ⟨(q, b), rfl⟩⟩
  let P := {l : List A // l.length ≤ N}
  have : Finite P := (List.finite_length_le A N).to_subtype
  let E : Set ((Q × P) × A × List B × (Q × P)) := {x |
    (x.1.2.1 = x.2.1 :: x.2.2.2.2.1 ∧ x.2.2.1 = [] ∧ x.2.2.2.1 = x.1.1) ∨
    ∃ b, x.1.2.1 = [] ∧ x.2.2.1 = [b] ∧ x.2.2.2.1 = δ x.1.1 b ∧
      out x.1.1 b = x.2.1 :: x.2.2.2.2.1}
  have hE : E.Finite := by
    refine (Set.finite_univ.prod (Set.finite_univ.prod
      ((List.finite_length_le B 1).prod Set.finite_univ))).subset ?_
    rintro ⟨p, a, w, q⟩ (⟨-, h, -⟩ | ⟨b, -, h, -⟩) <;>
      simp only at h <;> subst h <;> simp
  have e : P := ⟨[], by simp⟩
  have h1 : ∀ (u : List A) (q q' : Q) (s e : P) (w : List B), e.1 = [] →
      Reads E (q, s) u w (q', e) → u = s.1 ++ outW δ out q w ∧ endS δ q w = q' := by
    intro u
    induction u with
    | nil =>
      rintro q q' s e w he ⟨h, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [he, outW, endS]
    | cons a u ih =>
      rintro q q' s e w he ⟨⟨r, s'⟩, x, w', h, h', rfl⟩
      obtain ⟨h3, h4⟩ := ih _ _ _ _ _ he h'
      rcases h with ⟨h5, h6, h7⟩ | ⟨b, h5, h6, h7, h8⟩
      · simp only at h5 h6 h7
        subst h6 h7
        simp [h5, h3, h4]
      · simp only at h5 h6 h7 h8
        subst h6 h7
        simp [h5, outW, endS, h8, h3, h4]
  have h2 : ∀ (s : List A) (hs : s.length ≤ N) (e : P) (q : Q) (u w z), e.1 = [] →
      Reads E (q, e) u w z → Reads E (q, ⟨s, hs⟩) (s ++ u) w z := by
    intro s
    induction s with
    | nil =>
      intro hs e q u w z he h
      rwa [show (⟨[], hs⟩ : P) = e from Subtype.ext he.symm]
    | cons a s ih =>
      intro hs e q u w z he h
      exact ⟨(q, ⟨s, (Nat.le_succ _).trans hs⟩), [], w, .inl ⟨rfl, rfl, rfl⟩, ih _ e q u w z he h, rfl⟩
  have h3 : ∀ (w : List B) (q : Q) (e : P), e.1 = [] →
      Reads E (q, e) (outW δ out q w) w (endS δ q w, e) := by
    intro w
    induction w with
    | nil => intro q e he; exact ⟨rfl, rfl⟩
    | cons b w ih =>
      intro q e he
      obtain ⟨a, s, h⟩ := List.exists_cons_of_ne_nil (hout q b)
      have hs : s.length ≤ N := by have := hN q b; rw [h] at this; simp at this; omega
      simp only [outW, endS, h, List.cons_append]
      exact ⟨(δ q b, ⟨s, hs⟩), [b], w, .inr ⟨b, he, rfl, rfl, h⟩, h2 s hs e _ _ _ _ he (ih _ e he), rfl⟩
  convert hL.transduce hE (q₀, (⟨[], by simp⟩ : P)) using 1
  ext w
  constructor
  · rintro ⟨h4, h5⟩
    refine ⟨_, h5, ?_⟩
    have := h3 w q₀ ⟨[], by simp⟩ rfl
    rwa [h4] at this
  · rintro ⟨u, h4, h5⟩
    obtain ⟨h6, h7⟩ := h1 _ _ _ _ _ _ rfl h5
    refine ⟨h7, ?_⟩
    simp only [List.nil_append] at h6
    rwa [← h6]

end Machine

end Et0l
