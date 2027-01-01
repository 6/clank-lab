import TreeClosure.Criterion
/-! Basic facts on maps of path words, finite types and finite automata. -/
namespace OneLayer
variable {F A : Type}

theorem Phi_append (op : F → A → A → A) : ∀ (u v : List (F × Bool)) (m : A → A),
    Phi op (u ++ v) m ↔ ∃ a b, Phi op u a ∧ Phi op v b ∧ m = a ∘ b
  | [], v, m => by
      constructor
      · intro h; exact ⟨id, m, rfl, h, rfl⟩
      · rintro ⟨a, b, ha, hb, rfl⟩
        cases (show a = id from ha); exact hb
  | γ :: u, v, m => by
      constructor
      · rintro ⟨b, m', h, rfl⟩
        obtain ⟨x, y, hx, hy, rfl⟩ := (Phi_append op u v m').1 h
        exact ⟨side op γ b ∘ x, y, ⟨b, x, hx, rfl⟩, hy, rfl⟩
      · rintro ⟨a, b, ⟨c, m', h, rfl⟩, hb, rfl⟩
        exact ⟨c, m' ∘ b, (Phi_append op u v _).2 ⟨m', b, h, hb, rfl⟩, rfl⟩

theorem Phi_single (op : F → A → A → A) (γ : F × Bool) (b : A) : Phi op [γ] (side op γ b) :=
  ⟨b, id, rfl, rfl⟩

/-- A leaf entry gives the value as a map of its path word applied to the label. -/
theorem val_of_entry (op : F → A → A → A) : ∀ (t : Tree F A) (u : List (F × Bool)) (a : A),
    (u, a) ∈ entries t → ∃ m, Phi op u m ∧ val op t = m a
  | .leaf b, u, a, h => by
      simp only [entries, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨id, rfl, rfl⟩
  | .node f l r, u, a, h => by
      simp only [entries, List.mem_append, List.mem_map, Prod.mk.injEq] at h
      rcases h with ⟨⟨u', a'⟩, h, rfl, rfl⟩ | ⟨⟨u', a'⟩, h, rfl, rfl⟩
      · obtain ⟨m, hm, e⟩ := val_of_entry op l _ _ h
        exact ⟨_, ⟨val op r, m, hm, rfl⟩, by simp [val, side, e]⟩
      · obtain ⟨m, hm, e⟩ := val_of_entry op r _ _ h
        exact ⟨_, ⟨val op l, m, hm, rfl⟩, by simp [val, side, e]⟩

theorem exists_entry : ∀ t : Tree F A, ∃ u a, (u, a) ∈ entries t
  | .leaf a => ⟨[], a, by simp [entries]⟩
  | .node f l _ => by
      obtain ⟨u, a, h⟩ := exists_entry l
      exact ⟨(f, false) :: u, a, by simp only [entries, List.mem_append, List.mem_map]; exact .inl ⟨_, h, rfl⟩⟩

theorem snoc_ind {X : Type} {P : List X → Prop} (nil : P []) (snoc : ∀ z a, P z → P (z ++ [a])) (z : List X) :
    P z := by
  rw [← List.reverse_reverse z]
  induction z.reverse with
  | nil => exact nil
  | cons a z ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- Finite: listed by some list. -/
def Fini (X : Type) : Prop := ∃ l : List X, ∀ x, x ∈ l

theorem Fini.fin (n : Nat) : Fini (Fin n) := ⟨List.finRange n, List.mem_finRange⟩
theorem Fini.bool : Fini Bool := ⟨[true, false], by intro x; cases x <;> simp⟩
theorem Fini.prop : Fini Prop := ⟨[True, False], by
  intro x; by_cases h : x <;> simp [h]⟩
theorem Fini.option {X : Type} : Fini X → Fini (Option X)
  | ⟨l, h⟩ => ⟨none :: l.map some, by intro x; cases x <;> simp [h]⟩
theorem Fini.prod {X Y : Type} : Fini X → Fini Y → Fini (X × Y)
  | ⟨l, h⟩, ⟨k, h'⟩ => ⟨l.flatMap (fun x => k.map (fun y => (x, y))), by
      rintro ⟨x, y⟩; simp [h, h']⟩

open Classical in
theorem Fini.fun {X Y : Type} : Fini X → Fini Y → Fini (X → Y)
  | ⟨l, h⟩, ⟨k, h'⟩ => by
      have : ∀ l : List X, ∃ L : List (X → Y), ∀ f : X → Y, ∃ g, g ∈ L ∧ ∀ x, x ∈ l → g x = f x := by
        intro l
        induction l with
        | nil =>
          by_cases n : Nonempty (X → Y)
          · exact ⟨[Classical.choice n], fun f => ⟨_, List.mem_singleton.2 rfl, by simp⟩⟩
          · exact ⟨[], fun f => (n ⟨f⟩).elim⟩
        | cons a l ih =>
          obtain ⟨L, hL⟩ := ih
          refine ⟨L.flatMap (fun g => k.map (fun y x => if x = a then y else g x)), fun f => ?_⟩
          obtain ⟨g, hg, e⟩ := hL f
          refine ⟨fun x => if x = a then f a else g x, ?_, ?_⟩
          · exact List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨f a, h' _, rfl⟩⟩
          · intro x hx
            by_cases q : x = a
            · simp [q]
            · simp only [q, ite_false]
              exact e x ((List.mem_cons.1 hx).resolve_left q)
      obtain ⟨L, hL⟩ := this l
      refine ⟨L, fun f => ?_⟩
      obtain ⟨g, hg, e⟩ := hL f
      have : g = f := funext fun x => e x (h x)
      exact this ▸ hg

/-- A nonempty finite type is a retract of some `Fin n`. -/
theorem Fini.retract {X : Type} (_ : X) : Fini X →
    ∃ (n : Nat) (f : X → Fin n) (g : Fin n → X), ∀ x, g (f x) = x
  | ⟨l, h⟩ => by
      have h' : ∀ x, ∃ i : Fin l.length, l[i] = x := by
        intro x
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem (h x)
        exact ⟨⟨i, hi⟩, e⟩
      exact ⟨l.length, fun x => Classical.choose (h' x), fun i => l[i],
        fun x => Classical.choose_spec (h' x)⟩

/-- An automaton on any finite state type is enough for `Definable`. -/
theorem definable_of_fini (op : F → A → A → A) {Q : Type} (hQ : Fini Q)
    (δ : Q → F × Bool → Q) (s : Q)
    (h : ∀ t t' : Tree F A, SameType δ s t t' → val op t = val op t') : Definable op := by
  obtain ⟨n, f, g, e⟩ := hQ.retract s
  refine ⟨n, fun i γ => f (δ (g i) γ), f s, fun t t' ht => h t t' ?_⟩
  have fold : ∀ (u : List (F × Bool)) q, u.foldl (fun i γ => f (δ (g i) γ)) (f q) = f (u.foldl δ q) := by
    intro u
    induction u with
    | nil => intro q; rfl
    | cons γ u ih => intro q; simp only [List.foldl_cons, e]; exact ih _
  have inj : ∀ x y, f x = f y → x = y := fun x y h => by rw [← e x, h, e]
  intro q a
  have := ht (f q) a
  simp only [fold] at this
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, k⟩ := this.1 ⟨u, hu, rfl⟩
    exact ⟨v, hv, inj _ _ k⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, k⟩ := this.2 ⟨u, hu, rfl⟩
    exact ⟨v, hv, inj _ _ k⟩

theorem pigeon : ∀ (n : Nat) (f : Nat → Fin n), ∃ i j, i < j ∧ f i = f j := by
  intro n f
  apply Classical.byContradiction
  intro h
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j e
    rcases Nat.lt_trichotomy i j with k | k | k
    · exact (h ⟨i, j, k, e⟩).elim
    · exact k
    · exact (h ⟨j, i, k, e.symm⟩).elim
  have key : ∀ (n : Nat) (g : Nat → Nat), (∀ i j, g i = g j → i = j) → (∀ i, g i < n) → False := by
    intro n
    induction n with
    | zero => intro g _ b; exact absurd (b 0) (Nat.not_lt_zero _)
    | succ n ih =>
      intro g inj b
      by_cases q : ∃ k, g k = n
      · obtain ⟨k, hk⟩ := q
        refine ih (fun i => g (k + 1 + i)) (fun i j e => by have := inj _ _ e; omega) (fun i => ?_)
        have h1 := b (k + 1 + i)
        have h2 : g (k + 1 + i) ≠ n := fun e => by have := inj _ _ (e.trans hk.symm); omega
        show g (k + 1 + i) < n
        omega
      · refine ih g inj (fun i => ?_)
        have h1 := b i
        have h2 : g i ≠ n := fun e => q ⟨i, e⟩
        omega
  exact key n (fun i => (f i).val) (fun i j e => inj i j (Fin.ext e)) (fun i => (f i).isLt)

end OneLayer
