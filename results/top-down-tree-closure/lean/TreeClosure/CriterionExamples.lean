import TreeClosure.Sufficiency
import TreeClosure.Search
/-! Sanity checks of the definitions; none of this is used in the proof. -/
namespace OneLayer

/-- `Reach` is what its comment says: the entry occurs in some tree with value in `B`. -/
theorem reach_iff {F A : Type} (op : F → A → A → A) (B : A → Prop) (u : List (F × Bool)) (a : A) :
    Reach op B u a ↔ ∃ t : Tree F A, (u, a) ∈ entries t ∧ B (val op t) := by
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨c, rfl, rfl⟩ := ctx_of_Phi op u m hm
    exact ⟨plug c (.leaf a), entry_plug_leaf a c, by rw [val_plug]; exact h⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨m, hm, e⟩ := val_of_entry op t u a ht
    exact ⟨m, hm, e ▸ h⟩

/-- Value 1: all leaves are 1. Value 2: the leftmost leaf is 2 and no subtree hanging from the leftmost path has all leaves 1. -/
def ex : Fin 1 → Fin 3 → Fin 3 → Fin 3 := fun _ x y =>
  match x, y with
  | 1, 1 => 1
  | 2, 0 => 2
  | 2, 2 => 2
  | _, _ => 0

/-- It fails (N). -/
theorem ex_not_N : ¬ CondN ex := by
  intro h
  have := h [(0, false)] [] (0, false) (side ex (0, false) 0) id (Phi_single ex _ 0) rfl
    ⟨0, by funext x; revert x; decide⟩ (.node 0 (.leaf 1) (.leaf 1)) (by
      intro e he
      simp only [entries, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨_, Phi_single ex _ 0, by funext x; revert x; decide⟩
      · exact ⟨_, Phi_single ex _ 0, by funext x; revert x; decide⟩)
  exact absurd (congrFun this 2) (by decide)

open DTD in
/-- It satisfies (S): every set `Φ(v)` with `v` not empty is one of four, and (S) holds for each of these. -/
theorem ex_S : CondS ex := by
  let fam : List (List (DTD.Map 3)) := [
    [#v[0,0,2], #v[0,1,0]], [#v[0,0,2], #v[0,1,0], #v[0,0,0]],
    [#v[0,0,0], #v[0,1,0], #v[2,0,2]], [#v[0,0,0], #v[0,1,0], #v[2,0,2], #v[2,2,2]]]
  have same : ∀ {l l' : List (DTD.Map 3)} {v}, sameL l l' = true → Lists ex l v → Lists ex l' v := fun e h m =>
    (decide_eq_decide.1 (congrFun ((sameL_iff _ _).1 e) m)).symm.trans (h m)
  have start : ∀ γ : Fin 1 × Bool, ∃ l, l ∈ fam ∧ sameL (letterL ex γ) l = true := by
    rintro ⟨f, d⟩; cases Subsingleton.elim f 0; revert d; decide +kernel
  have step : ∀ (γ : Fin 1 × Bool) l, l ∈ fam → ∃ l', l' ∈ fam ∧ sameL (prodL (letterL ex γ) l) l' = true := by
    rintro ⟨f, d⟩; cases Subsingleton.elim f 0; revert d; decide +kernel
  have ok : ∀ l, l ∈ fam → ∀ e, e ∈ l → ∀ k, k ∈ l → ∀ k', k' ∈ l →
      comp (comp e k) k = comp e k ∧ comp (comp e k) k' = comp (comp e k') k := by decide +kernel
  have all : ∀ v : List (Fin 1 × Bool), v ≠ [] → ∃ l, l ∈ fam ∧ Lists ex l v := by
    intro v
    induction v with
    | nil => intro h; exact absurd rfl h
    | cons γ v ih =>
      intro _
      by_cases hv : v = []
      · subst hv
        obtain ⟨l, hl, e⟩ := start γ
        exact ⟨l, hl, same e (lists_letter ex γ)⟩
      · obtain ⟨l, hl, k⟩ := ih hv
        obtain ⟨l', hl', e⟩ := step γ l hl
        exact ⟨l', hl', same e (lists_prod ex (lists_letter ex γ) k)⟩
  intro v hv _ e k k' he hk hk'
  obtain ⟨l, hl, h⟩ := all v hv
  have := ok l hl (tab e) ((h _).2 (by rwa [fn_tab])) (tab k) ((h _).2 (by rwa [fn_tab])) (tab k')
    ((h _).2 (by rwa [fn_tab]))
  have c := congrArg Map.fn this.1
  have d := congrArg Map.fn this.2
  simp only [fn_comp, fn_tab] at c d
  exact ⟨c, d⟩

/-- So `Definable` isn't always true. -/
theorem ex_not_definable : ¬ Definable ex := fun h => ex_not_N (condN_of_definable ex h)

/-- A constant operation is definable, though its values aren't all equal: `Definable` isn't always false. -/
theorem const_definable : Definable (fun (_ : Fin 1) (_ _ : Fin 2) => (0 : Fin 2)) := by
  refine ⟨2, fun _ _ => 1, 0, fun t t' h => ?_⟩
  have st : ∀ (u : List (Fin 1 × Bool)) (q : Fin 2), q = 1 → u.foldl (fun _ _ => (1 : Fin 2)) q = 1 := by
    intro u; induction u with
    | nil => intro q e; exact e
    | cons g u ih => intro q _; exact ih _ rfl
  have key : ∀ (a : Fin 2) (t : Tree (Fin 1) (Fin 2)),
      (∃ u, (u, a) ∈ entries t ∧ u.foldl (fun _ _ => (1 : Fin 2)) 0 = 0) → t = .leaf a := by
    rintro a t ⟨u, hu, e⟩
    cases u with
    | nil =>
      cases t with
      | leaf b => simp [entries] at hu; rw [hu]
      | node f l r => simp [entries] at hu
    | cons g u => exact absurd ((st u _ rfl).symm.trans e) (by decide)
  cases t with
  | leaf a => rw [key a t' ((h 0 a).1 ⟨[], by simp [entries], rfl⟩)]
  | node f l r =>
    cases t' with
    | leaf a => cases key a _ ((h 0 a).2 ⟨[], by simp [entries], rfl⟩)
    | node f' l' r' => rfl

end OneLayer
