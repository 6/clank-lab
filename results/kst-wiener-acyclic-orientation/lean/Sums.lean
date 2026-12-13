import Statement

namespace KST

theorem total_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    total (a :: l) f = f a + total l f := rfl

theorem total_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    total (l.map g) f = total l (fun x => f (g x)) := by simp [total, List.map_map, Function.comp_def]

theorem total_append {α : Type} (l s : List α) (f : α → Nat) :
    total (l ++ s) f = total l f + total s f := by simp [total, List.sum_append]

theorem total_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    total (l.flatMap g) f = total l (fun x => total (g x) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, total_append, ih, total_cons]

theorem total_congr {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : total l f = total l g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_add {α : Type} (l : List α) (f g : α → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total_cons, ih]; omega

theorem total_mul {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    total l (fun x => k * f x) = k * total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total_cons, ih, Nat.mul_add]

theorem total_const {α : Type} (l : List α) (k : Nat) :
    total l (fun _ => k) = l.length * k := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total_cons, ih, Nat.add_mul, Nat.add_comm]

theorem total_swap {α β : Type} (l : List α) (s : List β) (f : α → β → Nat) :
    total l (fun x => total s (f x)) = total s (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simpa [total] using (total_const s 0).symm
  | cons x l ih =>
    simp only [total_cons, ih, total_add]

theorem total_erase {α : Type} [DecidableEq α] (l : List α) {a : α}
    (ha : a ∈ l) (f : α → Nat) : total l f = f a + total (l.erase a) f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases hab : b = a
    · subst b
      simp [total_cons]
    · have hba : ¬ (b == a) := by simpa using hab
      have hal : a ∈ l := by simpa [List.mem_cons, Ne.symm hab] using ha
      rw [List.erase_cons_tail hba, total_cons, total_cons, ih hal]
      omega

theorem total_le_of_subset {α : Type} [DecidableEq α] (l s : List α)
    (hn : l.Nodup) (hs : l ⊆ s) (f : α → Nat) : total l f ≤ total s f := by
  induction l generalizing s with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    have ha := hs List.mem_cons_self
    have hh : l ⊆ s.erase a := by
      intro b hb
      have hne : b ≠ a := fun e => hn'.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).2 (hs (List.mem_cons_of_mem a hb))
    rw [total_cons, total_erase s ha f]
    exact Nat.add_le_add_left (ih _ hn'.2 hh) _

theorem lower_total {α : Type} (l : List α) (f : α → Nat) (a : Nat)
    (h : ∀ x ∈ l, a ≤ f x) : l.length * a ≤ total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, total_cons]
    omega

theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  rcases v with ⟨k, i⟩
  exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

theorem nodup_map_of_injective {α β : Type} {l : List α} {f : α → β}
    (hn : l.Nodup) (hf : ∀ ⦃x y⦄, f x = f y → x = y) : (l.map f).Nodup := by
  exact List.pairwise_map.mpr (hn.imp (fun h eq => h (hf eq)))

theorem vertices_nodup : vertices.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun k _ => nodup_map_of_injective (List.nodup_finRange _) (by
    intro x y h
    cases h
    rfl), (List.nodup_finRange 23).imp ?_⟩
  intro i j hij u hu v hv h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  exact hij (congrArg Sigma.fst h)

end KST
