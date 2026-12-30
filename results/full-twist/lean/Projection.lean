/- Natural operations under deleting one vertex and embedding the remaining alphabet. -/
import Invariance
namespace Spokes
noncomputable section

abbrev rename (p : ℕ → ℕ) : EndF := FreeGroup.map p
theorem rename_X (p : ℕ → ℕ) (a : ℕ) : rename p (X a) = X (p a) := FreeGroup.map.of

theorem rename_Z {p : ℕ → ℕ} (hp : StrictMono p) {u v : F} (h : Z u v) :
    Z (rename p u) (rename p v) := by
  intro f
  refine Eq.trans (extend_pair (rename p) (rename p) (MonoidHom.id F) (MonoidHom.id F)
    (rename p) (fun t x => map_mul _ t x) (fun t x => map_mul _ x t) ?_ u v f) (h _)
  intro i j g
  simp only [MonoidHom.id_apply, rename_X, E_XX, entry, hp.injective.eq_iff, hp.lt_iff_lt,
    map_mul, map_one]

theorem rename_T {p : ℕ → ℕ} (hp : StrictMono p) (i j : ℕ) (u : F) :
    rename p (T i j u) = T (p i) (p j) (rename p u) := by
  suffices eq : (rename p).comp (T i j) = (T (p i) (p j)).comp (rename p) from
    DFunLike.congr_fun eq u
  apply FreeGroup.ext_hom
  intro k
  change rename p (T i j (X k)) = T (p i) (p j) (rename p (X k))
  simp only [rename_X, T_X, hp.injective.eq_iff, hp.lt_iff_lt, apply_ite (rename p), map_mul,
    map_inv]

theorem rename_B {p : ℕ → ℕ} (hp : StrictMono p) (i j : ℕ) (u : F) :
    rename p (B i j u) = B (p i) (p j) (rename p u) := by
  suffices eq : (rename p).comp (B i j) = (B (p i) (p j)).comp (rename p) from
    DFunLike.congr_fun eq u
  apply FreeGroup.ext_hom
  intro k
  change rename p (B i j (X k)) = B (p i) (p j) (rename p (X k))
  simp only [rename_X, B_X, hp.injective.eq_iff, hp.lt_iff_lt, apply_ite (rename p), map_mul,
    map_inv]

theorem del_T (k i j : ℕ) (u : F) :
    del k (T i j u) = if i = k ∨ j = k then del k u else T i j (del k u) := by
  suffices eq : (del k).comp (T i j) =
      if i = k ∨ j = k then del k else (T i j).comp (del k) by
    split_ifs at eq ⊢ <;> exact DFunLike.congr_fun eq u
  apply FreeGroup.ext_hom
  intro a
  split_ifs with h
  · change del k (T i j (X a)) = del k (X a)
    rw [T_X]
    rcases h with rfl|rfl <;> split_ifs <;> simp_all [del_X]
  · change del k (T i j (X a)) = T i j (del k (X a))
    obtain ⟨hi,hj⟩ := not_or.mp h
    by_cases ha : a = k
    · subst a; simp [T_X, del_X, hi, hj, Ne.symm hi, Ne.symm hj, apply_ite (del k), mul_assoc]
    · simp [T_X, del_X, hi, hj, ha, apply_ite (del k)]

theorem del_B (k i j : ℕ) (u : F) :
    del k (B i j u) = if i = k ∨ j = k then del k u else B i j (del k u) := by
  suffices eq : (del k).comp (B i j) =
      if i = k ∨ j = k then del k else (B i j).comp (del k) by
    split_ifs at eq ⊢ <;> exact DFunLike.congr_fun eq u
  apply FreeGroup.ext_hom
  intro a
  split_ifs with h
  · change del k (B i j (X a)) = del k (X a)
    rw [B_X]
    rcases h with rfl|rfl <;> split_ifs <;> simp_all [del_X]
  · change del k (B i j (X a)) = B i j (del k (X a))
    obtain ⟨hi,hj⟩ := not_or.mp h
    by_cases ha : a = k
    · subst a; simp [B_X, del_X, hi, hj, Ne.symm hi, Ne.symm hj, apply_ite (del k), mul_assoc]
    · simp [B_X, del_X, hi, hj, ha, apply_ite (del k)]

def up (k a : ℕ) := if a < k then a else a+1
theorem up_mono (k : ℕ) : StrictMono (up k) := by
  intro a b h
  unfold up
  split_ifs <;> omega

theorem up_down {i k : ℕ} (h : i ≠ k) : up k (down k i) = i := by
  unfold up down
  split_ifs <;> omega

theorem inc_X {k i : ℕ} (h : i ≠ k) : rename (up k) (X (down k i)) = del k (X i) := by
  rw [rename_X, up_down h, del_X, ite_eq_right h]

theorem drop_cons (k i j : ℕ) (s : Events) :
    dropVertex k ((i,j)::s) = if i = k ∨ j = k then dropVertex k s
      else (down k i, down k j)::dropVertex k s := by
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [dropVertex, hi, hj]

theorem drop_append (k : ℕ) (l r : Events) : dropVertex k (l ++ r) =
    dropVertex k l ++ dropVertex k r := by simp [dropVertex]

theorem project_go (k : ℕ) (s : Events) {u v : F} (h : rename (up k) u = del k v) :
    rename (up k) (go (dropVertex k s) u) = del k (go s v) := by
  induction s generalizing u v with
  | nil => exact h
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    rw [drop_cons, go_cons]
    split_ifs with c
    · apply ih; rw [del_T, ite_eq_left c, h]
    · rw [go_cons]
      apply ih
      obtain ⟨ha,hb⟩ := not_or.mp c
      rw [del_T, ite_eq_right c, rename_T (up_mono k), h, up_down ha, up_down hb]

theorem project_back (k : ℕ) (s : Events) {u v : F} (h : rename (up k) u = del k v) :
    rename (up k) (back (dropVertex k s) u) = del k (back s v) := by
  induction s with
  | nil => exact h
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    rw [drop_cons, back_cons, del_B]
    split_ifs with c
    · exact ih
    · obtain ⟨ha,hb⟩ := not_or.mp c
      rw [back_cons, rename_B (up_mono k), up_down ha, up_down hb, ih]

theorem drop_ordered {s : Events} (k : ℕ) (h : Ordered s) : Ordered (dropVertex k s) := by
  intro e he
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp he
  obtain ⟨mem, ne⟩ := List.mem_filter.mp hab
  have lt : a < b := h _ mem
  simp at ne
  change down k a < down k b
  unfold down
  split_ifs <;> omega

end
end Spokes
