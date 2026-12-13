import Graph

namespace KST

def level (k : Kind) : Nat :=
  if k.val < 3 then 2 else if k.val < 14 then rank k + 1 else
  if k.val = 22 then 10 else 0

set_option maxRecDepth 6000 in
private theorem levelCheck :
    ∀ m ∈ maskList, ∀ i j : Kind, classArc m i j = true →
      level i ≤ level j ∧ (level i = level j → i.val < 3 ∧ j.val < 3) := by
  decide +kernel

theorem walk_level {m : Mask} {u v : Vertex} {n : Nat} (hw : Walk (candidate m) u v n) :
    level u.1 ≤ level v.1 := by
  induction hw with
  | nil => omega
  | cons h _ ih => exact Nat.le_trans ((levelCheck m (mem_masks m) _ _ h).1) ih

theorem same_class_no_walk {m : Mask} {u v : Vertex} (hk : u.1 = v.1) (hne : u ≠ v) :
    ¬ ∃ n, Walk (candidate m) u v n := by
  rintro ⟨n,hw⟩
  cases hw with
  | nil => exact hne rfl
  | cons he hw =>
    have ⟨hstep,htri⟩ := levelCheck m (mem_masks m) _ _ he
    have hrest := walk_level hw
    rw [← hk] at hrest
    have ht := (htri (Nat.le_antisymm hstep hrest)).1
    have hv : v.1.val < 3 := hk ▸ ht
    have hsize (k : Kind) (h : k.val < 3) : size k = 1 := by
      have h' : k.val < 10 := by omega
      simp [size,h']
    exact hne (vertex_ext hk (by
      have hu := u.2.isLt
      have hv' := v.2.isLt
      have h1 := hsize _ ht
      have h2 := hsize _ hv
      omega))

def unseen : Nat := 24

structure Labels (m : Mask) (d : Kind → Kind → Nat) : Prop where
  diagonal : ∀ s, d s s = 0
  bound : ∀ s t, d s t ≤ unseen
  step : ∀ s i j, classArc m i j = true → d s i < unseen →
    d s j < unseen ∧ d s j ≤ d s i + 1
  previous : ∀ s t, s ≠ t → d s t < unseen →
    ∃ p, classArc m p t = true ∧ d s p + 1 = d s t

private theorem labels_walk {m : Mask} {d : Kind → Kind → Nat} (h : Labels m d)
    {u v : Vertex} {n : Nat} (hw : Walk (candidate m) u v n) :
    d u.1 v.1 < unseen ∧ d u.1 v.1 ≤ n := by
  suffices ∀ s : Kind, d s u.1 < unseen →
      d s v.1 < unseen ∧ d s v.1 ≤ d s u.1 + n by
    simpa [h.diagonal] using this u.1 (by simp [h.diagonal, unseen])
  induction hw with
  | nil => intro s hs; exact ⟨hs, by omega⟩
  | cons he _ ih =>
    intro s hs
    obtain ⟨hf, hb⟩ := h.step s _ _ he hs
    obtain ⟨ht, hl⟩ := ih s hf
    exact ⟨ht, by omega⟩

private theorem size_pos (k : Kind) : 0 < size k := by
  unfold size
  split
  · decide
  · split <;> decide

private theorem labels_realized {m : Mask} {d : Kind → Kind → Nat} (h : Labels m d)
    {u v : Vertex} (hne : u.1 ≠ v.1) (hs : d u.1 v.1 < unseen) :
    Walk (candidate m) u v (d u.1 v.1) := by
  generalize he : d u.1 v.1 = n at *
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    obtain ⟨p, hp, heq⟩ := h.previous _ _ hne (by omega)
    by_cases hsame : u.1 = p
    · subst p
      rw [h.diagonal] at heq
      have hn : n = 1 := by omega
      rw [hn]
      exact Walk.cons (D := candidate m) (u := u) (v := v) hp (.nil v)
    · let w : Vertex := ⟨p, ⟨0, size_pos p⟩⟩
      have hed : d u.1 w.1 + 1 = n := heq.trans he
      have hw := ih (d u.1 w.1) (by omega) (v := w) hsame rfl (by omega)
      have hres := walk_snoc hw (w := v) hp
      rw [← hed]
      exact hres

theorem distance_labels {m : Mask} {d : Kind → Kind → Nat} (h : Labels m d) (u v : Vertex) :
    distance (candidate m) u v = if d u.1 v.1 = unseen then 0 else d u.1 v.1 := by
  by_cases hk : u.1 = v.1
  · have hzero : d u.1 v.1 = 0 := by rw [hk, h.diagonal]
    rw [hzero]
    change distance (candidate m) u v = 0
    by_cases he : u = v
    · subst v
      exact Nat.eq_zero_of_le_zero (distance_spec (Walk.nil u)).2
    · exact distance_of_unreachable (same_class_no_walk hk he)
  · by_cases ht : d u.1 v.1 = unseen
    · simp only [ht, ite_true]
      exact distance_of_unreachable (fun ⟨n,hw⟩ => (Nat.ne_of_lt (labels_walk h hw).1) ht)
    · simp only [ht, ite_false]
      have hlt := Nat.lt_of_le_of_ne (h.bound u.1 v.1) ht
      obtain ⟨hm,hl⟩ := distance_spec (labels_realized h hk hlt)
      exact Nat.le_antisymm hl (labels_walk h hm).2

end KST
