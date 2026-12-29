import Et0l.Tour

/-! # The binary tree: depth-first tours, symmetric order, frontiers -/

namespace Et0l

theorem edge_side {f c : Vtx} (hc : c ≠ []) (h : c ≠ f) : f <:+ c ↔ f <:+ c.tail := by
  cases c with
  | nil => exact absurd rfl hc
  | cons b v =>
    rw [List.suffix_cons_iff, List.tail_cons]
    exact ⟨fun h' => h'.resolve_left fun e => h e.symm, Or.inr⟩

theorem not_suffix_tail {f : Vtx} (hf : f ≠ []) : ¬ f <:+ f.tail := by
  intro h
  have := h.length_le
  have h2 := List.length_pos_iff.2 hf
  simp at this; omega

theorem dart_side {f : Vtx} {d : Dart} (hd : d.1 ≠ []) (h : d.1 ≠ f) :
    f <:+ d.src ↔ f <:+ d.tgt := by
  obtain ⟨c, b⟩ := d
  cases b
  · simpa [Dart.src, Dart.tgt] using edge_side hd h
  · simpa [Dart.src, Dart.tgt] using (edge_side hd h).symm

theorem dart_flip {f : Vtx} {d : Dart} (hd : d.1 ≠ []) (h : d.1 = f) :
    ¬ (f <:+ d.src ↔ f <:+ d.tgt) := by
  obtain ⟨c, b⟩ := d
  simp only at h hd; subst h
  have := not_suffix_tail hd
  cases b <;> simp [Dart.src, Dart.tgt, this]

/-! ## The tour -/

/-- A list of darts is a walk. -/
def IsWalk : Vtx → List Dart → Vtx → Prop
  | a, [], b => a = b
  | a, d :: l, b => d.src = a ∧ IsWalk d.tgt l b

theorem IsWalk.append : ∀ {a : Vtx} {l l' : List Dart} {b c : Vtx}, IsWalk a l b → IsWalk b l' c →
    IsWalk a (l ++ l') c
  | _, [], _, _, _, h, h' => by simp only [IsWalk] at h; subst h; exact h'
  | _, _ :: _, _, _, _, ⟨h1, h2⟩, h' => ⟨h1, h2.append h'⟩

theorem dfs_succ (o : Vtx → Bool) (k : ℕ) (v : Vtx) : dfs o (k + 1) v =
    ((o v :: v, true) :: dfs o k (o v :: v) ++ [(o v :: v, false)]) ++
      (((!o v) :: v, true) :: dfs o k ((!o v) :: v) ++ [((!o v) :: v, false)]) := by
  simp [dfs]

theorem dfs_walk (o : Vtx → Bool) : ∀ k v, IsWalk v (dfs o k v) v
  | 0, _ => rfl
  | k + 1, v => by
      have key : ∀ b : Bool, IsWalk v ((b :: v, true) :: dfs o k (b :: v) ++ [(b :: v, false)]) v :=
        fun b => IsWalk.append (b := b :: v) ⟨rfl, dfs_walk o k (b :: v)⟩ ⟨rfl, rfl⟩
      rw [dfs_succ]
      exact (key _).append (key _)

theorem mem_dfs {o : Vtx → Bool} : ∀ {k v} {d : Dart},
    d ∈ dfs o k v ↔ v <:+ d.1 ∧ d.1 ≠ v ∧ d.1.length ≤ v.length + k
  | 0, v, d => by
      simp only [dfs, List.not_mem_nil, false_iff, not_and]
      intro h h1 h2
      exact h1 (h.eq_of_length_le (by omega)).symm
  | k + 1, v, d => by
      have key : ∀ b : Bool, d ∈ ((b :: v, true) :: dfs o k (b :: v) ++ [(b :: v, false)]) ↔
          b :: v <:+ d.1 ∧ d.1.length ≤ v.length + (k + 1) := by
        intro b
        obtain ⟨c, e⟩ := d
        simp only [List.cons_append, List.mem_cons, List.mem_append,
          mem_dfs (k := k) (v := b :: v), Prod.mk.injEq, List.length_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨rfl, -⟩ | ⟨h1, -, h2⟩ | ⟨rfl, -⟩)
          · exact ⟨List.suffix_rfl, by simp⟩
          · exact ⟨h1, by omega⟩
          · exact ⟨List.suffix_rfl, by simp⟩
        · rintro ⟨h1, h2⟩
          by_cases h3 : c = b :: v
          · cases e <;> simp [h3]
          · exact Or.inr (Or.inl ⟨h1, h3, by omega⟩)
      rw [dfs_succ, List.mem_append, key, key, ← or_and_right, ← and_assoc]
      refine and_congr_left fun _ => ?_
      constructor
      · rintro (h | h)
        all_goals
          refine ⟨(List.suffix_cons _ _).trans h, fun e => ?_⟩
          have := h.length_le
          rw [e] at this; simp at this
      · rintro ⟨⟨l, h1⟩, h2⟩
        rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
        · exact absurd h1.symm h2
        · have h3 : b :: v <:+ d.1 := ⟨l', by rw [← h1]; simp⟩
          rcases Bool.eq_or_eq_not b (o v) with rfl | rfl
          exacts [Or.inl h3, Or.inr h3]

theorem dfs_nodup (o : Vtx → Bool) : ∀ k v, (dfs o k v).Nodup
  | 0, _ => .nil
  | k + 1, v => by
      have key : ∀ b : Bool, ((b :: v, true) :: dfs o k (b :: v) ++ [(b :: v, false)]).Nodup := by
        intro b
        rw [List.nodup_append, List.nodup_cons]
        refine ⟨⟨fun h => (mem_dfs.1 h).2.1 rfl, dfs_nodup o k _⟩, by simp, ?_⟩
        intro d hd d' hd' e
        rw [List.mem_singleton] at hd'
        subst e; subst hd'
        rcases List.mem_cons.1 hd with h | h
        · simp at h
        · exact (mem_dfs.1 h).2.1 rfl
      have side : ∀ b : Bool, ∀ d ∈ ((b :: v, true) :: dfs o k (b :: v) ++ [(b :: v, false)]),
          b :: v <:+ d.1 := by
        intro b d hd
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hd
        rcases hd with rfl | h | rfl
        exacts [List.suffix_rfl, (mem_dfs.1 h).1, List.suffix_rfl]
      rw [dfs_succ, List.nodup_append]
      refine ⟨key _, key _, ?_⟩
      intro d hd d' hd' e
      subst e
      have h1 := side _ _ hd
      have h2 := side _ _ hd'
      have h3 := List.suffix_of_suffix_length_le h1 h2 (by simp)
      have h4 := h3.eq_of_length (by simp)
      simp at h4

theorem dfs_infix {o : Vtx → Bool} {b : Bool} {j : ℕ} : ∀ {k : ℕ} {v l : Vtx}, l.length + 1 + j = k →
    ((b :: (l ++ v), true) :: dfs o j (b :: (l ++ v)) ++ [(b :: (l ++ v), false)]) <:+: dfs o k v
  | 0, _, _, h => by omega
  | k + 1, v, l, h => by
      have key : ∀ b' : Bool, ((b' :: v, true) :: dfs o k (b' :: v) ++ [(b' :: v, false)]) <:+:
          dfs o (k + 1) v := by
        intro b'
        rw [dfs_succ]
        rcases Bool.eq_or_eq_not b' (o v) with rfl | rfl
        exacts [(List.prefix_append _ _).isInfix, (List.suffix_append _ _).isInfix]
      rcases List.eq_nil_or_concat l with rfl | ⟨l', b', rfl⟩
      · obtain rfl : j = k := by simp at h; omega
        exact key b
      · have h1 := dfs_infix (o := o) (b := b) (j := j) (k := k) (v := b' :: v) (l := l')
          (by simp at h; omega)
        have h2 : b :: (l' ++ [b'] ++ v) = b :: (l' ++ b' :: v) := by simp
        rw [List.concat_eq_append, h2]
        refine h1.trans (List.IsInfix.trans ?_ (key b'))
        exact ⟨[(b' :: v, true)], [(b' :: v, false)], by simp⟩

section Slots
variable (o : Vtx → Bool) (H : ℕ)

/-- the number of slots -/
def nn : ℕ := (dfs o H []).length
/-- the dart of slot `i` -/
def dt (i : ℕ) : Dart := (dfs o H []).getD i ([], true)
/-- the vertex before slot `i` -/
def cor (i : ℕ) : Vtx := if i < nn o H then (dt o H i).src else []

variable {o H}

theorem dt_mem {i : ℕ} (h : i < nn o H) : dt o H i ∈ dfs o H [] := by
  unfold dt; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem dt_edge {i : ℕ} (h : i < nn o H) : IsEdge H (dt o H i).1 := by
  have := mem_dfs.1 (dt_mem h)
  exact ⟨this.2.1, by simpa using this.2.2⟩

theorem dt_inj {i j : ℕ} (hi : i < nn o H) (hj : j < nn o H) (h : dt o H i = dt o H j) : i = j := by
  unfold dt at h
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff (dfs_nodup o H [])).1 h

theorem dt_surj {c : Vtx} (hc : IsEdge H c) (b : Bool) : ∃ i < nn o H, dt o H i = (c, b) := by
  have : (c, b) ∈ dfs o H [] := mem_dfs.2 ⟨List.nil_suffix, hc.1, by simpa using hc.2⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem this
  exact ⟨i, hi, by unfold dt; rw [List.getD_eq_getElem _ _ hi, e]⟩

theorem walk_getElem : ∀ {a : Vtx} {l : List Dart} {b : Vtx}, IsWalk a l b → ∀ i (hi : i < l.length),
    l[i].tgt = if h : i + 1 < l.length then l[i + 1].src else b
  | _, [], _, _, i, hi => by simp at hi
  | _, [d], _, ⟨_, h2⟩, 0, _ => by simpa [IsWalk] using h2
  | _, d :: d' :: l, _, ⟨_, h2, _⟩, 0, _ => by simp [h2]
  | _, d :: l, _, ⟨_, h2⟩, i + 1, hi => by
      have := walk_getElem h2 i (by simpa using hi)
      simpa using this

theorem dt_src {i : ℕ} (h : i < nn o H) : (dt o H i).src = cor o H i := by simp [cor, h]

theorem dt_tgt {i : ℕ} (h : i < nn o H) : (dt o H i).tgt = cor o H (i + 1) := by
  have h1 := walk_getElem (dfs_walk o H []) i h
  unfold cor dt nn
  rw [List.getD_eq_getElem _ _ h, h1]
  split_ifs with h2
  · rw [List.getD_eq_getElem _ _ h2]
  · rfl

theorem cor_zero : cor o H 0 = [] := by
  unfold cor
  split_ifs with h
  · have h1 := dfs_walk o H []
    unfold dt
    rw [List.getD_eq_getElem _ _ h]
    revert h h1
    unfold nn
    cases dfs o H [] with
    | nil => intro h; simp at h
    | cons d l => intro _ h1; exact h1.1
  · rfl

theorem cor_last {i : ℕ} (h : nn o H ≤ i) : cor o H i = [] := by simp [cor, Nat.not_lt.2 h]

/-- Without a traversal of `f` the walk stays on one side of `f`. -/
theorem side_eq {f : Vtx} {i : ℕ} : ∀ {j : ℕ}, i ≤ j → j ≤ nn o H →
    (∀ s, i ≤ s → s < j → (dt o H s).1 ≠ f) → (f <:+ cor o H i ↔ f <:+ cor o H j) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro _ _; rfl
  | succ j hij ih =>
    intro hj h
    rw [ih (by omega) fun s h1 h2 => h s h1 (by omega), ← dt_src (by omega), ← dt_tgt (by omega)]
    exact dart_side (dt_edge (by omega)).1 (h j hij (by omega))

/-- One traversal of `f` changes the side. -/
theorem side_ne {f : Vtx} {i j s : ℕ} (h1 : i ≤ s) (h2 : s < j) (h3 : j ≤ nn o H)
    (h4 : (dt o H s).1 = f) (h5 : ∀ s', i ≤ s' → s' < j → s' ≠ s → (dt o H s').1 ≠ f) :
    ¬ (f <:+ cor o H i ↔ f <:+ cor o H j) := by
  rw [side_eq h1 (by omega) fun s' h6 h7 => h5 s' h6 (by omega) (by omega),
    ← side_eq (i := s + 1) h2 h3 fun s' h6 h7 => h5 s' (by omega) h7 (by omega),
    ← dt_src (by omega), ← dt_tgt (by omega)]
  exact dart_flip (dt_edge (by omega)).1 h4

/-- The slots strictly below an edge lie between its two slots. -/
theorem nested {c c' : Vtx} {i₀ i₁ j : ℕ} (h01 : i₀ < i₁) (h1 : i₁ < nn o H) (hj : j < nn o H)
    (e0 : (dt o H i₀).1 = c) (e1 : (dt o H i₁).1 = c) (ej : (dt o H j).1 = c') (h : c <:+ c')
    (hne : c ≠ c') : i₀ < j ∧ j < i₁ := by
  have hc : c ≠ [] := e0 ▸ (dt_edge (by omega)).1
  have only : ∀ s, s < nn o H → (dt o H s).1 = c → s = i₀ ∨ s = i₁ := by
    intro s hs es
    have h2 : ∀ {a b : ℕ}, a < nn o H → b < nn o H → (dt o H a).1 = c → (dt o H b).1 = c →
        (dt o H a).2 = (dt o H b).2 → a = b :=
      fun ha hb h3 h4 h5 => dt_inj ha hb (Prod.ext (h3.trans h4.symm) h5)
    by_cases h3 : (dt o H s).2 = (dt o H i₀).2
    · exact Or.inl (h2 hs (by omega) es e0 h3)
    by_cases h4 : (dt o H s).2 = (dt o H i₁).2
    · exact Or.inr (h2 hs h1 es e1 h4)
    have h5 : (dt o H i₀).2 = (dt o H i₁).2 := by
      cases h6 : (dt o H s).2 <;> cases h7 : (dt o H i₀).2 <;> cases h8 : (dt o H i₁).2 <;> simp_all
    exact absurd (h2 (by omega) h1 e0 e1 h5) (by omega)
  have hne0 : j ≠ i₀ := fun e => hne (by rw [← e0, ← ej, e])
  have hne1 : j ≠ i₁ := fun e => hne (by rw [← e1, ← ej, e])
  have hbelow : c <:+ cor o H j := by
    rw [← dt_src hj]
    have h2 : c <:+ c'.tail := (edge_side (ej ▸ (dt_edge hj).1) hne.symm).1 h
    unfold Dart.src
    split_ifs <;> rw [ej] <;> assumption
  have hroot : ¬ c <:+ ([] : Vtx) := fun h => hc (List.suffix_nil.1 h)
  constructor
  · by_contra h2
    refine hroot ?_
    rw [← cor_zero (o := o) (H := H), side_eq (Nat.zero_le j) hj.le]
    · exact hbelow
    · intro s _ hs e; rcases only s (by omega) e with h | h <;> omega
  · by_contra h2
    refine hroot ?_
    rw [← cor_last (o := o) (H := H) le_rfl, ← side_eq hj.le le_rfl]
    · exact hbelow
    · intro s hs hs' e; rcases only s hs' e with h | h <;> omega

theorem infix_index {a b : Dart} (h : [a, b] <:+: dfs o H []) :
    ∃ i, i + 1 < nn o H ∧ dt o H i = a ∧ dt o H (i + 1) = b := by
  obtain ⟨l, l', h⟩ := h
  refine ⟨l.length, ?_, ?_, ?_⟩
  · unfold nn; rw [← h]; simp
  · unfold dt; rw [← h]; simp
  · unfold dt; rw [← h]; simp

theorem leaf_consecutive {c : Vtx} (hc : c ≠ []) (hl : c.length = H) :
    ∃ i, i + 1 < nn o H ∧ dt o H i = (c, true) ∧ dt o H (i + 1) = (c, false) := by
  obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hc
  have := dfs_infix (o := o) (b := b) (j := 0) (k := H) (v := []) (l := v) (by simpa using hl)
  exact infix_index (by simpa [dfs] using this)

theorem enter_consecutive {v : Vtx} (hv : v ≠ []) (hl : v.length < H) :
    ∃ i, i + 1 < nn o H ∧ dt o H i = (v, true) ∧ dt o H (i + 1) = (o v :: v, true) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨j, hj⟩ : ∃ j, H = w.length + 1 + (j + 1) := ⟨H - w.length - 2, by simp at hl; omega⟩
  have := dfs_infix (o := o) (b := b) (j := j + 1) (k := H) (v := []) (l := w) hj.symm
  simp only [List.append_nil] at this
  refine infix_index (List.IsInfix.trans ?_ this)
  exact ⟨[], dfs o j (o (b :: w) :: b :: w) ++ (o (b :: w) :: b :: w, false) ::
    ((!o (b :: w)) :: b :: w, true) :: (dfs o j ((!o (b :: w)) :: b :: w) ++
      [((!o (b :: w)) :: b :: w, false), (b :: w, false)]), by rw [dfs_succ]; simp⟩

theorem turn_consecutive {v : Vtx} (hl : v.length < H) :
    ∃ i, i + 1 < nn o H ∧ dt o H i = (o v :: v, false) ∧ dt o H (i + 1) = ((!o v) :: v, true) := by
  have h0 : ∀ j, [((o v :: v, false) : Dart), ((!o v) :: v, true)] <:+: dfs o (j + 1) v := by
    intro j
    exact ⟨(o v :: v, true) :: dfs o j (o v :: v), dfs o j ((!o v) :: v) ++ [((!o v) :: v, false)],
      by rw [dfs_succ]; simp⟩
  cases v with
  | nil =>
    obtain ⟨j, rfl⟩ : ∃ j, H = j + 1 := ⟨H - 1, by simp at hl; omega⟩
    exact infix_index (h0 j)
  | cons b w =>
    obtain ⟨j, hj⟩ : ∃ j, H = w.length + 1 + (j + 1) := ⟨H - w.length - 2, by simp at hl; omega⟩
    have := dfs_infix (o := o) (b := b) (j := j + 1) (k := H) (v := []) (l := w) hj.symm
    simp only [List.append_nil] at this
    refine infix_index ((h0 j).trans (List.IsInfix.trans ?_ this))
    exact ⟨[(b :: w, true)], [(b :: w, false)], by simp⟩

end Slots

/-! ## Symmetric order -/

/-- Two vertices that are not nested separate below a common vertex. -/
theorem branch {w : Vtx} : ∀ {p : Vtx}, ¬ p <:+ w →
    ∃ (a : Vtx) (b : Bool), b :: a <:+ p ∧ (w = a ∨ (!b) :: a <:+ w)
  | [], h => absurd List.nil_suffix h
  | b :: p, h => by
      by_cases h1 : p <:+ w
      · obtain ⟨l, rfl⟩ := h1
        refine ⟨p, b, List.suffix_rfl, ?_⟩
        rcases List.eq_nil_or_concat l with rfl | ⟨l', b', rfl⟩
        · exact Or.inl rfl
        · right
          rcases Bool.eq_or_eq_not b' b with rfl | rfl
          · exact absurd ⟨l', by simp⟩ h
          · exact ⟨l', by simp⟩
      · obtain ⟨a, b', h2, h3⟩ := branch h1
        exact ⟨a, b', h2.trans (List.suffix_cons _ _), h3⟩

/-- symmetric order in the tree of height `H` -/
def ipos (H : ℕ) : Vtx → ℤ
  | [] => 2 ^ H
  | b :: v => if b then ipos H v + 2 ^ (H - (v.length + 1)) else ipos H v - 2 ^ (H - (v.length + 1))

theorem ipos_near {H : ℕ} {v : Vtx} : ∀ {l : Vtx}, (l ++ v).length ≤ H →
    ipos H (l ++ v) + 2 ^ (H - (l ++ v).length) ≤ ipos H v + 2 ^ (H - v.length) ∧
    ipos H v + 2 ^ (H - (l ++ v).length) ≤ ipos H (l ++ v) + 2 ^ (H - v.length)
  | [], _ => by simp
  | b :: l, h => by
      simp only [List.cons_append, List.length_cons] at h
      obtain ⟨h1, h2⟩ := ipos_near (H := H) (v := v) (l := l) (by omega)
      have h3 : (2 : ℤ) ^ (H - (l ++ v).length) = 2 * 2 ^ (H - ((l ++ v).length + 1)) := by
        rw [← pow_succ']; congr 1; omega
      have h4 : (0 : ℤ) < 2 ^ (H - ((l ++ v).length + 1)) := by positivity
      simp only [List.cons_append, List.length_cons, ipos]
      split_ifs <;> constructor <;> linarith

theorem ipos_side {H : ℕ} {a u : Vtx} {b : Bool} (h : b :: a <:+ u) (hu : u.length ≤ H) :
    if b then ipos H a < ipos H u else ipos H u < ipos H a := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨h1, h2⟩ := ipos_near (v := b :: a) (l := l) hu
  have h3 : (0 : ℤ) < 2 ^ (H - (l ++ b :: a).length) := by positivity
  simp only [List.length_cons, ipos] at h1 h2
  cases b
  · simp only [Bool.false_eq_true, ite_false] at *; linarith
  · simp only [ite_true] at *; linarith

theorem ipos_pos {H : ℕ} {u : Vtx} (hu : u.length ≤ H) : 0 < ipos H u := by
  have h1 := (ipos_near (H := H) (v := []) (l := u) (by simpa using hu)).2
  have h3 : (0 : ℤ) < 2 ^ (H - (u ++ []).length) := by positivity
  simp only [List.append_nil, List.length_nil, ipos, Nat.sub_zero] at h1 h3
  linarith

/-- the ranking used for the families -/
def rk (H : ℕ) (v : Vtx) : ℕ :=
  if v.length ≤ H then 2 * (ipos H v).toNat else 2 * Encodable.encode v + 1

theorem ipos_inj {H : ℕ} {u v : Vtx} (hu : u.length ≤ H) (hv : v.length ≤ H)
    (h : ipos H u = ipos H v) : u = v := by
  by_cases h1 : u <:+ v
  · obtain ⟨l, rfl⟩ := h1
    rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
    · rfl
    · have := ipos_side (H := H) (a := u) (b := b) (u := l'.concat b ++ u) ⟨l', by simp⟩ hv
      split_ifs at this <;> omega
  · obtain ⟨a, b, h2, h3⟩ := branch h1
    have h4 := ipos_side h2 hu
    rcases h3 with rfl | h3
    · split_ifs at h4 <;> omega
    · have h5 := ipos_side h3 hv
      cases b <;> simp at h4 h5 <;> omega

theorem rk_inj (H : ℕ) : Function.Injective (rk H) := by
  intro u v h
  unfold rk at h
  split_ifs at h with h1 h2 h2
  · have := ipos_pos h1; have := ipos_pos h2
    exact ipos_inj h1 h2 (by omega)
  · omega
  · omega
  · exact Encodable.encode_injective (by omega)

/-- If the rank of `w` lies between the ranks of the ends of the edge `c`, then `w` is the upper
end or lies below the edge. -/
theorem rk_between {H : ℕ} {c w : Vtx} (hc : IsEdge H c) (hw : w.length ≤ H)
    (h1 : min (rk H c) (rk H c.tail) ≤ rk H w) (h2 : rk H w ≤ max (rk H c) (rk H c.tail)) :
    c.tail = w ∨ c <:+ w := by
  by_contra h
  rw [not_or] at h
  have hc' : c.tail.length ≤ H := by have := hc.2; simp; omega
  have p1 := ipos_pos hc.2; have p2 := ipos_pos hc'; have p3 := ipos_pos hw
  simp only [rk, hc.2, hc', hw, ite_true] at h1 h2
  obtain ⟨a, b, h3, h4⟩ := branch h.2
  have h5 := ipos_side h3 hc.2
  have h6 : if b then ipos H w ≤ ipos H a else ipos H a ≤ ipos H w := by
    rcases h4 with rfl | h4
    · simp
    · have := ipos_side h4 hw
      cases b <;> simp at this ⊢ <;> omega
  by_cases h7 : c = b :: a
  · have h8 : w ≠ a := fun e => h.1 (by rw [h7, e]; rfl)
    have h9 : ipos H w ≠ ipos H a := fun e =>
      h8 (ipos_inj hw (by rw [h7] at hc'; simpa using hc') e)
    have h10 : c.tail = a := by rw [h7]; rfl
    rw [h10] at h1 h2 p2
    cases b <;> simp at h5 h6 <;> omega
  · have h8 := ipos_side ((edge_side hc.1 h7).1 h3) hc'
    cases b <;> simp at h5 h6 h8 <;> omega

/-! ## Frontiers -/

/-- `u` meets an edge erased by time `t` and an edge remaining at time `t`, both strictly below
`v` and at most `k` levels below. -/
def Mixed (θ : Vtx → ℕ) (t : ℕ) (v : Vtx) (k : ℕ) (u : Vtx) : Prop :=
  v <:+ u ∧ ∃ c c' : Vtx, (v <:+ c ∧ c ≠ v ∧ c.length ≤ v.length + k ∧ (c = u ∨ c.tail = u)) ∧
    (v <:+ c' ∧ c' ≠ v ∧ c'.length ≤ v.length + k ∧ (c' = u ∨ c'.tail = u)) ∧ θ c ≤ t ∧ t < θ c'

theorem suffix_of_len {g v : Vtx} {l : Vtx} (h : g = l ++ v) (hl : l ≠ []) {u : Vtx} (hu : g <:+ u) :
    v <:+ u ∧ u ≠ v := by
  subst h
  refine ⟨(List.suffix_append _ _).trans hu, fun e => ?_⟩
  have := hu.length_le
  have h2 := List.length_pos_iff.2 hl
  rw [e, List.length_append] at this; omega

theorem Mixed.mono {θ : Vtx → ℕ} {t : ℕ} {v g : Vtx} {l : Vtx} (h : g = l ++ v) (hl : l.length = 2)
    {k : ℕ} {u : Vtx} (hu : Mixed θ t g k u) : Mixed θ t v (k + 2) u := by
  have hl' : l ≠ [] := by rintro rfl; simp at hl
  have hg : g.length = v.length + 2 := by rw [h, List.length_append]; omega
  obtain ⟨h1, c, c', ⟨h2, _, h3, h4⟩, ⟨h5, _, h6, h7⟩, h8⟩ := hu
  exact ⟨(suffix_of_len h hl' h1).1, c, c',
    ⟨(suffix_of_len h hl' h2).1, (suffix_of_len h hl' h2).2, by omega, h4⟩,
    ⟨(suffix_of_len h hl' h5).1, (suffix_of_len h hl' h5).2, by omega, h7⟩, h8⟩

/-- Outside a grandchild subtree the edges are connected. -/
theorem connected {θ : Vtx → ℕ} {t : ℕ} {v g : Vtx} {k : ℕ} (hg : g.length = v.length + 2)
    (hno : ∀ u, ¬ g <:+ u → ¬ Mixed θ t v k u) : ∀ c : Vtx, v <:+ c → c ≠ v →
      c.length ≤ v.length + k → ¬ g <:+ c.tail → (θ c ≤ t ↔ θ (false :: v) ≤ t)
  | [], h, h1, _, _ => absurd (List.suffix_nil.1 h).symm h1
  | b :: p, h, h1, h2, h3 => by
      have hp : v <:+ p := (List.suffix_cons_iff.1 h).resolve_left (Ne.symm h1)
      have hno' := hno p h3
      have step : ∀ c c' : Vtx, (v <:+ c ∧ c ≠ v ∧ c.length ≤ v.length + k ∧ (c = p ∨ c.tail = p)) →
          (v <:+ c' ∧ c' ≠ v ∧ c'.length ≤ v.length + k ∧ (c' = p ∨ c'.tail = p)) →
          (θ c ≤ t ↔ θ c' ≤ t) := by
        intro c c' hc hc'
        constructor
        · intro h4; by_contra h5; exact hno' ⟨hp, c, c', hc, hc', h4, by omega⟩
        · intro h4; by_contra h5; exact hno' ⟨hp, c', c, hc', hc, h4, by omega⟩
      by_cases h4 : p = v
      · subst h4
        exact step _ _ ⟨h, h1, h2, Or.inr rfl⟩
          ⟨List.suffix_cons _ _, by simp, by simp at h2 ⊢; omega, Or.inr rfl⟩
      · have h5 : ¬ g <:+ p.tail := fun h6 => h3 (h6.trans (List.tail_suffix p))
        rw [step (b :: p) p ⟨h, h1, h2, Or.inr rfl⟩ ⟨hp, h4, by simp at h2; omega, Or.inl rfl⟩]
        exact connected hg hno p hp h4 (by simp at h2; omega) h5

theorem frontier_step {θ : Vtx → ℕ} {v : Vtx} {k n : ℕ} {l₁ l₂ l₃ : Vtx} (h1 : l₁.length = 2)
    (h2 : l₂.length = 2) (h3 : l₃.length = 2) (h12 : l₁ ≠ l₂) (h32 : l₃ ≠ l₂)
    {t₁ t₂ t₃ : ℕ} (ht : t₁ ≤ t₂) (ht' : t₂ ≤ t₃) {M₁ M₂ M₃ : Finset Vtx}
    (c1 : n + 1 ≤ M₁.card) (c2 : n + 1 ≤ M₂.card) (c3 : n + 1 ≤ M₃.card)
    (m1 : ∀ u ∈ M₁, Mixed θ t₁ (l₁ ++ v) k u) (m2 : ∀ u ∈ M₂, Mixed θ t₂ (l₂ ++ v) k u)
    (m3 : ∀ u ∈ M₃, Mixed θ t₃ (l₃ ++ v) k u) :
    ∃ t, ∃ M : Finset Vtx, n + 2 ≤ M.card ∧ ∀ u ∈ M, Mixed θ t v (k + 2) u := by
  classical
  have hu : ∃ u, ¬ (l₂ ++ v) <:+ u ∧ Mixed θ t₂ v (k + 2) u := by
    by_contra hno
    push Not at hno
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.1 (by omega : 0 < M₁.card)
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.1 (by omega : 0 < M₃.card)
    obtain ⟨-, c, -, ⟨a1, a2, a3, -⟩, -, a4, -⟩ := m1 u₁ hu₁
    obtain ⟨-, -, c', -, ⟨b1, b2, b3, -⟩, -, b4⟩ := m3 u₃ hu₃
    have key : ∀ (l : Vtx) (c : Vtx), l.length = 2 → l ≠ l₂ → l ++ v <:+ c → c ≠ l ++ v →
        c.length ≤ (l ++ v).length + k → (θ c ≤ t₂ ↔ θ (false :: v) ≤ t₂) := by
      intro l c hl hne g1 g2 g3
      have g4 := suffix_of_len rfl (by rintro rfl; simp at hl) g1
      have g0 : c ≠ [] := by
        rintro rfl; exact g2 (List.suffix_nil.1 g1).symm
      refine connected (g := l₂ ++ v) (k := k + 2) (by simp [h2]; omega) hno c g4.1 g4.2
        (by simp [hl] at g3; omega) fun g5 => hne ?_
      have g6 := (edge_side g0 g2).1 g1
      have g7 := (List.suffix_of_suffix_length_le g6 g5 (by simp [hl, h2])).eq_of_length
        (by simp [hl, h2])
      exact List.append_cancel_right g7
    have e1 := key l₁ c h1 h12 a1 a2 a3
    have e3 := key l₃ c' h3 h32 b1 b2 b3
    omega
  obtain ⟨u, hu1, hu2⟩ := hu
  refine ⟨t₂, insert u M₂, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem fun h => hu1 (m2 u h).1]; omega
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [hu2, (m2 w hw).mono rfl h2]

/-- In every order of erasure of the edges some stage has many mixed vertices. -/
theorem frontier {θ : Vtx → ℕ} {H : ℕ} (hθ : ∀ c c' : Vtx, c.length ≤ H → c'.length ≤ H →
    θ c = θ c' → c = c') : ∀ (h : ℕ) (v : Vtx), v.length + (2 * h + 1) ≤ H →
      ∃ t, ∃ M : Finset Vtx, h + 1 ≤ M.card ∧ ∀ u ∈ M, Mixed θ t v (2 * h + 1) u
  | 0, v, hv => by
      have key : ∀ b, θ (b :: v) < θ ((!b) :: v) → ∃ t, ∃ M : Finset Vtx, 0 + 1 ≤ M.card ∧
          ∀ u ∈ M, Mixed θ t v (2 * 0 + 1) u := by
        intro b hb
        refine ⟨θ (b :: v), {v}, by simp, fun u hu => ?_⟩
        rw [Finset.mem_singleton] at hu; subst hu
        exact ⟨List.suffix_rfl, b :: u, (!b) :: u,
          ⟨List.suffix_cons _ _, by simp, by simp, Or.inr rfl⟩,
          ⟨List.suffix_cons _ _, by simp, by simp, Or.inr rfl⟩, le_rfl, hb⟩
      rcases lt_trichotomy (θ (false :: v)) (θ (true :: v)) with h | h | h
      · exact key false h
      · have := hθ _ _ (by simp; omega) (by simp; omega) h
        simp at this
      · exact key true h
  | h + 1, v, hv => by
      obtain ⟨t₁, M₁, c1, m1⟩ := frontier hθ h ([false, false] ++ v) (by simp; omega)
      obtain ⟨t₂, M₂, c2, m2⟩ := frontier hθ h ([true, false] ++ v) (by simp; omega)
      obtain ⟨t₃, M₃, c3, m3⟩ := frontier hθ h ([false, true] ++ v) (by simp; omega)
      rcases le_total t₁ t₂ with h12 | h12 <;> rcases le_total t₂ t₃ with h23 | h23 <;>
        rcases le_total t₁ t₃ with h13 | h13
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h12 h23 c1 c2 c3 m1 m2 m3
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h12 h23 c1 c2 c3 m1 m2 m3
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h13 h23 c1 c3 c2 m1 m3 m2
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h13 h12 c3 c1 c2 m3 m1 m2
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h12 h13 c2 c1 c3 m2 m1 m3
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h23 h13 c2 c3 c1 m2 m3 m1
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h23 h12 c3 c2 c1 m3 m2 m1
      · exact frontier_step rfl rfl rfl (by decide) (by decide) h23 h12 c3 c2 c1 m3 m2 m1

end Et0l
