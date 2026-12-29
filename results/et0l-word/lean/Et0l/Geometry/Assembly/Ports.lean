import Et0l.Tree

/-!
# The order of the ports and the depth-first tour

The ports at a vertex have a cyclic order. At a vertex `v` the connection with the number `q` joins
the track with the sign `ε v q` of the port `q` to the other track of the next port. These joints
determine a depth-first tour: at each vertex it visits the ports forwards or backwards.
-/

namespace Et0l.Assembly

/-- the degree of a vertex of the tree of height `H ≥ 1` -/
def deg (H : ℕ) (v : Vtx) : ℕ := if v.length = H then 1 else if v = [] then 2 else 3

/-- the number of a port at its vertex; the edge to the parent comes first -/
def pos : Port → ℕ
  | (_, true) => 0
  | ([], false) => 0
  | (b :: v, false) => (if v = [] then 0 else 1) + b.toNat

/-- the port with a given number -/
def prt (v : Vtx) (i : ℕ) : Port :=
  if v = [] then (decide (i ≠ 0) :: v, false)
  else if i = 0 then (v, true) else (decide (i ≠ 1) :: v, false)

theorem deg_pos (H : ℕ) (v : Vtx) : 1 ≤ deg H v ∧ deg H v ≤ 3 := by
  unfold deg; split_ifs <;> omega

theorem pos_lt {H : ℕ} {p : Port} (hp : IsEdge H p.1) : pos p < deg H p.vtx := by
  obtain ⟨c, s⟩ := p
  obtain ⟨h1, h2⟩ := hp
  cases s
  · obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h1
    simp only [List.length_cons] at h2
    have : v.length ≠ H := by omega
    cases b <;> by_cases hv : v = [] <;> simp [pos, deg, Port.vtx, this, hv]
    · subst hv; simp at this; simp [this]
    · subst hv; simp at this; simp [this]
  · exact (deg_pos H _).1

theorem vtx_le {p : Port} (hp : IsEdge H p.1) : p.vtx.length ≤ H := by
  have := hp.2
  unfold Port.vtx
  split_ifs
  · exact this
  · simp; omega

theorem vtx_max {rank : Vtx → ℕ} (c : Vtx) (s : Bool) : rank (Port.vtx (c, s)) ≤ max (rank c) (rank c.tail) ∧
    min (rank c) (rank c.tail) ≤ rank (Port.vtx (c, s)) := by
  cases s <;> simp [Port.vtx]

theorem prt_pos {H : ℕ} {p : Port} (hp : IsEdge H p.1) : prt p.vtx (pos p) = p := by
  obtain ⟨c, s⟩ := p
  obtain ⟨h1, h2⟩ := hp
  cases s
  · obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h1
    cases b <;> by_cases hv : v = [] <;> simp [pos, prt, Port.vtx, hv]
  · simp only at h1
    simp [pos, prt, Port.vtx, h1]

theorem prt_spec {H : ℕ} {v : Vtx} (hv : v.length ≤ H) (hH : 1 ≤ H) {i : ℕ} (hi : i < deg H v) :
    IsEdge H (prt v i).1 ∧ (prt v i).vtx = v ∧ pos (prt v i) = i := by
  by_cases h : v = []
  · subst h
    have h1 : i < 2 := by
      unfold deg at hi
      simp only [List.length_nil] at hi
      rw [ite_eq_right (by omega)] at hi
      simpa using hi
    interval_cases i <;> simp [prt, IsEdge, Port.vtx, pos, hH]
  · by_cases hl : v.length = H
    · obtain rfl : i = 0 := by simp [deg, hl] at hi; exact hi
      simp [prt, h, IsEdge, Port.vtx, pos, hv]
    · have h1 : i < 3 := by simpa [deg, hl, h] using hi
      have h2 : v.length + 1 ≤ H := by omega
      interval_cases i <;> simp [prt, h, IsEdge, Port.vtx, pos, hv, h2]

theorem pos_inj {H : ℕ} {p q : Port} (hp : IsEdge H p.1) (hq : IsEdge H q.1) (h : p.vtx = q.vtx)
    (h' : pos p = pos q) : p = q := by
  rw [← prt_pos hp, ← prt_pos hq, h, h']

/-- the connection at which the track with the sign `τ` of the port `i` ends -/
def pc (d : ℕ) (e : ℕ → Bool) (i : ℕ) (τ : Bool) : ℕ := if τ = e i then i else (i + (d - 1)) % d

/-- Two tracks end in each connection. -/
theorem pc_eq {d : ℕ} {e : ℕ → Bool} {i q : ℕ} {τ : Bool} (hi : i < d) (h : pc d e i τ = q) :
    (i = q ∧ τ = e q) ∨ (i = (q + 1) % d ∧ τ = !e ((q + 1) % d)) := by
  unfold pc at h
  split_ifs at h with h1
  · subst h; exact Or.inl ⟨rfl, h1⟩
  · right
    have h2 : i = (q + 1) % d := by
      subst h
      rw [Nat.mod_add_mod, show i + (d - 1) + 1 = i + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    refine ⟨h2, ?_⟩
    rw [← h2]
    revert h1
    cases τ <;> cases e i <;> simp

theorem pc_lt {d : ℕ} {e : ℕ → Bool} {i : ℕ} {τ : Bool} (hi : i < d) : pc d e i τ < d := by
  unfold pc; split_ifs
  exacts [hi, Nat.mod_lt _ (by omega)]

/-! ## The tour -/

variable (ε : Vtx → ℕ → Bool)

/-- Whether the tour visits the ports of a vertex forwards. -/
def fwd : Vtx → Bool
  | [] => true
  | b :: v => (xor (fwd v) (ε v (pos (b :: v, false)))) == ε (b :: v) 0

/-- The sign of the track by which the tour goes down the edge. -/
def dn : Vtx → Bool
  | [] => true
  | b :: v => xor (fwd ε v) (ε v (pos (b :: v, false)))

/-- The child visited first. -/
def ord (v : Vtx) : Bool := !fwd ε v

/-- the sign of the track of a dart -/
def sg (d : Dart) : Bool := if d.2 then dn ε d.1 else !dn ε d.1

/-- the connection at the vertex of the port `(d.1, s)` in which the track of the dart ends -/
def cn (H : ℕ) (d : Dart) (s : Bool) : ℕ :=
  pc (deg H (Port.vtx (d.1, s))) (ε (Port.vtx (d.1, s))) (pos (d.1, s)) (sg ε d)

variable {ε} {H : ℕ}

theorem dn_cons (b : Bool) (v : Vtx) : dn ε (b :: v) = xor (fwd ε v) (ε v (pos (b :: v, false))) := rfl

theorem dn_eq {v : Vtx} (hv : v ≠ []) : dn ε v = (if fwd ε v then ε v 0 else !ε v 0) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [show fwd ε (b :: w) = (dn ε (b :: w) == ε (b :: w) 0) from rfl]
  cases dn ε (b :: w) <;> cases ε (b :: w) 0 <;> rfl

theorem cn_leaf {c : Vtx} (hl : c.length = H) :
    cn ε H (c, true) true = cn ε H (c, false) true := by
  simp [cn, Port.vtx, deg, hl, pc, pos]

theorem cn_enter {v : Vtx} (hv : v ≠ []) (hl : v.length < H) :
    cn ε H (v, true) true = cn ε H (ord ε v :: v, true) false := by
  simp only [cn, Port.vtx, sg, dn_cons, ite_true, List.tail_cons, deg, hl.ne, hv, ite_false, ord,
    dn_eq hv]
  cases h : fwd ε v <;> cases h0 : ε v 0 <;> cases h1 : ε v 1 <;> cases h2 : ε v 2 <;>
    simp [pc, pos, hv, hl.ne, h0, h1, h2]

theorem cn_turn {v : Vtx} (hl : v.length < H) :
    cn ε H (ord ε v :: v, false) false = cn ε H ((!ord ε v) :: v, true) false := by
  by_cases hv : v = []
  · subst hv
    have h : (0 : ℕ) ≠ H := by simpa using hl.ne
    simp only [cn, Port.vtx, sg, dn_cons, deg, ord, fwd, List.tail_cons]
    cases h1 : ε [] 0 <;> cases h2 : ε [] 1 <;> simp [pc, pos, h, h1, h2]
  · simp only [cn, Port.vtx, sg, dn_cons, List.tail_cons, deg, ord]
    cases h : fwd ε v <;> cases h1 : ε v 1 <;> cases h2 : ε v 2 <;>
      simp [pc, pos, hv, hl.ne, h1, h2]

theorem cn_leave {v : Vtx} (hv : v ≠ []) (hl : v.length < H) :
    cn ε H ((!ord ε v) :: v, false) false = cn ε H (v, false) true := by
  simp only [cn, Port.vtx, sg, dn_cons, ite_true, List.tail_cons, deg, hl.ne, hv, ite_false, ord,
    dn_eq hv]
  cases h : fwd ε v <;> cases h0 : ε v 0 <;> cases h1 : ε v 1 <;> cases h2 : ε v 2 <;>
    simp [pc, pos, hv, hl.ne, h0, h1, h2]

theorem cn_root (hH : 1 ≤ H) :
    cn ε H ([!ord ε []], false) false = cn ε H ([ord ε []], true) false := by
  have h : (0 : ℕ) ≠ H := by omega
  simp only [cn, Port.vtx, sg, dn_cons, deg, ord, fwd, List.tail_cons]
  cases h1 : ε [] 0 <;> cases h2 : ε [] 1 <;> simp [pc, pos, h, h1, h2]

/-! ## Consecutive slots -/

theorem leave_consecutive {o : Vtx → Bool} {v : Vtx} (hv : v ≠ []) (hl : v.length < H) :
    ∃ i, i + 1 < nn o H ∧ dt o H i = ((!o v) :: v, false) ∧ dt o H (i + 1) = (v, false) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨j, hj⟩ : ∃ j, H = w.length + 1 + (j + 1) := ⟨H - w.length - 2, by simp at hl; omega⟩
  have := dfs_infix (o := o) (b := b) (j := j + 1) (k := H) (v := []) (l := w) hj.symm
  simp only [List.append_nil] at this
  refine infix_index (List.IsInfix.trans ?_ this)
  exact ⟨(b :: w, true) :: (o (b :: w) :: b :: w, true) :: dfs o j (o (b :: w) :: b :: w) ++
    (o (b :: w) :: b :: w, false) :: ((!o (b :: w)) :: b :: w, true) ::
      dfs o j ((!o (b :: w)) :: b :: w), [], by rw [dfs_succ]; simp⟩

theorem ends (o : Vtx → Bool) (hH : 1 ≤ H) : 1 < nn o H ∧ dt o H 0 = ([o []], true) ∧
    dt o H (nn o H - 1) = ([!o []], false) := by
  obtain ⟨j, rfl⟩ : ∃ j, H = j + 1 := ⟨H - 1, by omega⟩
  unfold nn dt
  rw [dfs_succ]
  refine ⟨by simp, by simp, ?_⟩
  have last : ∀ (l : List Dart) x d, (l ++ [x]).getD ((l ++ [x]).length - 1) d = x := by simp
  rw [← List.append_assoc, last]

/-- the slot after `i` in the cyclic order -/
def nxt (N i : ℕ) : ℕ := if i + 1 = N then 0 else i + 1

/-- Consecutive slots end and begin in the same connection. -/
theorem cn_nxt (hH : 1 ≤ H) {i : ℕ} (hi : i < nn (ord ε) H) :
    nxt (nn (ord ε) H) i < nn (ord ε) H ∧
    (dt (ord ε) H i).tgt = (dt (ord ε) H (nxt (nn (ord ε) H) i)).src ∧
    cn ε H (dt (ord ε) H i) (dt (ord ε) H i).2 =
      cn ε H (dt (ord ε) H (nxt (nn (ord ε) H) i)) (!(dt (ord ε) H (nxt (nn (ord ε) H) i)).2) := by
  have hE := dt_edge hi
  -- it suffices to know the successor of the dart
  have key : ∀ {a b : Dart}, dt (ord ε) H i = a →
      (∃ j, j + 1 < nn (ord ε) H ∧ dt (ord ε) H j = a ∧ dt (ord ε) H (j + 1) = b) →
      a.tgt = b.src → cn ε H a a.2 = cn ε H b (!b.2) →
      nxt (nn (ord ε) H) i < nn (ord ε) H ∧
      (dt (ord ε) H i).tgt = (dt (ord ε) H (nxt (nn (ord ε) H) i)).src ∧
      cn ε H (dt (ord ε) H i) (dt (ord ε) H i).2 =
        cn ε H (dt (ord ε) H (nxt (nn (ord ε) H) i)) (!(dt (ord ε) H (nxt (nn (ord ε) H) i)).2) := by
    rintro a b ha ⟨j, hj, h1, h2⟩ h3 h4
    obtain rfl : j = i := dt_inj (by omega) hi (h1.trans ha.symm)
    rw [nxt, ite_eq_right hj.ne, h1, h2]
    exact ⟨hj, h3, h4⟩
  obtain ⟨c, d, e⟩ : ∃ c d, dt (ord ε) H i = (c, d) := ⟨_, _, rfl⟩
  rw [e] at hE
  obtain ⟨h1, h2⟩ := hE
  simp only at h1 h2
  cases d
  · obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h1
    have hl : v.length < H := by simp at h2; omega
    rcases Bool.eq_or_eq_not b (ord ε v) with rfl | rfl
    · exact key e (turn_consecutive hl) rfl (cn_turn hl)
    · by_cases hv : v = []
      · subst hv
        obtain ⟨h3, h4, h5⟩ := ends (ord ε) hH
        obtain rfl : i = nn (ord ε) H - 1 := dt_inj hi (by omega) (e.trans h5.symm)
        rw [nxt, ite_eq_left (by omega), h4, h5]
        exact ⟨by omega, rfl, cn_root hH⟩
      · exact key e (leave_consecutive hv hl) rfl (cn_leave hv hl)
  · rcases h2.eq_or_lt with hl | hl
    · exact key e (leaf_consecutive h1 hl) rfl (cn_leaf hl)
    · exact key e (enter_consecutive h1 hl) rfl (cn_enter h1 hl)

theorem exists_prev (hH : 1 ≤ H) {o : Vtx → Bool} {i : ℕ} (hi : i < nn o H) :
    ∃ j < nn o H, nxt (nn o H) j = i := by
  have := (ends o hH).1
  by_cases h : i = 0
  · exact ⟨nn o H - 1, by omega, by rw [nxt, ite_eq_left (by omega), h]⟩
  · exact ⟨i - 1, by omega, by rw [nxt, ite_eq_right (by omega)]; omega⟩

theorem src_tgt {d : Dart} : d.src = Port.vtx (d.1, !d.2) ∧ d.tgt = Port.vtx (d.1, d.2) := by
  obtain ⟨c, s⟩ := d
  cases s <;> simp [Dart.src, Dart.tgt, Port.vtx]

/-- Two slots that end in the same connection at `v` follow each other there. -/
theorem follows (hH : 1 ≤ H) {i i' : ℕ} (hi : i < nn (ord ε) H) (hi' : i' < nn (ord ε) H)
    (hne : i ≠ i') {s s' : Bool}
    (hv : Port.vtx ((dt (ord ε) H i).1, s) = Port.vtx ((dt (ord ε) H i').1, s'))
    (h : cn ε H (dt (ord ε) H i) s = cn ε H (dt (ord ε) H i') s') :
    ((dt (ord ε) H i).tgt = Port.vtx ((dt (ord ε) H i).1, s) ∧
      (dt (ord ε) H i').src = Port.vtx ((dt (ord ε) H i).1, s) ∧ i' = nxt (nn (ord ε) H) i) ∨
    ((dt (ord ε) H i').tgt = Port.vtx ((dt (ord ε) H i).1, s) ∧
      (dt (ord ε) H i).src = Port.vtx ((dt (ord ε) H i).1, s) ∧ i = nxt (nn (ord ε) H) i') := by
  -- three slots cannot end in the same connection
  have three : ∀ {j₁ j₂ j₃ : ℕ} {s₁ s₂ s₃ : Bool}, j₁ < nn (ord ε) H → j₂ < nn (ord ε) H →
      j₃ < nn (ord ε) H →
      Port.vtx ((dt (ord ε) H j₂).1, s₂) = Port.vtx ((dt (ord ε) H j₁).1, s₁) →
      Port.vtx ((dt (ord ε) H j₃).1, s₃) = Port.vtx ((dt (ord ε) H j₁).1, s₁) →
      cn ε H (dt (ord ε) H j₂) s₂ = cn ε H (dt (ord ε) H j₁) s₁ →
      cn ε H (dt (ord ε) H j₃) s₃ = cn ε H (dt (ord ε) H j₁) s₁ →
      j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃ := by
    intro j₁ j₂ j₃ s₁ s₂ s₃ h1 h2 h3 v2 v3 c2 c3
    have same : ∀ {j j' : ℕ} {s s' : Bool}, j < nn (ord ε) H → j' < nn (ord ε) H →
        Port.vtx ((dt (ord ε) H j).1, s) = Port.vtx ((dt (ord ε) H j').1, s') →
        pos ((dt (ord ε) H j).1, s) = pos ((dt (ord ε) H j').1, s') →
        sg ε (dt (ord ε) H j) = sg ε (dt (ord ε) H j') → j = j' := by
      intro j j' s s' hj hj' a1 a2 a3
      have a4 := pos_inj (p := ((dt (ord ε) H j).1, s)) (q := ((dt (ord ε) H j').1, s'))
        (dt_edge hj) (dt_edge hj') a1 a2
      have a5 : (dt (ord ε) H j).1 = (dt (ord ε) H j').1 := (Prod.ext_iff.1 a4).1
      refine dt_inj hj hj' (Prod.ext a5 ?_)
      unfold sg at a3
      rw [a5] at a3
      revert a3
      cases (dt (ord ε) H j).2 <;> cases (dt (ord ε) H j').2 <;>
        cases dn ε (dt (ord ε) H j').1 <;> simp
    have e1 := pc_eq (pos_lt (p := ((dt (ord ε) H j₁).1, s₁)) (dt_edge h1)) (rfl : _ = cn ε H _ s₁)
    have l2 := pos_lt (p := ((dt (ord ε) H j₂).1, s₂)) (dt_edge h2)
    have l3 := pos_lt (p := ((dt (ord ε) H j₃).1, s₃)) (dt_edge h3)
    unfold cn at c2 c3
    rw [v2] at c2 l2
    rw [v3] at c3 l3
    have e2 := pc_eq l2 c2
    have e3 := pc_eq l3 c3
    rcases e1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases e2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact Or.inl (same h1 h2 v2.symm (a1.trans a2.symm) (b1.trans b2.symm))
    · rcases e3 with ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact Or.inr (Or.inl (same h1 h3 v3.symm (a1.trans a3.symm) (b1.trans b3.symm)))
      · exact Or.inr (Or.inr (same h2 h3 (v2.trans v3.symm) (a2.trans a3.symm) (b2.trans b3.symm)))
    · rcases e3 with ⟨a3, b3⟩ | ⟨a3, b3⟩
      · exact Or.inr (Or.inr (same h2 h3 (v2.trans v3.symm) (a2.trans a3.symm) (b2.trans b3.symm)))
      · exact Or.inr (Or.inl (same h1 h3 v3.symm (a1.trans a3.symm) (b1.trans b3.symm)))
    · exact Or.inl (same h1 h2 v2.symm (a1.trans a2.symm) (b1.trans b2.symm))
  have loop : ∀ j < nn (ord ε) H, (dt (ord ε) H j).tgt ≠ (dt (ord ε) H j).src := by
    intro j hj h1
    have h2 := (dt_edge hj).1
    obtain ⟨b, v, h3⟩ := List.exists_cons_of_ne_nil h2
    revert h1
    unfold Dart.src Dart.tgt
    rw [h3]
    cases (dt (ord ε) H j).2 <;> simp
  by_cases hs : s = (dt (ord ε) H i).2
  · -- the slot `i` ends at `v`
    obtain ⟨g1, g2, g3⟩ := cn_nxt hH hi
    left
    subst hs
    rw [src_tgt.2, src_tgt.1] at g2
    rcases three hi hi' g1 hv.symm g2.symm h.symm g3.symm with e | e | e
    · exact absurd e hne
    · refine absurd ?_ (loop i hi)
      rw [src_tgt.2, src_tgt.1, g2, ← e]
    · rw [e]
      exact ⟨src_tgt.2, src_tgt.1.trans g2.symm, rfl⟩
  · have hs' : s = !(dt (ord ε) H i).2 := by
      revert hs; cases s <;> cases (dt (ord ε) H i).2 <;> simp
    subst hs'
    obtain ⟨j, hj, e0⟩ := exists_prev (o := ord ε) hH hi
    obtain ⟨g1, g2, g3⟩ := cn_nxt hH hj
    rw [e0] at g2 g3
    right
    rw [src_tgt.2, src_tgt.1] at g2
    rcases three hi hi' hj hv.symm g2 h.symm g3 with e | e | e
    · exact absurd e hne
    · subst e
      refine absurd ?_ (loop _ hi)
      rw [src_tgt.2, src_tgt.1, g2]
    · subst e
      exact ⟨src_tgt.2.trans g2, src_tgt.1, e0.symm⟩

end Et0l.Assembly
