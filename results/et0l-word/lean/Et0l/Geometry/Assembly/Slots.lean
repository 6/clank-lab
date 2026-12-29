import Et0l.Geometry.Assembly.Joints

/-!
# The slots of a tour

`Pieces` holds the connections `Ψ` at all vertices and the tracks `Z` of all edges for one choice of
words. A slot goes from a corner in one connection along a track to a corner in another one.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {H P : ℕ} {rank : Vtx → ℕ}

/-- The connection in which the track with the sign `τ` of the port `p` ends. -/
def At (H : ℕ) (e : Vtx → ℕ → Bool) (Ψ : Vtx → ℕ → Set G) (p : Port) (τ : Bool) : Set G :=
  Ψ p.vtx (pc (deg H p.vtx) (e p.vtx) (pos p) τ)

/-- A track with the two connections at its ends. -/
def Sl (H : ℕ) (e : Vtx → ℕ → Bool) (Ψ : Vtx → ℕ → Set G) (Z : Vtx → Bool → Set G) (c : Vtx)
    (τ : Bool) : Set G := At H e Ψ (c, false) τ ∪ Z c τ ∪ At H e Ψ (c, true) τ

/-- The connections and tracks for one choice of words. The local properties hold in balls of
radius `t` and `t₁`. -/
structure Pieces (F : Et0l.Families φ H P rank) (n : ℕ) (x : Port → Fin (n ^ P)) (t t₁ : ℕ)
    (Q : Vtx → ℕ) (e : Vtx → ℕ → Bool) (Ψ : Vtx → ℕ → Set G) (Z : Vtx → Bool → Set G)
    (A : Port → Bool → G) : Prop where
  t_le : t ≤ t₁
  t₁_ge : ∀ v : Vtx, v.length ≤ H → Q v + F.T (rank v) ≤ t₁
  Q_le : ∀ v : Vtx, v.length ≤ H → 2 * Q v ≤ F.R (rank v)
  a_le : ∀ p : Port, IsEdge H p.1 → wlen φ (F.a p) ≤ Q p.vtx
  far : ∀ p : Port, IsEdge H p.1 → t₁ + Q (Port.vtx (p.1, !p.2)) + Q p.vtx + 2 ≤
    dst φ (F.origin n x p.vtx) (F.origin n x (Port.vtx (p.1, !p.2)))
  mem : ∀ p : Port, IsEdge H p.1 → ∀ τ, A p τ ∈ At H e Ψ p τ
  link : ∀ c, IsEdge H c → ∀ τ, Link (cay φ) (Z c τ) (A (c, false) τ) (A (c, true) τ)
  ball : ∀ v : Vtx, v.length ≤ H → ∀ q, ∀ g ∈ Ψ v q, dst φ (F.origin n x v) g ≤ Q v
  conn : ∀ v : Vtx, v.length ≤ H → ∀ q, ∀ g ∈ Ψ v q, ∀ h ∈ Ψ v q, Link (cay φ) (Ψ v q) g h
  tube : ∀ c, IsEdge H c → ∀ τ, ∀ g ∈ Z c τ, ∃ s, ∃ m ≤ n,
    dst φ (F.half n x (c, s) m 1) g ≤ F.R (max (rank c) (rank c.tail))
  tube_near : ∀ p : Port, IsEdge H p.1 → ∀ τ, ∀ g ∈ Z p.1 τ, dst φ (F.origin n x p.vtx) g ≤ t →
    ∃ m ≤ n, dst φ (F.half n x p m 1) g ≤ F.R (rank p.vtx)
  apart : ∀ p : Port, IsEdge H p.1 → ∀ p' : Port, IsEdge H p'.1 → p.vtx = p'.vtx → ∀ τ τ',
    pc (deg H p.vtx) (e p.vtx) (pos p) τ ≠ pc (deg H p'.vtx) (e p'.vtx) (pos p') τ' →
    ∀ g ∈ At H e Ψ p τ ∪ Z p.1 τ, ∀ h ∈ At H e Ψ p' τ' ∪ Z p'.1 τ',
      dst φ (F.origin n x p.vtx) g ≤ t₁ → dst φ (F.origin n x p.vtx) h ≤ t₁ →
      F.T (rank p.vtx) < dst φ g h
  thick : ∀ c, IsEdge H c → c.length ≠ H → ∀ τ, ∀ g ∈ Z c τ, ∀ h ∈ Z c (!τ),
    F.T (min (rank c) (rank c.tail)) < dst φ g h

variable {F : Et0l.Families φ H P rank} {n : ℕ} {x : Port → Fin (n ^ P)} {t t₁ : ℕ}
  {Q : Vtx → ℕ} {e : Vtx → ℕ → Bool} {Ψ : Vtx → ℕ → Set G} {Z : Vtx → Bool → Set G}
  {A : Port → Bool → G}

omit [Group G] in
theorem Sl_sub (c : Vtx) (τ s : Bool) :
    Sl H e Ψ Z c τ = At H e Ψ (c, s) τ ∪ Z c τ ∪ At H e Ψ (c, !s) τ := by
  cases s
  · rfl
  · unfold Sl; ext g; simp only [Set.mem_union, Bool.not_true]; tauto

/-- Near one end a slot consists of the connection at this end and the track. -/
theorem Pieces.near_end (hφ : IsSymmGen φ) (h : Pieces F n x t t₁ Q e Ψ Z A) {p : Port}
    (hp : IsEdge H p.1) {τ : Bool} {g : G} (hg : g ∈ Sl H e Ψ Z p.1 τ)
    (hg' : dst φ (F.origin n x p.vtx) g ≤ t₁) : g ∈ At H e Ψ p τ ∪ Z p.1 τ := by
  rw [Sl_sub p.1 τ p.2] at hg
  rcases hg with hg | hg
  · exact hg
  · have h1 := h.far p hp
    have h2 := h.ball _ (vtx_le (p := (p.1, !p.2)) hp) _ g hg
    have h3 := dst_tri hφ (F.origin n x p.vtx) g (F.origin n x (Port.vtx (p.1, !p.2)))
    rw [dst_comm hφ g] at h3
    omega

/-- A link as a word. -/
theorem word_of_link (hφ : IsSymmGen φ) {S : Set G} {g h : G} (L : Link (cay φ) S g h) :
    ∃ w : List (Fin k), g * eval φ w = h ∧ ∀ m, g * eval φ (w.take m) ∈ S := by
  obtain ⟨w, hw⟩ := L
  induction w with
  | nil => exact ⟨[], by simp [eval], fun m => by simpa [eval] using hw⟩
  | @cons a b c h' w ih =>
    obtain ⟨l, h1, h2⟩ := ih fun y hy => hw y (by simp [hy])
    obtain ⟨h3, h4⟩ := (cay_adj hφ).1 h'
    obtain ⟨l', h5, h6⟩ := wlen_spec hφ (a⁻¹ * b)
    have h7 : l'.length ≤ 1 := by rw [h5]; exact h4
    rcases l' with _ | ⟨r, _ | ⟨r', l'⟩⟩
    · exact absurd (inv_mul_eq_one.1 (by simpa [eval] using h6.symm)) h3
    · have h8 : a * φ r = b := by
        have : φ r = a⁻¹ * b := by simpa [eval] using h6
        rw [this, mul_inv_cancel_left]
      have h9 : ∀ l, a * eval φ (r :: l) = b * eval φ l := fun l => by
        rw [← h8]; simp [eval, mul_assoc]
      refine ⟨r :: l, by rw [h9, h1], fun m => ?_⟩
      cases m with
      | zero => simpa [eval] using hw a (by simp)
      | succ m => rw [List.take_succ_cons, h9]; exact h2 m
    · simp at h7

/-- A point in a chosen connection. -/
noncomputable def corner (Ψ : Vtx → ℕ → Set G) (v : Vtx) (q : ℕ) : G := by
  classical exact if h : (Ψ v q).Nonempty then h.some else 1

theorem corner_mem {v : Vtx} {q : ℕ} (h : (Ψ v q).Nonempty) : corner Ψ v q ∈ Ψ v q := by
  unfold corner; rw [dite_eq_left h]; exact h.some_mem

/-- The word of a slot. -/
theorem Pieces.exists_word (hφ : IsSymmGen φ) (hk : Nonempty (Fin k))
    (h : Pieces F n x t t₁ Q e Ψ Z A) (d : Dart) : ∃ w : List (Fin k), 2 ≤ w.length ∧
      (IsEdge H d.1 →
        corner Ψ d.src (cn e H d (!d.2)) * eval φ w = corner Ψ d.tgt (cn e H d d.2) ∧
        ∀ m, corner Ψ d.src (cn e H d (!d.2)) * eval φ (w.take m) ∈ Sl H e Ψ Z d.1 (sg e d)) := by
  by_cases hd : IsEdge H d.1
  swap
  · obtain ⟨a⟩ := hk
    exact ⟨[a, a], le_rfl, fun h1 => absurd h1 hd⟩
  set τ := sg e d
  have at_ : ∀ s, At H e Ψ (d.1, s) τ = Ψ (Port.vtx (d.1, s)) (cn e H d s) := fun s => rfl
  have cor : ∀ s, corner Ψ (Port.vtx (d.1, s)) (cn e H d s) ∈ At H e Ψ (d.1, s) τ := fun s =>
    corner_mem ⟨_, h.mem (d.1, s) hd τ⟩
  have L : ∀ s, Link (cay φ) (Sl H e Ψ Z d.1 τ) (corner Ψ (Port.vtx (d.1, s)) (cn e H d s))
      (A (d.1, s) τ) := fun s => by
    refine (h.conn _ (vtx_le (p := (d.1, s)) hd) _ _ (cor s) _ (h.mem (d.1, s) hd τ)).mono ?_
    rw [Sl_sub d.1 τ s]
    exact fun y hy => Or.inl (Or.inl hy)
  have L2 : ∀ s, Link (cay φ) (Sl H e Ψ Z d.1 τ) (A (d.1, !s) τ) (A (d.1, s) τ) := fun s => by
    have h1 : Link (cay φ) (Sl H e Ψ Z d.1 τ) (A (d.1, false) τ) (A (d.1, true) τ) :=
      (h.link d.1 hd τ).mono fun y hy => Or.inl (Or.inr hy)
    cases s
    exacts [h1.symm, h1]
  obtain ⟨w, h1, h2⟩ := word_of_link hφ (((L (!d.2)).trans (L2 d.2)).trans (L d.2).symm)
  rw [src_tgt.1, src_tgt.2]
  refine ⟨w, ?_, fun _ => ⟨h1, h2⟩⟩
  have h3 := h.far (d.1, d.2) hd
  have h4 := h.ball _ (vtx_le (p := (d.1, d.2)) hd) _ _ (cor d.2)
  have h5 := h.ball _ (vtx_le (p := (d.1, !d.2)) hd) _ _ (cor (!d.2))
  have h6 : dst φ (corner Ψ (Port.vtx (d.1, !d.2)) (cn e H d (!d.2)))
      (corner Ψ (Port.vtx (d.1, d.2)) (cn e H d d.2)) ≤ w.length := by
    rw [← h1]; unfold dst; rw [inv_mul_cancel_left]; exact wlen_le_of_eval w
  have h7 := dst_tri hφ (F.origin n x (Port.vtx (d.1, d.2)))
    (corner Ψ (Port.vtx (d.1, d.2)) (cn e H d d.2)) (F.origin n x (Port.vtx (d.1, !d.2)))
  have h8 := dst_tri hφ (corner Ψ (Port.vtx (d.1, d.2)) (cn e H d d.2))
    (corner Ψ (Port.vtx (d.1, !d.2)) (cn e H d (!d.2))) (F.origin n x (Port.vtx (d.1, !d.2)))
  have h9 := dst_comm hφ (corner Ψ (Port.vtx (d.1, d.2)) (cn e H d d.2))
    (corner Ψ (Port.vtx (d.1, !d.2)) (cn e H d (!d.2)))
  have h10 := dst_comm hφ (corner Ψ (Port.vtx (d.1, !d.2)) (cn e H d (!d.2)))
    (F.origin n x (Port.vtx (d.1, !d.2)))
  simp only at h3
  omega

/-- The tour. -/
theorem Pieces.tour (hφ : IsSymmGen φ) (hk : Nonempty (Fin k)) (hH : 1 ≤ H)
    (h : Pieces F n x t t₁ Q e Ψ Z A) : ∃ τ : Tour F n x, τ.Good t := by
  choose w hw2 hw using h.exists_word hφ hk
  set o := ord e
  let sl : ℕ → List (Fin k) := fun i => w (dt o H i)
  let beg : ℕ → G := fun i => corner Ψ (dt o H i).src (cn e H (dt o H i) (!(dt o H i).2))
  let st : ℕ → G := fun i => beg 0 * eval φ ((List.range i).flatMap sl)
  have st_succ : ∀ i, st (i + 1) = st i * eval φ (sl i) := fun i => by
    simp only [st, List.range_succ, List.flatMap_append]
    simp [eval, mul_assoc]
  have hN := (ends o hH).1
  have st_eq : ∀ i, i < nn o H → st i = beg i := by
    intro i
    induction i with
    | zero => intro _; simp [st, eval]
    | succ i ih =>
      intro hi
      obtain ⟨-, h2, h3⟩ := cn_nxt (ε := e) hH (show i < nn (ord e) H from Nat.lt_of_succ_lt hi)
      rw [nxt, ite_eq_right (by change i + 1 ≠ nn o H; omega)] at h2 h3
      rw [st_succ, ih (by omega), (hw _ (dt_edge (by omega))).1, h2, h3]
  have closed : st (nn o H) = st 0 := by
    obtain ⟨-, h2, h3⟩ := cn_nxt (ε := e) hH (show nn o H - 1 < nn (ord e) H by
      change nn o H - 1 < nn o H; omega)
    rw [nxt, ite_eq_left (by change nn o H - 1 + 1 = nn o H; omega)] at h2 h3
    have h4 : nn o H = nn o H - 1 + 1 := by omega
    rw [h4, st_succ, st_eq _ (by omega), st_eq 0 (by omega), (hw _ (dt_edge (by omega))).1, h2, h3]
  let τ : Tour F n x := ⟨o, sl, st, st_succ, fun i => hw2 _, closed⟩
  have dart : ∀ i, τ.dart i = dt o H i := fun i => rfl
  have hE : ∀ i < τ.N, IsEdge H (dt o H i).1 := fun i hi => dt_edge hi
  have pt : ∀ i < τ.N, ∀ m, τ.pt i m ∈ Sl H e Ψ Z (dt o H i).1 (sg e (dt o H i)) := fun i hi m => by
    change st i * eval φ ((sl i).take m) ∈ _
    rw [st_eq i hi]
    exact (hw _ (hE i hi)).2 m
  -- a point of a connection as a point of a half
  have asHalf : ∀ p : Port, IsEdge H p.1 → ∀ g, dst φ (F.origin n x p.vtx) g ≤ Q p.vtx →
      ∃ m ≤ n, ∃ b, wlen φ b ≤ F.R (rank p.vtx) ∧ g = F.half n x p m b := by
    intro p hp g hg
    refine ⟨0, Nat.zero_le _, (F.a p)⁻¹ * ((F.origin n x p.vtx)⁻¹ * g), ?_, ?_⟩
    · have h1 := wlen_mul hφ (F.a p)⁻¹ ((F.origin n x p.vtx)⁻¹ * g)
      rw [wlen_inv hφ] at h1
      have h2 := h.a_le p hp
      have h3 := h.Q_le _ (vtx_le hp)
      have h4 : wlen φ ((F.origin n x p.vtx)⁻¹ * g) ≤ Q p.vtx := hg
      omega
    · unfold Et0l.Families.half; rw [F.U_zero]; group
  have asHalf' : ∀ p : Port, ∀ m g r, dst φ (F.half n x p m 1) g ≤ r →
      ∃ b, wlen φ b ≤ r ∧ g = F.half n x p m b := fun p m g r hg =>
    ⟨_, hg, by unfold Et0l.Families.half; group⟩
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · -- the corners
    intro i hi
    rw [dart]
    have hc : beg i ∈ Ψ (dt o H i).src (cn e H (dt o H i) (!(dt o H i).2)) := by
      have := h.mem ((dt o H i).1, !(dt o H i).2) (hE i hi) (sg e (dt o H i))
      change corner Ψ _ _ ∈ _
      rw [src_tgt.1]
      exact corner_mem ⟨_, this⟩
    have hl : (dt o H i).src.length ≤ H := by
      rw [src_tgt.1]; exact vtx_le (p := ((dt o H i).1, !(dt o H i).2)) (hE i hi)
    refine ⟨(F.origin n x (dt o H i).src)⁻¹ * beg i, ?_, ?_⟩
    · have h1 : wlen φ ((F.origin n x (dt o H i).src)⁻¹ * beg i) ≤ Q _ := h.ball _ hl _ _ hc
      have := h.Q_le _ hl
      omega
    · change st i = _
      rw [st_eq i hi, mul_inv_cancel_left]
  · intro i hi m
    rw [dart]
    have key : ∀ s, τ.pt i m ∈ At H e Ψ ((dt o H i).1, s) (sg e (dt o H i)) → ∃ s : Bool, ∃ m' ≤ n,
        ∃ b, wlen φ b ≤ F.R (max (rank (dt o H i).1) (rank (dt o H i).1.tail)) ∧
        τ.pt i m = F.half n x ((dt o H i).1, s) m' b := fun s hs => by
      obtain ⟨m', h1, b, h2, h3⟩ := asHalf ((dt o H i).1, s) (hE i hi) _
        (h.ball _ (vtx_le (p := ((dt o H i).1, s)) (hE i hi)) _ _ hs)
      exact ⟨s, m', h1, b, h2.trans (F.R_mono (vtx_max _ s).1), h3⟩
    rcases pt i hi m with (h1 | h1) | h1
    · exact key _ h1
    · obtain ⟨s, m', h2, h3⟩ := h.tube _ (hE i hi) _ _ h1
      obtain ⟨b, h4, h5⟩ := asHalf' _ _ _ _ h3
      exact ⟨s, m', h2, b, h4, h5⟩
    · exact key _ h1
  · intro i hi m s hs
    rw [dart] at hs ⊢
    rcases h.near_end hφ (p := ((dt o H i).1, s)) (hE i hi) (pt i hi m) (le_trans hs h.t_le)
      with h1 | h1
    · exact asHalf ((dt o H i).1, s) (hE i hi) _ (h.ball _ (vtx_le (p := ((dt o H i).1, s)) (hE i hi)) _ _ h1)
    · obtain ⟨m', h2, h3⟩ := h.tube_near ((dt o H i).1, s) (hE i hi) _ _ h1 hs
      obtain ⟨b, h4, h5⟩ := asHalf' _ _ _ _ h3
      exact ⟨m', h2, b, h4, h5⟩
  · intro i hi i' hi' hne v hv hv' hF hF' m m' hm hm'
    rw [dart] at hv hv'
    have side : ∀ d : Dart, (d.src = v ∨ d.tgt = v) → ∃ s, Port.vtx (d.1, s) = v := by
      rintro d (h1 | h1)
      · exact ⟨_, src_tgt.1.symm.trans h1⟩
      · exact ⟨_, src_tgt.2.symm.trans h1⟩
    obtain ⟨s, rfl⟩ := side _ hv
    obtain ⟨s', h1⟩ := side _ hv'
    have flw : ∀ {j j'}, (dt o H j).tgt = Port.vtx ((dt o H i).1, s) →
        (dt o H j').src = Port.vtx ((dt o H i).1, s) → j' = nxt (nn (ord e) H) j →
        τ.Follows (Port.vtx ((dt o H i).1, s)) j j' := by
      intro j j' h2 h3 h4
      refine ⟨h2, h3, ?_⟩
      unfold nxt at h4
      split_ifs at h4 with h5
      · exact Or.inr ⟨h5, h4⟩
      · exact Or.inl h4
    refine h.apart ((dt o H i).1, s) (hE i hi) ((dt o H i').1, s') (hE i' hi') h1.symm _ _ ?_
      _ (h.near_end hφ (p := ((dt o H i).1, s)) (hE i hi) (pt i hi m) (le_trans hm h.t_le))
      _ (h.near_end hφ (p := ((dt o H i').1, s')) (hE i' hi') (pt i' hi' m') ?_)
      (le_trans hm h.t_le) (le_trans hm' h.t_le)
    · intro h2
      rcases follows (ε := e) hH hi hi' hne h1.symm h2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · exact hF (flw a1 a2 a3)
      · exact hF' (flw a1 a2 a3)
    · rw [h1]; exact le_trans hm' h.t_le
  · intro i hi i' hi' hne hc hl m m'
    rw [dart, dart] at hc
    rw [dart] at hl ⊢
    have h1 := pt i hi m
    have h2 := pt i' hi' m'
    have hsg : sg e (dt o H i') = !sg e (dt o H i) := by
      have : (dt o H i').2 ≠ (dt o H i).2 := fun h3 => hne (dt_inj hi hi' (Prod.ext hc h3.symm))
      unfold sg
      rw [← hc]
      revert this
      cases (dt o H i').2 <;> cases (dt o H i).2 <;> simp
    rw [← hc, hsg] at h2
    have hc' := hE i hi
    generalize (dt o H i).1 = c at h1 h2 hl hc' ⊢
    generalize sg e (dt o H i) = θ at h1 h2 ⊢
    -- a slot point in a connection
    have key : ∀ s θ g g', g ∈ At H e Ψ (c, s) θ → g' ∈ Sl H e Ψ Z c (!θ) →
        F.T (min (rank c) (rank c.tail)) < dst φ g g' := by
      intro s θ g g' h3 h4
      by_contra h5
      have h6 := h.ball _ (vtx_le (p := (c, s)) hc') _ _ h3
      have h7 := h.t₁_ge _ (vtx_le (p := (c, s)) hc')
      have h8 := F.T_mono.monotone (vtx_max (rank := rank) c s).2
      have h9 := dst_tri hφ (F.origin n x (Port.vtx (c, s))) g g'
      have h10 := h.near_end hφ (p := (c, s)) hc' h4 (by omega)
      have h11 := h.apart (c, s) hc' (c, s) hc' rfl θ (!θ) ?_ g (Or.inl h3) g' h10 (by omega)
        (by omega)
      · omega
      · have hdeg : 2 ≤ deg H (Port.vtx (c, s)) := by
          have h12 : (Port.vtx (c, s)).length ≠ H := by
            obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hc'.1
            have := hc'.2
            cases s
            · simp [Port.vtx] at this ⊢; omega
            · simpa [Port.vtx] using hl
          unfold deg
          rw [ite_eq_right h12]
          split_ifs <;> omega
        have hpos := pos_lt (p := (c, s)) hc'
        have cyc : (pos (c, s) + (deg H (Port.vtx (c, s)) - 1)) % deg H (Port.vtx (c, s)) ≠
            pos (c, s) := by
          generalize deg H (Port.vtx (c, s)) = d at hdeg hpos ⊢
          generalize pos (c, s) = q at hpos ⊢
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show q + (d - 1) = q - 1 + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
        unfold pc
        generalize e (Port.vtx (c, s)) (pos (c, s)) = b
        cases θ <;> cases b <;> simp [cyc, cyc.symm]
    rcases h1 with (h1 | h1) | h1
    · exact key _ _ _ _ h1 h2
    · rcases h2 with (h2 | h2) | h2
      · have := key _ _ _ (τ.pt i m) h2 (by rw [Bool.not_not]; exact Or.inl (Or.inr h1))
        rwa [dst_comm hφ] at this
      · exact h.thick c hc' hl _ _ h1 _ h2
      · have := key _ _ _ (τ.pt i m) h2 (by rw [Bool.not_not]; exact Or.inl (Or.inr h1))
        rwa [dst_comm hφ] at this
    · exact key _ _ _ _ h1 h2

end Et0l.Assembly
