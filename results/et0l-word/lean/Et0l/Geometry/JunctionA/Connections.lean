import Et0l.Geometry.JunctionA.Tracks

/-!
# Junctions in Case A: the connections

The outer path of a port is cut where it first comes near one of the two tracks of the port. What
remains, with the short walks at its two ends, is a connection. The last connection goes back to the
first port along the last ray and the first path.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge Et0l.Junction

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {e : ℕ} {ω : Fin (e + 2) → ℕ → G}
  {T R J F t : ℕ} {c : Cfg φ ω (R + J) F F} {S : Fin (e + 1) → Bool → Set G}
  {b : Fin (e + 1) → Bool → G}

/-- The part of the outer path of the port `q` before it comes near the tracks of this port. -/
def Cfg.cut {E F D : ℕ} (c : Cfg φ ω E F D) (T : ℕ) (S : Fin (e + 1) → Bool → Set G)
    (b : Fin (e + 1) → Bool → G) (q : Fin (e + 1)) : Set G :=
  comp (cay φ) {y | y ∈ c.Z₁ q ∪ c.Z₂ q ∧ ∀ τ, ∀ s ∈ c.tr T S b q τ, 10 * T < dst φ y s}
    (ω q.succ (c.a q.succ))

/-- The connection without the short walks to the two tracks. -/
def Cfg.kern {E F D : ℕ} (c : Cfg φ ω E F D) (T : ℕ) (S : Fin (e + 1) → Bool → Set G)
    (b : Fin (e + 1) → Bool → G) (q : Fin (e + 1)) : Set G :=
  c.cut T S b q ∪ {y | dst φ (ω q.succ (c.a q.succ)) y ≤ E} ∪
    {y | q = Fin.last e ∧ (y ∈ c.core 0 ∨
      ∃ s, c.c ≤ s ∧ s ≤ c.a (Fin.last _) ∧ y = ω (Fin.last _) s)}

theorem Setup.cut_core (_ : Setup φ ω T R J F t c S b) {q : Fin (e + 1)} {y : G}
    (hy : y ∈ c.cut T S b q ∪ {y | dst φ (ω q.succ (c.a q.succ)) y ≤ R + J}) :
    y ∈ c.core q.succ := by
  rcases hy with hy | hy
  · exact Or.inl (comp_sub hy).1
  · exact Or.inr hy

theorem Setup.tail_lvl (_ : Setup φ ω T R J F t c S b) {s : ℕ} (hs : c.c ≤ s) :
    c.r 0 < dst φ 1 (ω (Fin.last _) s) := by
  by_contra hn
  have := c.late_c (Fin.last _) s (by omega)
  omega

/-- Points of the outer path near the ray of its inner end are not near the tracks. -/
theorem Setup.sub_cut (h : Setup φ ω T R J F t c S b) (q : Fin (e + 1)) :
    ω q.succ (c.a q.succ) ∈ c.Z₁ q ∧ c.Z₁ q ⊆ c.cut T S b q := by
  have hF := h.F_ge
  have far : ∀ y ∈ c.Z₁ q, y ∈ c.Z₁ q ∪ c.Z₂ q ∧
      ∀ τ, ∀ s ∈ c.tr T S b q τ, 10 * T < dst φ y s := fun y hy => by
    refine ⟨Or.inl hy, fun τ s hs => ?_⟩
    by_contra hn
    have h1 := c.Z_lvl q y (Or.inl hy)
    have h2 := c.r_le (m := q + 2) (by omega)
    have h3 := h.tr
    have h4 := dst_tri h.sym 1 y s
    have h5 := h.disj _ _ (Fin.castSucc_lt_succ (i := q)).ne y
      (h.near hs (by omega) (by omega)) (c.Z₁_sub q hy)
    have := c.r_mono (Nat.zero_le ((q : ℕ) + 1))
    omega
  have start : ω q.succ (c.a q.succ) ∈ c.Z₁ q :=
    (c.Z_link q _ (by rw [dst_self]; exact Nat.zero_le _)).left.resolve_right fun h1 =>
      c.Z₂_sub q _ h1 (mem_Tu F _ _)
  exact ⟨start, fun y hy => (c.Z₁_link q y hy).mono far⟩

/-- The first point of the outer path near a track. -/
theorem Setup.exists_cut (h : Setup φ ω T R J F t c S b) (q : Fin (e + 1)) :
    ∃ τ, ∃ s ∈ c.tr T S b q τ, ∃ g ∈ c.cut T S b q, ∃ g', (cay φ).Adj g g' ∧
      dst φ g' s ≤ 10 * T := by
  obtain ⟨y, hy, h1⟩ := h.exists_outer q false
  have h0 := (comp_sub ((h.sub_cut q).2 (h.sub_cut q).1)).2
  obtain ⟨g, g', L, a1, h2, h3⟩ := split
    (P := fun y => ∀ τ, ∀ s ∈ c.tr T S b q τ, 10 * T < dst φ y s) (c.Z_link q y h1) h0
    (fun hn => by have := hn false y hy; rw [dst_self] at this; omega)
  push Not at h3
  obtain ⟨τ, s, hs, h4⟩ := h3
  exact ⟨τ, s, hs, g, L, g', a1, h4⟩

theorem Setup.kern_link (h : Setup φ ω T R J F t c S b) (q : Fin (e + 1)) :
    ∀ y ∈ c.kern T S b q, Link (cay φ) (c.kern T S b q) (ω q.succ (c.a q.succ)) y := by
  rintro y ((hy | hy) | ⟨rfl, hy⟩)
  · exact (link_comp hy).mono fun z hz => Or.inl (Or.inl hz)
  · exact (link_ball' h.sym hy).mono fun z hz => Or.inl (Or.inr hz)
  · -- back along the last ray
    have tail : ∀ s, c.c ≤ s → s ≤ c.a (Fin.last _) → Link (cay φ) (c.kern T S b (Fin.last e))
        (ω (Fin.last e).succ (c.a (Fin.last e).succ)) (ω (Fin.last _) s) := fun s h1 h2 => by
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h2
      have := (h.rays.link h.sym (Fin.last (e + 1)) s l).symm
      rw [← hl] at this
      refine this.mono ?_
      rintro z ⟨s', h3, h4, h5⟩
      exact Or.inr ⟨rfl, Or.inr ⟨s', h1.trans h3, h4, h5⟩⟩
    rcases hy with hy | ⟨s, h1, h2, rfl⟩
    · have h3 : Link (cay φ) (c.kern T S b (Fin.last e)) (ω 0 (c.a 0)) (ω (Fin.last _) c.c) :=
        (c.K_link _ c.K_end).mono fun z hz => Or.inr ⟨rfl, Or.inl (Or.inl hz)⟩
      refine ((tail c.c le_rfl c.c_le).trans h3.symm).trans ?_
      rcases hy with hy | hy
      · exact (c.K_link y hy).mono fun z hz => Or.inr ⟨rfl, Or.inl (Or.inl hz)⟩
      · exact (link_ball' h.sym hy).mono fun z hz => Or.inr ⟨rfl, Or.inl (Or.inr hz)⟩
    · exact tail s h1 h2

theorem Setup.kern_ball (h : Setup φ ω T R J F t c S b) {q : Fin (e + 1)} {y : G}
    (hy : y ∈ c.kern T S b q) : dst φ 1 y ≤ c.a (Fin.last _) + c.r (e + 2) := by
  rcases hy with hy | ⟨-, hy | ⟨s, -, h2, rfl⟩⟩
  · have := (c.core_lvl _ y (h.cut_core hy)).2
    have := c.r_le (m := (q.succ : ℕ) + 1) (by have := q.succ.2; omega)
    omega
  · have := (c.core_lvl _ y hy).2
    have := c.r_le (m := ((0 : Fin (e + 2)) : ℕ) + 1) (by simp)
    omega
  · have := h.rays.norm_le h.sym (Fin.last _) s
    omega

/-- The end of the inner path near a track lies in the connection that uses this track. -/
theorem Setup.attach (h : Setup φ ω T R J F t c S b) {q : Fin (e + 1)} {τ : Bool} {x z : G}
    (hx : x ∈ S (finRotate _ q) τ) (hz : z ∈ c.core (finRotate _ q).castSucc)
    (hxz : dst φ x z ≤ 10 * T) : z ∈ c.kern T S b q := by
  have hF := h.F_ge
  by_cases hq : q = Fin.last e
  · subst hq
    rw [finRotate_last] at hz
    exact Or.inr ⟨rfl, Or.inl hz⟩
  · have hp : (finRotate _ q).castSucc = q.succ := Fin.ext (by
      rw [Fin.val_castSucc, coe_finRotate_of_ne_last hq, Fin.val_succ])
    have h1 := (c.core_lvl _ z hz).2
    have h2 := c.r_le (m := ((finRotate _ q).castSucc : ℕ) + 1)
      (by have := (finRotate _ q).castSucc.2; omega)
    have h3 := dst_tri h.sym 1 z x
    rw [dst_comm h.sym z] at h3
    have h4 := h.tr
    obtain ⟨i, hi⟩ := h.tube _ τ x hx (by omega)
    have h5 := dst_tri h.sym (ω (finRotate _ q).castSucc i) x z
    have h6 : z ∈ Tu φ ω F (finRotate _ q).castSucc := ⟨i, by omega⟩
    rw [hp] at h6 hz
    rcases hz with hz | hz
    · exact Or.inl (Or.inl ((h.sub_cut q).2
        (Or.resolve_right (show z ∈ c.Z₁ q ∪ c.Z₂ q from hz) fun h7 => c.Z₂_sub q z h7 h6)))
    · exact Or.inl (Or.inr hz)

/-! ## Distances -/

theorem Setup.kern_lt (h : Setup φ ω T R J F t c S b) {q q' : Fin (e + 1)} (hq : q < q') {y y' : G}
    (hy : y ∈ c.kern T S b q) (hy' : y' ∈ c.kern T S b q') : 100 * T < dst φ y y' := by
  have hF := h.F_ge
  have hT := h.one_le
  have hl : q ≠ Fin.last e := (hq.trans_le (Fin.le_last _)).ne
  replace hy := hy.resolve_right fun h1 => hl h1.1
  have h1 := c.core_lvl _ y (h.cut_core hy)
  rw [Fin.val_succ] at h1
  have hqq : (q : ℕ) < q' := hq
  rcases hy' with hy' | ⟨-, hy' | ⟨s, h2, -, rfl⟩⟩
  · have h2 := c.core_lvl _ y' (h.cut_core hy')
    rw [Fin.val_succ] at h2
    have := c.r_mono (show (q : ℕ) + 1 + 1 ≤ q' + 1 by omega)
    have := dst_tri h.sym 1 y y'
    omega
  · have h2 := c.core_lvl _ y' hy'
    rw [Fin.val_zero, zero_add] at h2
    have := c.r_mono (show 1 ≤ (q : ℕ) + 1 by omega)
    have := dst_tri h.sym 1 y' y
    rw [dst_comm h.sym y'] at this
    omega
  · by_contra hn
    have h3 : y ∈ Tu φ ω F (Fin.last _) := ⟨s, by rw [dst_comm h.sym]; omega⟩
    have h4 : Fin.last (e + 1) ≠ q.succ := fun h5 =>
      hl (Fin.succ_injective _ (h5.symm.trans (Fin.succ_last e).symm))
    rcases hy with hy | hy
    · exact c.Z_free q y (comp_sub hy).1 _ (Fin.castSucc_lt_last q).ne' h4 h3
    · have := h.disj _ _ h4 y h3 ⟨_, (show dst φ _ y ≤ R + J from hy).trans (by omega)⟩
      have := c.r_mono (Nat.zero_le ((q : ℕ) + 1))
      omega

theorem Setup.kern_kern (h : Setup φ ω T R J F t c S b) {q q' : Fin (e + 1)} (hq : q ≠ q')
    {y y' : G} (hy : y ∈ c.kern T S b q) (hy' : y' ∈ c.kern T S b q') : 100 * T < dst φ y y' := by
  rcases lt_or_gt_of_ne hq with h1 | h1
  · exact h.kern_lt h1 hy hy'
  · rw [dst_comm h.sym]; exact h.kern_lt h1 hy' hy

theorem Setup.tr_kern (h : Setup φ ω T R J F t c S b) {p q : Fin (e + 1)} {τ : Bool} {s y : G}
    (hs : s ∈ c.tr T S b p τ) (hs' : dst φ 1 s ≤ t) (hy : y ∈ c.kern T S b q) :
    10 * T < dst φ s y := by
  have hF := h.F_ge
  by_contra hn
  have h1 : y ∈ Tu φ ω F p.castSucc := h.near hs hs' (by rw [dst_comm h.sym]; omega)
  have h2 := h.out hs
  rcases hy with hy | ⟨-, hy | ⟨i, h3, -, rfl⟩⟩
  · by_cases hp : p.castSucc = q.succ
    · exact hn (h2.2 y (hp ▸ h.cut_core hy))
    · have h3 := (c.core_lvl _ y (h.cut_core hy)).1
      rcases hy with hy | hy
      · by_cases hp' : p = q
        · subst hp'
          rw [dst_comm h.sym] at hn
          exact hn ((comp_sub hy).2 τ s hs)
        · exact c.Z_free q y (comp_sub hy).1 _ (fun h4 => hp' (Fin.castSucc_injective _ h4)) hp h1
      · have := h.disj _ _ hp y h1 ⟨_, (show dst φ _ y ≤ R + J from hy).trans (by omega)⟩
        have := c.r_mono (Nat.zero_le (q.succ : ℕ))
        omega
  · by_cases hp : p = 0
    · subst hp
      exact hn (h2.2 y hy)
    · have h3 := (c.core_lvl _ y hy).2
      rw [Fin.val_zero, zero_add] at h3
      have := c.r_mono (show 1 ≤ (p : ℕ) from Nat.pos_of_ne_zero fun h4 => hp (Fin.ext h4))
      have := dst_tri h.sym 1 y s
      rw [dst_comm h.sym y] at this
      omega
  · have := h.disj _ _ (Fin.castSucc_lt_last p).ne _ h1 (mem_Tu F _ i)
    have := h.tail_lvl h3
    omega

/-! ## The connections -/

theorem Setup.connect (h : Setup φ ω T R J F t c S b) {t₀ Q : ℕ} (ht : t₀ + 11 * T ≤ t)
    (hQ : c.a (Fin.last _) + c.r (e + 2) + 11 * T ≤ Q) :
    ∃ ε S' Ψ, Connect φ (e + 1) t₀ T Q S b ε S' Ψ := by
  have hT := h.one_le
  choose ε s hs g hg g' a1 h1 using h.exists_cut
  choose u hu x hx a2 z hz h2 using fun p => h.exists_inner p (!ε p)
  let B : Fin (e + 1) → Set G := fun q =>
    comp (cay φ) {y | dst φ (g' q) y ≤ 10 * T ∧ dst φ (s q) y ≤ 10 * T} (g' q)
  let A : Fin (e + 1) → Set G := fun p =>
    comp (cay φ) {y | dst φ (x p) y ≤ 10 * T ∧ dst φ (z p) y ≤ 10 * T} (x p)
  let Ψ : Fin (e + 1) → Set G := fun q =>
    c.kern T S b q ∪ (B q ∪ insert (u (finRotate _ q)) (A (finRotate _ q)))
  have hz' : ∀ q, z (finRotate _ q) ∈ c.kern T S b q := fun q =>
    h.attach (hx _) (hz _) (h2 _)
  -- the short walks are close to a track and to the kernel of the same connection
  have own : ∀ q, ∀ y ∈ B q ∪ insert (u (finRotate _ q)) (A (finRotate _ q)),
      (∃ w ∈ c.kern T S b q, dst φ y w ≤ 11 * T) ∧ ((∃ v ∈ c.tr T S b q (ε q), dst φ y v ≤ 11 * T) ∨
        ∃ v ∈ c.tr T S b (finRotate _ q) (!ε (finRotate _ q)), dst φ y v ≤ 11 * T) := by
    rintro q y (hy | rfl | hy)
    · refine ⟨⟨g q, Or.inl (Or.inl (hg q)), ?_⟩, Or.inl ⟨s q, hs q, ?_⟩⟩
      · have := dst_tri h.sym y (g' q) (g q)
        have := adj_dst h.sym (a1 q).symm
        have := (comp_sub hy).1
        rw [dst_comm h.sym] at this
        omega
      · have := (comp_sub hy).2
        rw [dst_comm h.sym] at this
        omega
    · refine ⟨⟨z _, hz' q, ?_⟩, Or.inr ⟨_, hu _, by rw [dst_self]; omega⟩⟩
      have := dst_tri h.sym (u (finRotate _ q)) (x (finRotate _ q)) (z (finRotate _ q))
      have := adj_dst h.sym (a2 (finRotate _ q)).symm
      have := h2 (finRotate _ q)
      omega
    · refine ⟨⟨z _, hz' q, ?_⟩, Or.inr ⟨_, hu _, ?_⟩⟩
      · have := (comp_sub hy).2
        rw [dst_comm h.sym] at this
        omega
      · have := dst_tri h.sym y (x (finRotate _ q)) (u (finRotate _ q))
        have := adj_dst h.sym (a2 (finRotate _ q))
        have := (comp_sub hy).1
        rw [dst_comm h.sym] at this
        omega
  have link : ∀ q, ∀ y ∈ Ψ q, Link (cay φ) (Ψ q) (ω q.succ (c.a q.succ)) y := by
    intro q
    have kern : ∀ y ∈ c.kern T S b q, Link (cay φ) (Ψ q) (ω q.succ (c.a q.succ)) y :=
      fun y hy => (h.kern_link q y hy).mono Set.subset_union_left
    have inA : ∀ y ∈ A (finRotate _ q), Link (cay φ) (Ψ q) (x (finRotate _ q)) y := fun y hy =>
      (link_comp hy).mono fun v hv => Or.inr (Or.inr (Or.inr hv))
    have zA : z (finRotate _ q) ∈ A (finRotate _ q) := link_short h.sym (h2 _)
    have toA := (kern _ (hz' q)).trans (inA _ zA).symm
    rintro y (hy | hy | rfl | hy)
    · exact kern y hy
    · have h3 : Link (cay φ) (Ψ q) (g' q) y :=
        (link_comp hy).mono fun v hv => Or.inr (Or.inl hv)
      exact (kern _ (Or.inl (Or.inl (hg q)))).trans
        (Link.cons (a1 q) (Or.inl (Or.inl (Or.inl (hg q)))) h3)
    · exact toA.trans (Link.cons (a2 _) toA.right (Link.refl (Or.inr (Or.inr (Or.inl rfl)))))
    · exact toA.trans (inA y hy)
  -- a point of a piece is in the kernel, on a track, or close to both
  have sort : ∀ q, ∀ y ∈ piece ε (c.tr T S b) Ψ q, y ∈ c.kern T S b q ∨
      ∃ p τ, ((p = q ∧ τ = ε q) ∨ (p = finRotate _ q ∧ τ = !ε p)) ∧ ∃ v ∈ c.tr T S b p τ,
        dst φ y v ≤ 11 * T ∧ (y = v ∨ ∃ w ∈ c.kern T S b q, dst φ y w ≤ 11 * T) := by
    rintro q y (((hy | hy) | hy) | hy)
    · exact Or.inl hy
    · obtain ⟨h3, ⟨v, hv, h4⟩ | ⟨v, hv, h4⟩⟩ := own q y hy
      · exact Or.inr ⟨_, _, Or.inl ⟨rfl, rfl⟩, v, hv, h4, Or.inr h3⟩
      · exact Or.inr ⟨_, _, Or.inr ⟨rfl, rfl⟩, v, hv, h4, Or.inr h3⟩
    · exact Or.inr ⟨_, _, Or.inl ⟨rfl, rfl⟩, y, hy, by simp [dst_self], Or.inl rfl⟩
    · exact Or.inr ⟨_, _, Or.inr ⟨rfl, rfl⟩, y, hy, by simp [dst_self], Or.inl rfl⟩
  have norm : ∀ {y v : G}, dst φ 1 y ≤ t₀ → dst φ y v ≤ 11 * T → dst φ 1 v ≤ t :=
    fun {y v} h3 h4 => by have := dst_tri h.sym 1 y v; omega
  -- a kernel and a different piece
  have mixed : ∀ q q', q ≠ q' → ∀ y ∈ c.kern T S b q, ∀ p τ, ∀ v ∈ c.tr T S b p τ, ∀ y',
      dst φ 1 y' ≤ t₀ → dst φ y' v ≤ 11 * T →
      (y' = v ∨ ∃ w ∈ c.kern T S b q', dst φ y' w ≤ 11 * T) → T < dst φ y y' := by
    rintro q q' hq y hy p τ v hv y' h3 h4 (rfl | ⟨w, hw, h5⟩)
    · have := h.tr_kern hv (norm h3 h4) hy
      rw [dst_comm h.sym] at this
      omega
    · have := h.kern_kern hq hy hw
      have := dst_tri h.sym y y' w
      omega
  refine ⟨ε, c.tr T S b, Ψ, fun p τ v hv => (comp_sub hv).1, fun q y hy => ?_,
    fun q y hy y' hy' => (link q y hy).symm.trans (link q y' hy'),
    fun q => ⟨s q, Or.inr (Or.inl (link_short h.sym (h1 q))), (link_comp (hs q)).symm⟩,
    fun q => ⟨u _, Or.inr (Or.inr (Or.inl rfl)), (link_comp (hu _)).symm⟩,
    fun q q' hq y hy y' hy' h3 h4 => ?_⟩
  · rcases hy with hy | hy
    · have := h.kern_ball hy
      omega
    · obtain ⟨⟨w, hw, h3⟩, -⟩ := own q y hy
      have := h.kern_ball hw
      have := dst_tri h.sym 1 w y
      rw [dst_comm h.sym w] at this
      omega
  · rcases sort q y hy with h5 | ⟨p, τ, hp, v, hv, h5, h6⟩ <;>
      rcases sort q' y' hy' with h7 | ⟨p', τ', hp', v', hv', h7, h8⟩
    · have := h.kern_kern hq h5 h7
      omega
    · exact mixed q q' hq y h5 p' τ' v' hv' y' h4 h7 h8
    · rw [dst_comm h.sym]
      exact mixed q' q hq.symm y' h7 p τ v hv y h3 h5 h6
    · have h9 : p = p' → τ ≠ τ' := by
        rintro rfl
        rcases hp with ⟨rfl, rfl⟩ | ⟨h9, rfl⟩ <;> rcases hp' with ⟨h10, rfl⟩ | ⟨h10, rfl⟩
        · exact absurd h10 hq
        · cases ε p <;> simp
        · subst h10; cases ε p <;> simp
        · exact absurd ((finRotate _).injective (h9.symm.trans h10)) hq
      have := h.tr_tr h9 hv hv' (norm h3 h5) (norm h4 h7)
      have := dst_tri h.sym v y v'
      have := dst_tri h.sym y y' v'
      have := dst_comm h.sym v y
      omega

end Et0l.JunctionA
