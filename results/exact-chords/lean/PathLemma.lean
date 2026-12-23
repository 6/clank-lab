import Sets

/-! The path lemma: a rooted choice between paths with 0 and 1 chords, or 0, 2 and 3 chords. -/
namespace ExactChords
open Classical

variable {V : Type*} (G : SimpleGraph V)

/-- The two shapes of a block. In `t1` the detour `D` replaces the edge between `pre` and `suf`.
In `t2` the routes between `pre` and `suf` are `x y`, `b y`, `b v1`, `u v2`, `x D b y` and
`b v1 u v2`. -/
inductive Kd (V : Type*)
  | t1 (pre D suf : List V)
  | t2 (pre : List V) (x y b : V) (D : List V) (u v1 v2 : V) (suf : List V)

def Kd.pre : Kd V → List V
  | .t1 pre _ _ => pre
  | .t2 pre _ _ _ _ _ _ _ _ => pre
def Kd.suf : Kd V → List V
  | .t1 _ _ suf => suf
  | .t2 _ _ _ _ _ _ _ _ suf => suf
def Kd.verts : Kd V → List V
  | .t1 pre D suf => pre ++ D ++ suf
  | .t2 pre x y b D u v1 v2 suf => pre ++ (x :: y :: b :: u :: v1 :: v2 :: D) ++ suf

/-- Everything we need to know about the edges inside a block. -/
def Kd.Ok : Kd V → Prop
  | .t1 pre D suf => pre ≠ [] ∧ D ≠ [] ∧ suf ≠ [] ∧
      Ind G (pre ++ suf) ∧ Ind G (pre ++ D) ∧ Ind G (D ++ suf)
  | .t2 pre x y b D u v1 v2 suf => pre ≠ [] ∧ D ≠ [] ∧ suf ≠ [] ∧
      Ind G (pre ++ x :: y :: suf) ∧ Ind G (pre ++ b :: y :: suf) ∧ Ind G (x :: D ++ [b]) ∧
      (∀ c ∈ pre, ∀ d ∈ D, ¬ G.Adj c d ∧ c ≠ d) ∧
      (∀ d ∈ D, ∀ c ∈ y :: suf, ¬ G.Adj d c ∧ d ≠ c) ∧
      Ind G (pre ++ b :: v1 :: suf) ∧ Ind G (pre ++ u :: v2 :: suf) ∧
      (¬ G.Adj b u ∧ b ≠ u) ∧ (¬ G.Adj v1 v2 ∧ v1 ≠ v2) ∧ G.Adj b v2 ∧ G.Adj u v1

/-- A block from `r` to `e` inside `S`, that can be continued from `e`, and from no other vertex,
into the disjoint set `Y`. -/
structure Placed (K : Kd V) (r e : V) (S Y : Set V) : Prop where
  ok : K.Ok G
  head : K.pre.head? = some r
  last : K.suf.getLast? = some e
  mem : ∀ v ∈ K.verts, v = r ∨ v ∈ S
  nY : ∀ v ∈ K.verts, v ∉ Y
  miss : ∀ v ∈ K.verts, v ≠ e → Miss G v Y
  sees : Sees G e Y

/-- One search stage: `B` is a connected set containing the root, `H` a connected set beyond it,
each vertex of `H` has a parent in `O`, attached to the connected part `A` of `B`. -/
structure Stage (r : V) (S O B A H : Set V) : Prop where
  rB : r ∈ B
  cB : Conn G B
  cH : Conn G H
  AB : A ⊆ B
  cA : Conn G A
  miss : ∀ a ∈ B, Miss G a H
  disj : ∀ a ∈ B, a ∉ H
  HO : H ⊆ O
  OS : O ⊆ S
  BS : B ⊆ insert r S
  par : ∀ u ∈ H, ∃ p ∈ O, p ∉ B ∧ p ∉ H ∧ G.Adj p u ∧ Sees G p A

variable {G}

theorem first_stage {S : Set V} {r : V} {c t : ℕ} (hS : Conn G S) (hr : r ∉ S) (hs : Sees G r S)
    (hN : ∀ v, Colb G {w | G.Adj v w} t) (h : ¬ Colb G S (c + c)) (htc : t ≤ c) :
    ∃ A H, Stage G r S S A A H ∧ ¬ Colb G H c := by
  obtain ⟨A, H, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := levels hS hr hs h (hN r) htc
  exact ⟨A, H, ⟨h1, h4, h5, le_rfl, h4, h7, h8, h3, le_rfl, h2, h9⟩, h6⟩

theorem next_stage {S O B A H : Set V} {r : V} {c t : ℕ} (st : Stage G r S O B A H)
    (hN : ∀ v, Colb G {w | G.Adj v w} t) (h : ¬ Colb G H (c + c + t)) (htc : t ≤ c) :
    ∃ B' A' H', Stage G r S H B' A' H' ∧ A' ⊆ H ∧ ¬ Colb G H' c := by
  obtain ⟨u, hu⟩ := nonempty_of_not_colb h
  obtain ⟨p, hpO, hpB, hpH, hpu, hpA⟩ := st.par u hu
  obtain ⟨Y, hY, hYc, hYb, ρ, hρ, hρY⟩ := delete st.cH h (hN p) ⟨u, hu, hpu⟩
  have hρ' : ρ ∉ Y := fun h => (hY h).2 hρ.2
  obtain ⟨A', H', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := levels hYc hρ' hρY hYb (hN ρ) htc
  have hA'H : A' ⊆ H := fun a ha => (h2 ha).elim (fun h => h ▸ hρ.1) fun h => (hY h).1
  have hH'H : H' ⊆ H := fun a ha => (hY (h3 ha)).1
  have hBp : Conn G ({p} ∪ B) := by
    obtain ⟨b, hb, hpb⟩ := hpA
    exact (conn_singleton p).join st.cB rfl (st.AB hb) hpb
  refine ⟨({p} ∪ B) ∪ A', A', H', ⟨Or.inl (Or.inr st.rB), hBp.join h4 (Or.inl rfl) h1 hρ.2, h5,
    Set.subset_union_right, h4, ?_, ?_, hH'H, st.HO.trans st.OS, ?_, ?_⟩, hA'H, h6⟩
  · rintro a ((rfl | ha) | ha) s hs
    · exact (hY (h3 hs)).2
    · exact st.miss a ha s (hH'H hs)
    · exact h7 a ha s hs
  · rintro a ((rfl | ha) | ha) hs
    · exact hpH (hH'H hs)
    · exact st.disj a ha (hH'H hs)
    · exact h8 a ha hs
  · rintro a ((rfl | ha) | ha)
    · exact Or.inr (st.OS hpO)
    · exact st.BS ha
    · exact Or.inr (st.OS (st.HO (hA'H ha)))
  · intro v hv
    obtain ⟨q, hqY, hqA, hqH, hqv, hqs⟩ := h9 v hv
    refine ⟨q, (hY hqY).1, ?_, hqH, hqv, hqs⟩
    rintro ((rfl | hq) | hq)
    · exact hpH (hY hqY).1
    · exact st.disj q hq (hY hqY).1
    · exact hqA hq

/-- A vertex outside `B ∪ H` attached to `A`, missing the final reservoir `Y`. -/
structure Par (G : SimpleGraph V) (O B A H Y : Set V) (p : V) : Prop where
  O : p ∈ O
  B : p ∉ B
  H : p ∉ H
  A : Sees G p A
  Y : Miss G p Y

theorem cont_mk {P P' T : List V} {Y : Set V} (h : Ind G (P ++ T)) (hT : T ≠ [])
    (h' : Cont G (P' ++ T) Y) (hP : ∀ x ∈ P, x ∉ Y ∧ Miss G x Y) : Cont G (P ++ T) Y := by
  obtain ⟨-, h2, L, e, h3, h4, h5⟩ := h'
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hP x hx).1
    · exact h2 x (List.mem_append_right _ hx)
  · rcases T.eq_nil_or_concat with rfl | ⟨T', f, rfl⟩
    · exact absurd rfl hT
    · have : (P' ++ T') ++ [f] = L ++ [e] := by simpa using h3
      obtain ⟨rfl, hfe⟩ := List.append_inj' this rfl
      obtain rfl : f = e := by simpa using hfe
      refine ⟨P ++ T', f, by simp, h4, ?_⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (hP x hx).2
      · exact h5 x (List.mem_append_right _ hx)

section
variable {S O B A H Y : Set V} {r : V}

/-- If there is no block of the first shape, a parent has at most one neighbour on an induced path
that can be continued into `Y`. -/
theorem pr_rule (hno : ∀ pre D suf e, ¬ Placed G (.t1 pre D suf) r e S Y)
    (st : Stage G r S O B A H) (hYH : Y ⊆ H) {p : V} (hp : Par G O B A H Y p) {Q : List V}
    (hQH : ∀ x ∈ Q, x ∈ H) (hQ : Cont G Q Y) : X G [p] Q ≤ 1 := by
  by_contra hlt
  rw [X_count] at hlt
  obtain ⟨Q0, z, Q1, rfl, hz, hc⟩ := split_suffix (fun b => G.Adj p b) (c := 2) (by omega)
    (by omega : 2 ≤ Q.countP _)
  rw [List.countP_cons] at hc
  simp only [hz, decide_true, ite_true] at hc
  obtain ⟨C, w, F, rfl, hw, hc'⟩ := split_suffix (fun b => G.Adj p b) (c := 1) le_rfl
    (by omega : 1 ≤ Q1.countP _)
  have hCF := hc
  rw [List.countP_append] at hCF
  have hC : C.countP (fun b => decide (G.Adj p b)) = 0 := by omega
  rw [List.countP_cons] at hc'
  simp only [hw, decide_true, ite_true] at hc'
  have hF : F.countP (fun b => decide (G.Adj p b)) = 0 := by omega
  simp only [List.countP_eq_zero, decide_eq_true_eq] at hC hF
  obtain ⟨hQ1, hQ2, L, e, hQ3, hQ4, hQ5⟩ := hQ
  obtain ⟨R, hR0, hR1, hR2, hR3⟩ := root_path st.cB st.rB hp.B (by
    obtain ⟨a, ha, h⟩ := hp.A; exact ⟨a, st.AB ha, h⟩)
  have hI : Ind G ((z :: C) ++ w :: F) := by
    have : Ind G (Q0 ++ (z :: (C ++ w :: F))) := hQ1
    simpa using this.right
  have hRH : ∀ c ∈ R, ∀ d ∈ H, ¬ G.Adj c d ∧ c ≠ d := fun c hc d hd =>
    ⟨st.miss c (hR3 c hc) d hd, fun e => st.disj c (hR3 c hc) (e ▸ hd)⟩
  have hpH : ∀ d ∈ H, p ≠ d := fun d hd e => hp.H (e ▸ hd)
  have hin : ∀ d ∈ z :: (C ++ w :: F), d ∈ H := fun d hd => hQH d (by simp at hd ⊢; tauto)
  have hlast : (w :: F).getLast? = some e := by
    have h1 := congrArg List.getLast? hQ3
    simp only [List.getLast?_append, List.getLast?_cons, List.getLast?_nil] at h1
    simpa [List.getLast?_cons, List.getLast?_append] using h1
  refine hno (R ++ [p]) (z :: C) (w :: F) e ⟨⟨by simp, by simp, by simp, ?_, ?_, hI⟩, ?_, hlast,
    ?_, ?_, ?_, hQ4⟩
  · rw [List.append_assoc, List.singleton_append, ind_glue]
    refine ⟨hR1, hI.right, hw, fun d hd => ⟨hF d hd, hpH d (hin d (by simp [hd]))⟩, ?_⟩
    exact fun c hc d hd => hRH c hc d (hin d (by simp at hd ⊢; tauto))
  · rw [List.append_assoc, List.singleton_append, ind_glue]
    refine ⟨hR1, hI.left, hz, fun d hd => ⟨hC d hd, hpH d (hin d (by simp [hd]))⟩, ?_⟩
    exact fun c hc d hd => hRH c hc d (hin d (by simp at hd ⊢; tauto))
  · show (R ++ [p]).head? = some r
    rw [List.head?_append, hR2]; rfl
  all_goals
    intro v hv
    have hv : v ∈ R ∨ v = p ∨ v ∈ z :: (C ++ w :: F) := by
      simp [Kd.verts] at hv ⊢; tauto
  · rcases hv with hv | rfl | hv
    · exact st.BS (hR3 v hv)
    · exact Or.inr (st.OS hp.O)
    · exact Or.inr (st.OS (st.HO (hin v hv)))
  · rcases hv with hv | rfl | hv
    · exact fun h => st.disj v (hR3 v hv) (hYH h)
    · exact fun h => hp.H (hYH h)
    · exact hQ2 v (by simp at hv ⊢; tauto)
  · intro hve
    rcases hv with hv | rfl | hv
    · exact fun s hs => st.miss v (hR3 v hv) s (hYH hs)
    · exact hp.Y
    · have h1 : v ∈ L ++ [e] := by rw [← hQ3]; simp at hv ⊢; tauto
      rcases List.mem_append.1 h1 with h | h
      · exact hQ5 v h
      · exact absurd (List.mem_singleton.1 h) hve

theorem only {p u : V} {L1 L2 : List V} (h : X G [p] (L1 ++ u :: L2) ≤ 1) (hu : G.Adj p u) :
    ∀ v, v ∈ L1 ∨ v ∈ L2 → ¬ G.Adj p v := by
  rw [X_append_right, X_cons_right, X_single, ite_eq_left hu] at h
  rintro v (hv | hv)
  · exact X_eq_zero.1 (by omega : X G [p] L1 = 0) p (by simp) v hv
  · exact X_eq_zero.1 (by omega : X G [p] L2 = 0) p (by simp) v hv

/-- Joining two parents through the lower levels. -/
theorem link_facts (hno : ∀ pre D suf e, ¬ Placed G (.t1 pre D suf) r e S Y)
    (st : Stage G r S O B A H) (hYH : Y ⊆ H) {x y c b : V} {T : List V}
    (hTH : ∀ v ∈ x :: T, v ∈ H) (hT : Cont G (x :: T) Y) (hy : y ∈ T)
    (hc : Par G O B A H Y c) (hb : Par G O B A H Y b) (hcx : G.Adj c x) (hby : G.Adj b y) :
    ∃ M, (∀ m ∈ M, m ∈ A) ∧ Ind G (x :: c :: M ++ [b]) ∧
      (∀ d ∈ c :: M, ∀ s ∈ T, ¬ G.Adj d s ∧ d ≠ s) ∧ ∀ s ∈ x :: T, s ≠ y → ¬ G.Adj b s := by
  have hc1 := only (L1 := []) (pr_rule hno st hYH hc hTH hT) hcx
  have hb1 : ∀ s ∈ x :: T, s ≠ y → ¬ G.Adj b s := by
    intro s hs hsy
    obtain ⟨T1, T2, rfl⟩ := List.append_of_mem hy
    refine only (L1 := x :: T1) (L2 := T2) (pr_rule hno st hYH hb hTH hT) hby s ?_
    simp at hs ⊢; tauto
  have hcb : c ≠ b := fun e => hc1 y (Or.inr hy) (e ▸ hby)
  have hbA : b ∉ A := fun h => hb.B (st.AB h)
  obtain ⟨M, hM1, hM2⟩ := link_path st.cA hbA hcb hc.A hb.A
  have hxT : x ∉ T := (List.nodup_cons.1 hT.1.pth.2).1
  have hxH := hTH x (by simp)
  refine ⟨M, hM2, ?_, ?_, hb1⟩
  · refine ⟨hcx.symm, ?_, hM1⟩
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact ⟨fun h => st.miss d (st.AB (hM2 d hd)) x hxH h.symm,
        fun e => st.disj d (st.AB (hM2 d hd)) (e ▸ hxH)⟩
    · rw [List.mem_singleton.1 hd]
      exact ⟨fun h => hb1 x (by simp) (fun e => hxT (e ▸ hy)) h.symm, fun e => hb.H (e ▸ hxH)⟩
  · intro d hd s hs
    have hsH := hTH s (by simp [hs])
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨hc1 s (Or.inr hs), fun e => hc.H (e ▸ hsH)⟩
    · exact ⟨st.miss d (st.AB (hM2 d hd)) s hsH, fun e => st.disj d (st.AB (hM2 d hd)) (e ▸ hsH)⟩

variable {B' A' H' : Set V}

/-- Parents of the same path vertex from two stages are not adjacent. -/
theorem pc0 (hno : ∀ pre D suf e, ¬ Placed G (.t1 pre D suf) r e S Y)
    (st : Stage G r S O B A H) (st' : Stage G r S H B' A' H') (hYH : Y ⊆ H') {x a c : V}
    {T : List V} (hTH : ∀ v ∈ x :: T, v ∈ H') (hT : Cont G (x :: T) Y)
    (ha : Par G O B A H Y a) (hc : Par G H B' A' H' Y c) (hax : G.Adj a x) (hcx : G.Adj c x) :
    ¬ G.Adj a c := by
  have hc1 := only (L1 := []) (pr_rule hno st' hYH hc hTH hT) hcx
  have hQ : Cont G ([c] ++ x :: T) Y := by
    refine cont_mk (P' := []) ⟨hcx, fun d hd => ⟨hc1 d (Or.inr hd), fun e => hc.H ?_⟩, hT.1⟩ (by simp)
      hT ?_
    · exact e ▸ hTH d (by simp [hd])
    · intro z hz; rw [List.mem_singleton.1 hz]; exact ⟨fun h => hc.H (hYH h), hc.Y⟩
  refine only (L1 := [c]) (L2 := T) (pr_rule hno st (hYH.trans st'.HO) ha ?_ hQ) hax c (by simp)
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact hc.O
  · exact st'.HO (hTH v hv)

/-- Parents of consecutive path vertices from two stages are adjacent. -/
theorem pc1 (hno : ∀ pre D suf e, ¬ Placed G (.t1 pre D suf) r e S Y)
    (st : Stage G r S O B A H) (st' : Stage G r S H B' A' H') (hA' : A' ⊆ H) (hYH : Y ⊆ H')
    {x y a c b : V} {T : List V} (hTH : ∀ v ∈ x :: y :: T, v ∈ H') (hT : Cont G (x :: y :: T) Y)
    (ha : Par G O B A H Y a) (hc : Par G H B' A' H' Y c) (hb : Par G H B' A' H' Y b)
    (hax : G.Adj a x) (hcx : G.Adj c x) (hby : G.Adj b y) :
    G.Adj a b ∧ ∃ D, D ≠ [] ∧ (∀ d ∈ D, d ∈ H) ∧ (∀ d ∈ D, d ∉ Y ∧ Miss G d Y) ∧
      Ind G (x :: D ++ [b]) ∧ (∀ d ∈ D, ¬ G.Adj a d) ∧
      ∀ d ∈ D, ∀ s ∈ y :: T, ¬ G.Adj d s ∧ d ≠ s := by
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ := link_facts hno st' hYH hTH hT (by simp) hc hb hcx hby
  have hDH : ∀ d ∈ c :: M, d ∈ H := by
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hc.O
    · exact hA' (hM1 d hd)
  have hDY : ∀ d ∈ c :: M, d ∉ Y ∧ Miss G d Y := by
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨fun h => hc.H (hYH h), hc.Y⟩
    · exact ⟨fun h => st'.disj d (st'.AB (hM1 d hd)) (hYH h),
        fun s hs => st'.miss d (st'.AB (hM1 d hd)) s (hYH hs)⟩
  have hxYm : x ∉ Y ∧ Miss G x Y := by
    obtain ⟨-, h2, L, e, h3, -, h5⟩ := hT
    refine ⟨h2 x (by simp), ?_⟩
    cases L with
    | nil => simp at h3
    | cons z L =>
      simp only [List.cons_append, List.cons.injEq] at h3
      rw [h3.1]; exact h5 z (by simp)
  have haD : ∀ d ∈ c :: M, ¬ G.Adj a d := by
    intro v hv
    obtain ⟨D1, D2, hD⟩ := List.append_of_mem hv
    have h1 : Ind G (x :: D1 ++ [v]) := by
      have : Ind G ((x :: D1 ++ [v]) ++ (D2 ++ [b])) := by
        have h := hM2
        rw [show x :: c :: M ++ [b] = x :: (c :: M) ++ [b] from rfl, hD] at h
        simpa using h
      exact this.left
    have h2 : Ind G ((v :: D1.reverse) ++ x :: y :: T) := by
      rw [ind_join]
      refine ⟨by simpa using h1.reverse, hT.1, ?_⟩
      intro d hd s hs
      exact hM3 d (by rw [hD]; simp at hd ⊢; tauto) s hs
    have hQ : Cont G ((v :: D1.reverse) ++ x :: y :: T) Y := by
      refine cont_mk (P' := []) h2 (by simp) hT ?_
      intro d hd
      exact hDY d (by rw [hD]; simp at hd ⊢; tauto)
    refine only (pr_rule hno st (hYH.trans st'.HO) ha ?_ hQ) hax v (by simp)
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact hDH d (by rw [hD]; simp at hd ⊢; tauto)
    · exact st'.HO (hTH d hd)
  refine ⟨?_, c :: M, by simp, hDH, hDY, hM2, haD, hM3⟩
  by_contra hab
  have haT := only (L1 := []) (pr_rule hno st (hYH.trans st'.HO) ha
    (fun v hv => st'.HO (hTH v hv)) hT) hax
  obtain ⟨R, hR0, hR1, hR2, hR3⟩ := root_path st.cB st.rB ha.B (by
    obtain ⟨a, ha, h⟩ := ha.A; exact ⟨a, st.AB ha, h⟩)
  have hRH : ∀ c ∈ R, ∀ d ∈ H, ¬ G.Adj c d ∧ c ≠ d := fun c hc d hd =>
    ⟨st.miss c (hR3 c hc) d hd, fun e => st.disj c (hR3 c hc) (e ▸ hd)⟩
  have hxH : x ∈ H := st'.HO (hTH x (by simp))
  have hyT : ∀ v ∈ y :: T, v ∈ H := fun v hv => st'.HO (hTH v (by simp at hv ⊢; tauto))
  have hRax : Ind G (R ++ [a] ++ [x]) := by
    rw [List.append_assoc, List.singleton_append, ind_glue]
    exact ⟨hR1, trivial, hax, by simp, fun c hc d hd => hRH c hc d (List.mem_singleton.1 hd ▸ hxH)⟩
  have hbT : ∀ s ∈ T, ¬ G.Adj b s := by
    intro s hs
    refine hM4 s (by simp [hs]) ?_
    rintro rfl
    have := hT.1.tail.pth.2
    simp [hs] at this
  obtain ⟨-, hT2, L, e, hT3, hT4, hT5⟩ := id hT
  have hlast : (y :: T).getLast? = some e := by
    have h1 := congrArg List.getLast? hT3
    simpa [List.getLast?_cons, List.getLast?_append] using h1
  have hall : ∀ v ∈ (Kd.t1 (R ++ [a] ++ [x]) (c :: M ++ [b]) (y :: T)).verts,
      v ∈ R ∨ v = a ∨ v ∈ c :: M ∨ v = b ∨ v ∈ x :: y :: T := by
    intro v hv; simp [Kd.verts] at hv ⊢; tauto
  refine hno (R ++ [a] ++ [x]) (c :: M ++ [b]) (y :: T) e ⟨⟨by simp, by simp, by simp, ?_, ?_, ?_⟩,
    ?_, hlast, ?_, ?_, ?_, hT4⟩
  · rw [List.append_assoc (R ++ [a]), List.singleton_append, ind_join]
    refine ⟨hRax, hT.1, ?_⟩
    intro c hc d hd
    rcases List.mem_append.1 hc with hc | hc
    · exact hRH c hc d (hyT d hd)
    · rw [List.mem_singleton.1 hc]
      exact ⟨haT d (Or.inr hd), fun e => ha.H (e ▸ hyT d hd)⟩
  · rw [List.append_assoc (R ++ [a]), List.singleton_append, ind_join]
    refine ⟨hRax, hM2, ?_⟩
    intro c' hc' d hd
    have hdH : d ∈ H := by
      rcases List.mem_append.1 hd with hd | hd
      · exact hDH d hd
      · rw [List.mem_singleton.1 hd]; exact hb.O
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact hRH c' hc' d hdH
    · rw [List.mem_singleton.1 hc']
      refine ⟨?_, fun e => ha.H (e ▸ hdH)⟩
      rcases List.mem_append.1 hd with hd | hd
      · exact haD d hd
      · rw [List.mem_singleton.1 hd]; exact hab
  · rw [List.append_assoc, List.singleton_append, ind_glue]
    refine ⟨hM2.tail, hT.1.tail, hby, fun d hd => ⟨hbT d hd, fun e => hb.H ?_⟩, hM3⟩
    exact e ▸ hTH d (by simp [hd])
  · show (R ++ [a] ++ [x]).head? = some r
    rw [List.append_assoc, List.head?_append, hR2]; rfl
  · intro v hv
    rcases hall v hv with hv | rfl | hv | rfl | hv
    · exact st.BS (hR3 v hv)
    · exact Or.inr (st.OS ha.O)
    · exact Or.inr (st.OS (st.HO (hDH v hv)))
    · exact Or.inr (st.OS (st.HO hb.O))
    · exact Or.inr (st.OS (st.HO (st'.HO (hTH v hv))))
  · intro v hv hvY
    rcases hall v hv with hv | rfl | hv | rfl | hv
    · exact st.disj v (hR3 v hv) (st'.HO (hYH hvY))
    · exact ha.H (st'.HO (hYH hvY))
    · exact (hDY v hv).1 hvY
    · exact hb.H (hYH hvY)
    · exact hT2 v hv hvY
  · intro v hv hve
    rcases hall v hv with hv | rfl | hv | rfl | hv
    · exact fun s hs => st.miss v (hR3 v hv) s (st'.HO (hYH hs))
    · exact ha.Y
    · exact (hDY v hv).2
    · exact hb.Y
    · rw [hT3] at hv
      rcases List.mem_append.1 hv with h | h
      · exact hT5 v h
      · exact absurd (List.mem_singleton.1 h) hve

/-- Parents of path vertices two apart are not adjacent. -/
theorem pc2 (hno : ∀ pre D suf e, ¬ Placed G (.t1 pre D suf) r e S Y)
    (st : Stage G r S O B A H) (st' : Stage G r S H B' A' H') (hA' : A' ⊆ H) (hYH : Y ⊆ H')
    {x m y a c b : V} {T : List V} (hTH : ∀ v ∈ x :: m :: y :: T, v ∈ H')
    (hT : Cont G (x :: m :: y :: T) Y)
    (ha : Par G O B A H Y a) (hc : Par G H B' A' H' Y c) (hb : Par G H B' A' H' Y b)
    (hax : G.Adj a x) (hcx : G.Adj c x) (hby : G.Adj b y) : ¬ G.Adj a b := by
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ := link_facts hno st' hYH hTH hT (by simp) hc hb hcx hby
  have hyT : y ∉ T := by have := hT.1.tail.tail.pth.2; simp at this; exact this.1
  have h1 : Ind G ((x :: c :: M ++ [b]) ++ y :: T) := by
    rw [List.append_assoc, List.singleton_append, ind_glue]
    refine ⟨hM2, hT.1.tail.tail, hby, ?_, ?_⟩
    · intro d hd
      exact ⟨hM4 d (by simp [hd]) (fun e => hyT (e ▸ hd)), fun e => hb.H (e ▸ hTH d (by simp [hd]))⟩
    · intro d hd s hs
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hT.1.2.1 s hs
      · exact hM3 d hd s (List.mem_cons_of_mem _ hs)
  have hx : x ∉ Y ∧ Miss G x Y := by
    obtain ⟨-, h2, L, e, h3, -, h5⟩ := hT
    refine ⟨h2 x (by simp), ?_⟩
    cases L with
    | nil => simp at h3
    | cons z L =>
      simp only [List.cons_append, List.cons.injEq] at h3
      rw [h3.1]; exact h5 z (by simp)
  have hQ : Cont G ((x :: c :: M ++ [b]) ++ y :: T) Y := by
    refine cont_mk (P' := [x, m]) h1 (by simp) hT ?_
    intro d hd
    have : d = x ∨ d = c ∨ d ∈ M ∨ d = b := by simp at hd; tauto
    rcases this with rfl | rfl | hd | rfl
    · exact hx
    · exact ⟨fun h => hc.H (hYH h), hc.Y⟩
    · exact ⟨fun h => st'.disj d (st'.AB (hM1 d hd)) (hYH h),
        fun s hs => st'.miss d (st'.AB (hM1 d hd)) s (hYH hs)⟩
    · exact ⟨fun h => hb.H (hYH h), hb.Y⟩
  refine only (L1 := []) (L2 := c :: M ++ [b] ++ y :: T)
    (pr_rule hno st (hYH.trans st'.HO) ha ?_ (by simpa using hQ)) hax b (by simp)
  intro d hd
  have : d = c ∨ d ∈ M ∨ d = b ∨ d ∈ x :: m :: y :: T := by simp at hd ⊢; tauto
  rcases this with rfl | hd | rfl | hd
  · exact hc.O
  · exact hA' (hM1 d hd)
  · exact hb.O
  · exact st'.HO (hTH d hd)

end
end ExactChords
