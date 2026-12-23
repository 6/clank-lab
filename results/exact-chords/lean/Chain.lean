import Extract

/-! A long chain of blocks inside one distance level, each block start having a parent above. -/
namespace ExactChords
open Classical

variable {V : Type*} {G : SimpleGraph V}

/-- The induced route through a block, without a chord. -/
def Kd.back : Kd V → List V
  | .t1 pre _ suf => pre ++ suf
  | .t2 pre x y _ _ _ _ _ suf => pre ++ x :: y :: suf

/-- Put a path in front of a block. -/
def Kd.prep (L : List V) : Kd V → Kd V
  | .t1 pre D suf => .t1 (L ++ pre) D suf
  | .t2 pre x y b D u v1 v2 suf => .t2 (L ++ pre) x y b D u v1 v2 suf

theorem Kd.back_prep (L : List V) (K : Kd V) : (K.prep L).back = L ++ K.back := by
  cases K <;> simp [Kd.prep, Kd.back]
theorem Kd.verts_prep (L : List V) (K : Kd V) : (K.prep L).verts = L ++ K.verts := by
  cases K <;> simp [Kd.prep, Kd.verts]
theorem Kd.suf_prep (L : List V) (K : Kd V) : (K.prep L).suf = K.suf := by cases K <;> rfl
theorem Kd.pre_prep (L : List V) (K : Kd V) : (K.prep L).pre = L ++ K.pre := by cases K <;> rfl
theorem Kd.back_sub (K : Kd V) : ∀ v ∈ K.back, v ∈ K.verts := by
  cases K <;> intro v hv <;> simp [Kd.back, Kd.verts] at hv ⊢ <;> tauto

theorem Kd.Ok.back {K : Kd V} (h : K.Ok G) : Ind G K.back := by
  cases K with
  | t1 pre D suf => exact h.2.2.2.1
  | t2 pre x y b D u v1 v2 suf => exact h.2.2.2.1

theorem last_append {A B : List V} {e : V} (h : B.getLast? = some e) :
    (A ++ B).getLast? = some e := by simp [List.getLast?_append, h]

theorem Placed.back_last {K : Kd V} {r e : V} {S Y : Set V} (h : Placed G K r e S Y) :
    K.back.getLast? = some e := by
  have := h.last
  cases K with
  | t1 pre D suf => exact last_append this
  | t2 pre x y b D u v1 v2 suf => exact last_append (last_append (A := [x, y]) this)

theorem Placed.back_head {K : Kd V} {r e : V} {S Y : Set V} (h : Placed G K r e S Y) :
    K.back.head? = some r := by
  have := h.head
  cases K with
  | t1 pre D suf => simp only [Kd.pre] at this; simp [Kd.back, List.head?_append, this]
  | t2 pre x y b D u v1 v2 suf =>
    simp only [Kd.pre] at this; simp [Kd.back, List.head?_append, this]

/-- Prepending a bridge that can be continued into the set containing the block. -/
theorem placed_prep {K : Kd V} {L : List V} {s e : V} {S X' Y : Set V} {r : V}
    (h : Placed G K s e S Y) (hL : Cont G (L ++ [s]) S) (hY : Y ⊆ S)
    (hr : (L ++ [s]).head? = some r) (hLX : ∀ v ∈ L ++ [s], v = r ∨ v ∈ X') (hS : S ⊆ X') :
    Placed G (K.prep L) r e X' Y := by
  obtain ⟨g1, g2, L', s', g3, g4, g5⟩ := hL
  obtain ⟨rfl, he⟩ := List.append_inj' g3 rfl
  have hLS : ∀ c ∈ L, ∀ d ∈ S, ¬ G.Adj c d ∧ c ≠ d := fun c hc d hd =>
    ⟨g5 c hc d hd, fun e => g2 c (by simp [hc]) (e ▸ hd)⟩
  have key : ∀ pre Z : List V, pre.head? = some s → Ind G (pre ++ Z) →
      (∀ v ∈ pre ++ Z, v = s ∨ v ∈ S) → Ind G ((L ++ pre) ++ Z) := by
    intro pre Z hp hI hm
    cases pre with
    | nil => simp at hp
    | cons z pre =>
      obtain rfl : z = s := by simpa using hp
      have : (L ++ z :: pre) ++ Z = L ++ z :: (pre ++ Z) := by simp
      rw [this, ind_join]
      refine ⟨g1, hI, fun c hc d hd => hLS c hc d ?_⟩
      refine (hm d (by simp at hd ⊢; tauto)).resolve_left ?_
      rintro rfl
      exact (List.nodup_cons.1 hI.pth.2).1 hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.sees⟩
  · have hm := h.mem
    have hh := h.head
    have ho := h.ok
    cases K with
    | t1 pre D suf =>
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ho
      exact ⟨by simp [o1], o2, o3,
        key pre suf hh o4 (fun v hv => hm v (by simp [Kd.verts] at hv ⊢; tauto)),
        key pre D hh o5 (fun v hv => hm v (by simp [Kd.verts] at hv ⊢; tauto)), o6⟩
    | t2 pre x y b D u v1 v2 suf =>
      obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := ho
      have hk : ∀ p q, p ∈ (Kd.t2 pre x y b D u v1 v2 suf).verts →
          q ∈ (Kd.t2 pre x y b D u v1 v2 suf).verts →
          Ind G (pre ++ p :: q :: suf) → Ind G ((L ++ pre) ++ p :: q :: suf) := by
        intro p q hp hq hI
        refine key pre _ hh hI (fun v hv => ?_)
        rcases List.mem_append.1 hv with h | h
        · exact hm v (List.mem_append_left _ (List.mem_append_left _ h))
        · rcases List.mem_cons.1 h with rfl | h
          · exact hm v hp
          · rcases List.mem_cons.1 h with rfl | h
            · exact hm v hq
            · exact hm v (List.mem_append_right _ h)
      refine ⟨by simp [o1], o2, o3, hk x y (by simp [Kd.verts]) (by simp [Kd.verts]) o4, hk b y (by simp [Kd.verts]) (by simp [Kd.verts]) o5,
        o6, ?_, o8, hk b v1 (by simp [Kd.verts]) (by simp [Kd.verts]) o9, hk u v2 (by simp [Kd.verts]) (by simp [Kd.verts]) o10, o11⟩
      intro c hc d hd
      rcases List.mem_append.1 hc with hc | hc
      · refine hLS c hc d ((hm d (by simp [Kd.verts, hd])).resolve_left ?_)
        exact fun e => (o7 s (List.mem_of_mem_head? hh) d hd).2 e.symm
      · exact o7 c hc d hd
  · rw [Kd.pre_prep]
    have := h.head
    cases hp : K.pre with
    | nil => rw [hp] at this; simp at this
    | cons z pre =>
      rw [hp] at this
      obtain rfl : z = s := by simpa using this
      rw [show L ++ z :: pre = (L ++ [z]) ++ pre by simp, List.head?_append, hr]; rfl
  · rw [Kd.suf_prep]; exact h.last
  all_goals
    rw [Kd.verts_prep]
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
  · exact hLX v (by simp [hv])
  · rcases h.mem v hv with rfl | hv
    · exact hLX v (by simp)
    · exact Or.inr (hS hv)
  · exact fun hY' => g2 v (by simp [hv]) (hY hY')
  · exact h.nY v hv
  · exact fun _ s hs => g5 v hv s (hY hs)
  · exact h.miss v hv

/-- A block together with its place in the chain. -/
structure Blk (V : Type*) where
  r : V
  e : V
  f : V
  X : Set V
  Y : Set V
  K : Kd V
  ent : List V

/-- `r` starts the block, `X` is the reservoir seen from `r`, `Y ⊆ X` the one seen from the end `e`,
`f` is a parent of `r` that misses `Y`, and `ent` is the final part of the chordless route
starting at the last neighbour of `f`. -/
structure Blk.Good (G : SimpleGraph V) (A H : Set V) (b : Blk V) : Prop where
  placed : Placed G b.K b.r b.e b.X b.Y
  YX : b.Y ⊆ b.X
  rX : b.r ∉ b.X
  rH : b.r ∈ H
  XH : b.X ⊆ H
  eX : b.e ∈ b.X
  fr : G.Adj b.f b.r
  fA : b.f ∉ A
  fH : b.f ∉ H
  fs : Sees G b.f A
  fY : Miss G b.f b.Y
  fe : ¬ G.Adj b.f b.e
  ent : ∃ z B, b.ent = z :: B ∧ G.Adj b.f z ∧ (∀ v ∈ B, ¬ G.Adj b.f v)
  entI : Ind G b.ent
  entL : b.ent.getLast? = some b.e
  entB : ∀ v ∈ b.ent, v ∈ b.K.back

/-- Chromatic number that suffices for a chain of `N` blocks. -/
def Lb (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => big (Lb t N) t + t

theorem step {A H X : Set V} {r : V} {t c : ℕ} (hN : ∀ v, Colb G {w | G.Adj v w} t)
    (hp : ∀ u ∈ H, ∃ p, p ∉ A ∧ p ∉ H ∧ G.Adj p u ∧ Sees G p A) (hr : r ∈ H) (hXH : X ⊆ H)
    (hX : Conn G X) (hrX : r ∉ X) (hs : Sees G r X) (h : ¬ Colb G X (big c t + t)) :
    ∃ b : Blk V, b.Good G A H ∧ b.r = r ∧ b.X = X ∧ Conn G b.Y ∧ ¬ Colb G b.Y c ∧ b.e ∈ H ∧
      b.e ∉ b.Y ∧ Sees G b.e b.Y := by
  obtain ⟨f, f1, f2, f3, f4⟩ := hp r hr
  obtain ⟨Y1, k1, k2, k3, L1, k4, k5, k6⟩ := bridge hX hrX hs h (hN f)
  obtain ⟨g1, g2, L, s, rfl, g4, g5⟩ := id k4
  obtain ⟨K, e, Y, p1, p2, p3, p4⟩ := path_lemma k2 (g2 s (by simp)) g4 hN k3
  have hpl : Placed G (K.prep L) r e X Y := placed_prep p1 k4 p2 k5 k6 (fun v hv => (k1 hv).1)
  -- the last neighbour of `f`
  obtain ⟨A0, z, B, hz1, hz2, hz3⟩ := split_suffix (fun v => G.Adj f v) (l := L ++ [s]) (c := 1)
    le_rfl (List.countP_pos_iff.2 ⟨r, List.mem_of_mem_head? k5, by simpa using f3⟩)
  rw [List.countP_cons] at hz3
  simp only [hz2, decide_true, ite_true] at hz3
  have hz4 : B.countP (fun b => decide (G.Adj f b)) = 0 := by omega
  simp only [List.countP_eq_zero, decide_eq_true_eq] at hz4
  obtain ⟨T, hT⟩ : ∃ T, K.back = s :: T := by
    have := p1.back_head
    cases hK : K.back with
    | nil => rw [hK] at this; simp at this
    | cons a T => rw [hK] at this; exact ⟨T, by rw [show a = s by simpa using this]⟩
  have hb : (K.prep L).back = A0 ++ (z :: B ++ T) := by
    rw [Kd.back_prep, hT, show L ++ s :: T = (L ++ [s]) ++ T by simp, hz1]; simp
  have hTY : ∀ v ∈ T, v ∈ Y1 := by
    intro v hv
    refine (p1.mem v (K.back_sub v (by rw [hT]; simp [hv]))).resolve_left ?_
    rintro rfl
    have := p1.ok.back.pth.2
    rw [hT] at this
    exact (List.nodup_cons.1 this).1 hv
  have heT : e ∈ Y1 := by
    have h1 := p1.back_last
    have h2 : e ∈ K.verts := K.back_sub e (List.mem_of_getLast? h1)
    have h3 : e ∈ s :: T := hT ▸ List.mem_of_getLast? h1
    rcases List.mem_cons.1 h3 with rfl | h3
    · exfalso
      have hsuf : e ∈ K.suf := List.mem_of_getLast? p1.last
      have hpre : e ∈ K.pre := List.mem_of_mem_head? p1.head
      have hnd := p1.ok.back.pth.2
      cases K with
      | t1 pre D suf => exact (List.nodup_append.1 hnd).2.2 e hpre e hsuf rfl
      | t2 pre x y b D u v1 v2 suf =>
        exact (List.nodup_append.1 hnd).2.2 e hpre e (by simp [Kd.suf] at hsuf ⊢; tauto) rfl
    · exact hTY e h3
  refine ⟨⟨r, e, f, X, Y, K.prep L, z :: B ++ T⟩, ⟨hpl, fun v hv => (k1 (p2 hv)).1, hrX, hr, hXH, (k1 heT).1,
    f3, f1, f2, f4, fun v hv => (k1 (p2 hv)).2, (k1 heT).2, ⟨z, B ++ T, rfl, hz2, ?_⟩, ?_, ?_, ?_⟩, rfl, rfl, p3, p4,
    hXH (k1 heT).1, ?_, p1.sees⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hz4 v hv
    · exact (k1 (hTY v hv)).2
  · have := hpl.ok.back
    rw [hb] at this
    exact this.right
  · have := hpl.back_last
    rw [hb] at this
    show (z :: B ++ T).getLast? = some e
    rw [List.getLast?_append] at this
    cases hq : (z :: B ++ T).getLast? with
    | none => simp at hq
    | some w => rw [hq] at this; simpa using this
  · intro v hv
    show v ∈ (K.prep L).back
    rw [hb]; exact List.mem_append_right _ hv
  · exact p1.nY e (K.back_sub e (List.mem_of_getLast? p1.back_last))

/-- A chain of `N` blocks. -/
structure Chn (G : SimpleGraph V) (A H : Set V) (N : ℕ) (b : ℕ → Blk V) : Prop where
  good : ∀ i < N, (b i).Good G A H
  link : ∀ i < N, (b i).e = (b (i + 1)).r ∧ (b i).Y = (b (i + 1)).X

theorem chain_exists {A H : Set V} {t : ℕ} (hN : ∀ v, Colb G {w | G.Adj v w} t)
    (hp : ∀ u ∈ H, ∃ p, p ∉ A ∧ p ∉ H ∧ G.Adj p u ∧ Sees G p A) (N : ℕ) :
    ∀ (r : V) (X : Set V), r ∈ H → X ⊆ H → Conn G X → r ∉ X → Sees G r X →
      ¬ Colb G X (Lb t N) → ∃ b, Chn G A H N b ∧ (b 0).r = r ∧ (b 0).X = X := by
  induction N with
  | zero =>
    intro r X _ _ _ _ _ _
    exact ⟨fun _ => ⟨r, r, r, X, X, .t1 [] [] [], []⟩, ⟨by simp, by simp⟩, rfl, rfl⟩
  | succ N ih =>
    intro r X h1 h2 h3 h4 h5 h6
    obtain ⟨b0, g1, rfl, rfl, g4, g5, g6, g7, g8⟩ := step hN hp h1 h2 h3 h4 h5 h6
    obtain ⟨b, c1, c2, c3⟩ := ih b0.e b0.Y g6 (g1.YX.trans h2) g4 g7 g8 g5
    refine ⟨fun i => Nat.casesOn i b0 b, ⟨?_, ?_⟩, rfl, rfl⟩
    · intro i hi
      cases i with
      | zero => exact g1
      | succ i => exact c1.good i (by omega)
    · intro i hi
      cases i with
      | zero => exact ⟨c2.symm, c3.symm⟩
      | succ i => exact c1.link i (by omega)

/-! ### Counting blocks in windows -/

/-- Number of indices in `[i, i+n)` satisfying `p`. -/
noncomputable def cnt (p : ℕ → Prop) (i n : ℕ) : ℕ := (List.range' i n).countP fun m => decide (p m)

theorem cnt_add (p : ℕ → Prop) (i a b : ℕ) : cnt p i (a + b) = cnt p i a + cnt p (i + a) b := by
  unfold cnt
  rw [← List.countP_append]
  congr 1
  simp
theorem cnt_one (p : ℕ → Prop) (i : ℕ) : cnt p i 1 = if p i then 1 else 0 := by
  simp [cnt, List.countP_cons]
@[simp] theorem cnt_zero (p : ℕ → Prop) (i : ℕ) : cnt p i 0 = 0 := by simp [cnt]

theorem cnt_mono (p : ℕ → Prop) {i n i' n' : ℕ} (h : i ≤ i') (h' : i' + n' ≤ i + n) :
    cnt p i' n' ≤ cnt p i n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h'
  have : n = a + (n' + c) := by omega
  subst this
  rw [cnt_add, cnt_add]; omega

/-- Few bad indices leave a long window without any. -/
theorem thin (p : ℕ → Prop) (M : ℕ) (K : ℕ) : ∀ i, cnt p i (M * K) < K →
    ∃ i', i ≤ i' ∧ i' + M ≤ i + M * K ∧ ∀ m, i' ≤ m → m < i' + M → ¬ p m := by
  induction K with
  | zero => intro i h; omega
  | succ K ih =>
    intro i h
    by_cases h0 : ∃ m, i ≤ m ∧ m < i + M ∧ p m
    · obtain ⟨m, h1, h2, h3⟩ := h0
      have h4 : 1 ≤ cnt p i M := by
        have := cnt_mono p (i := i) (n := M) (i' := m) (n' := 1) h1 (by omega)
        rwa [cnt_one, ite_eq_left h3] at this
      have e : M * (K + 1) = M + M * K := by ring
      rw [e, cnt_add] at h
      obtain ⟨i', k1, k2, k3⟩ := ih (i + M) (by omega)
      exact ⟨i', by omega, by omega, k3⟩
    · push Not at h0
      refine ⟨i, le_rfl, ?_, h0⟩
      have e : M * (K + 1) = M + M * K := by ring
      omega

theorem thin_list (K M : ℕ) (ps : List (ℕ → Prop)) : ∀ i,
    (∀ p ∈ ps, cnt p i (M * K ^ ps.length) < K) →
    ∃ i', i ≤ i' ∧ i' + M ≤ i + M * K ^ ps.length ∧
      ∀ p ∈ ps, ∀ m, i' ≤ m → m < i' + M → ¬ p m := by
  induction ps with
  | nil => intro i _; exact ⟨i, le_rfl, by simp, by simp⟩
  | cons p ps ih =>
    intro i h
    have e : M * K ^ (p :: ps).length = (M * K ^ ps.length) * K := by
      rw [List.length_cons, pow_succ]; ring
    rw [e] at h ⊢
    obtain ⟨i1, a1, a2, a3⟩ := thin p _ K i (h p (by simp))
    obtain ⟨i2, b1, b2, b3⟩ := ih i1 fun q hq =>
      (cnt_mono q a1 a2).trans_lt (h q (List.mem_cons_of_mem _ hq))
    refine ⟨i2, by omega, by omega, ?_⟩
    intro q hq m h1 h2
    rcases List.mem_cons.1 hq with rfl | hq
    · exact a3 m (by omega) (by omega)
    · exact b3 q hq m h1 h2

theorem cnt_first (p : ℕ → Prop) (c n : ℕ) : ∀ i, c + 1 ≤ cnt p i n →
    ∃ j m, i ≤ j ∧ j + 1 + m = i + n ∧ p j ∧ c ≤ cnt p (j + 1) m := by
  induction n with
  | zero => intro i h; simp at h
  | succ n ih =>
    intro i h
    by_cases h0 : p i
    · rw [Nat.add_comm n 1, cnt_add, cnt_one, ite_eq_left h0] at h
      exact ⟨i, n, le_rfl, by omega, h0, by omega⟩
    · rw [Nat.add_comm n 1, cnt_add, cnt_one, ite_eq_right h0] at h
      obtain ⟨j, m, h1, h2, h3, h4⟩ := ih (i + 1) (by omega)
      exact ⟨j, m, by omega, by omega, h3, h4⟩

theorem cnt_last (p : ℕ → Prop) (c n : ℕ) (i : ℕ) : c + 1 ≤ cnt p i n →
    ∃ m, m < n ∧ p (i + m) ∧ c ≤ cnt p i m := by
  induction n with
  | zero => intro h; simp at h
  | succ n ih =>
    intro h
    rw [cnt_add, cnt_one] at h
    by_cases h0 : p (i + n)
    · rw [ite_eq_left h0] at h; exact ⟨n, by omega, h0, by omega⟩
    · rw [ite_eq_right h0] at h
      obtain ⟨m, h1, h2, h3⟩ := ih (by omega)
      exact ⟨m, by omega, h2, h3⟩

end ExactChords
