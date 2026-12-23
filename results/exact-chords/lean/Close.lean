import Routes

/-! Routes along the chain, and cycles closed through one parent or two parents. -/
namespace ExactChords
open Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `L` is a path in `W` ending at `e`, whose other vertices avoid and miss `Y`. -/
structure Sg (G : SimpleGraph V) (W : Set V) (e : V) (Y : Set V) (L : List V) : Prop where
  pth : Pth G L
  mem : ∀ v ∈ L, v ∈ W
  P : ∃ P, L = P ++ [e] ∧ ∀ v ∈ P, v ∉ Y ∧ Miss G v Y

theorem glue {W X' : Set V} {r : V} {L R : List V} (hL : Sg G W r X' L) (hR : Pth G R)
    (hh : R.head? = some r) (hm : ∀ v ∈ R, v = r ∨ v ∈ X') :
    ∃ P, L = P ++ [r] ∧ Pth G (P ++ R) ∧ (P ++ R).head? = L.head? ∧
      (∀ v ∈ P, v ∉ X' ∧ Miss G v X') ∧
      ∀ Z w1 w2, Wt G Z L w1 → Wt G Z R w2 → X G Z [r] = 0 → Wt G Z (P ++ R) (w1 + w2) := by
  obtain ⟨P, rfl, hP⟩ := hL.P
  cases R with
  | nil => simp at hh
  | cons z Q =>
    obtain rfl : z = r := by simpa using hh
    have hQ : ∀ v ∈ Q, v ∈ X' := by
      intro v hv
      refine (hm v (by simp [hv])).resolve_left ?_
      rintro rfl
      exact (List.nodup_cons.1 hR.2).1 hv
    refine ⟨P, rfl, ?_, ?_, hP, ?_⟩
    · have h1 := pth_append.1 hL.pth
      rw [pth_append]
      refine ⟨h1.1, hR, ?_, ?_⟩
      · intro x hx y hy; exact h1.2.2.1 x hx y (by simpa using hy)
      · intro x hx y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h1.2.2.2 x hx y (by simp)
        · exact fun e => (hP x hx).1 (e ▸ hQ y hy)
    · cases P <;> simp
    · intro Z w1 w2 h1 h2 h3
      refine wt_join h1 h2 h3 (X_eq_zero.2 fun a ha b hb => (hP a ha).2 b (hQ b hb))

theorem glue_sg {W X' Y : Set V} {r e : V} {L R : List V} (hL : Sg G W r X' L)
    (hR : Sg G (insert r X') e Y R) (hh : R.head? = some r) (hY : Y ⊆ X')
    (hW : insert r X' ⊆ W) :
    ∃ L', Sg G W e Y L' ∧ L'.head? = L.head? ∧
      ∀ Z w1 w2, Wt G Z L w1 → Wt G Z R w2 → X G Z [r] = 0 → Wt G Z L' (w1 + w2) := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := glue hL hR.pth hh hR.mem
  obtain ⟨P2, h6, h7⟩ := hR.P
  refine ⟨P ++ R, ⟨h2, ?_, P ++ P2, by rw [h6]; simp, ?_⟩, h3, h5⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hL.mem v (by rw [h1]; simp [hv])
    · exact hW (hR.mem v hv)
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact ⟨fun h => (h4 v hv).1 (hY h), fun s hs => (h4 v hv).2 s (hY hs)⟩
    · exact h7 v hv

theorem to_sg {K : Kd V} {r e : V} {X' Y : Set V} {L : List V} (h : Placed G K r e X' Y)
    (hL : Pth G L) (hm : ∀ v ∈ L, v ∈ K.verts) (hl : L.getLast? = some e) :
    Sg G (insert r X') e Y L := by
  refine ⟨hL, fun v hv => h.mem v (hm v hv), ?_⟩
  rcases L.eq_nil_or_concat with rfl | ⟨P, z, h1⟩
  · simp at hl
  · have h1 : L = P ++ [z] := by simpa using h1
    subst h1
    obtain rfl : z = e := by simpa using hl
    refine ⟨P, rfl, fun v hv => ⟨h.nY v (hm v (by simp [hv])), h.miss v (hm v (by simp [hv])) ?_⟩⟩
    exact (pth_append.1 hL).2.2.2 v hv z (by simp)

def OF (G : SimpleGraph V) (Z : List V) (b : Blk V) (w : ℕ) : Prop :=
  ∃ L, Sg G (insert b.r b.X) b.e b.Y L ∧ L.head? = some b.r ∧ Wt G Z L w
def LE (G : SimpleGraph V) (Z : List V) (b : Blk V) (g : V) (w : ℕ) : Prop :=
  ∃ L, Sg G (insert b.r b.X) b.e b.Y L ∧ (∃ z, L.head? = some z ∧ G.Adj g z) ∧ Wt G Z L w
def RE (G : SimpleGraph V) (Z : List V) (b : Blk V) (g : V) (w : ℕ) : Prop :=
  ∃ L, Pth G L ∧ (∀ v ∈ L, v = b.r ∨ v ∈ b.X) ∧ L.head? = some b.r ∧
    (∃ z, L.getLast? = some z ∧ G.Adj g z) ∧ (∀ v ∈ L, v ∉ b.Y ∧ Miss G v b.Y) ∧ Wt G Z L w

def Clean (G : SimpleGraph V) (Z : List V) (b : Blk V) : Prop := X G Z b.K.frame = 0
def IsT1 : Kd V → Prop
  | .t1 _ _ _ => True
  | .t2 _ _ _ _ _ _ _ _ _ => False

section block
variable {A H : Set V} {b : Blk V} (hb : b.Good G A H)
include hb

theorem r_frame : b.r ∈ b.K.frame :=
  b.K.back_frame _ (List.mem_of_mem_head? hb.placed.back_head)
theorem e_frame : b.e ∈ b.K.frame :=
  b.K.back_frame _ (List.mem_of_getLast? hb.placed.back_last)
theorem r_clean {Z : List V} (h : Clean G Z b) : X G Z [b.r] = 0 :=
  x_sub h (by simpa using r_frame hb)
theorem e_clean {Z : List V} (h : Clean G Z b) : X G Z [b.e] = 0 :=
  x_sub h (by simpa using e_frame hb)

theorem of_zero {Z : List V} (h : Clean G Z b) : OF G Z b 0 := by
  have h1 := hb.placed.back_last
  have h2 : b.K.back ≠ [] := by intro h; rw [h] at h1; simp at h1
  refine ⟨b.K.back, to_sg hb.placed hb.placed.ok.back.pth b.K.back_sub h1, hb.placed.back_head, ?_⟩
  have := ind_wt (Z := Z) hb.placed.ok.back h2
  rwa [x_sub h b.K.back_frame] at this

theorem of_t1 {Z : List V} (h : Clean G Z b) (ht : IsT1 b.K) : OF G Z b (X G Z b.K.D + 1) := by
  have hp := hb.placed
  unfold Clean at h
  cases hK : b.K with
  | t2 => rw [hK] at ht; exact ht.elim
  | t1 pre D suf =>
    rw [hK] at h hp
    obtain ⟨h1, h2⟩ := t1_full hp.ok Z h
    have hh : pre.head? = some b.r := hp.head
    refine ⟨_, to_sg hp h1 (fun v hv => by simpa [Kd.verts] using hv) (last_append hp.last), ?_, h2⟩
    simp [List.head?_append, hh]

theorem of_t2_three {Z : List V} (h : Clean G Z b) (ht : ¬ IsT1 b.K) : OF G Z b 3 := by
  have hp := hb.placed
  unfold Clean at h
  cases hK : b.K with
  | t1 => rw [hK] at ht; exact absurd trivial ht
  | t2 pre x y c D u v1 v2 suf =>
    rw [hK] at h hp
    obtain ⟨h1, h2⟩ := t2_three hp.ok Z h
    have hh : pre.head? = some b.r := hp.head
    refine ⟨_, to_sg hp h1 (fun v hv => ?_) (last_append (last_append hp.last)), ?_, h2⟩
    · simp [Kd.verts] at hv ⊢; tauto
    · simp [List.head?_append, hh]

theorem of_t2_two {Z : List V} (h : Clean G Z b) (ht : ¬ IsT1 b.K) :
    OF G Z b (X G Z b.K.D + 2) := by
  have hp := hb.placed
  unfold Clean at h
  cases hK : b.K with
  | t1 => rw [hK] at ht; exact absurd trivial ht
  | t2 pre x y c D u v1 v2 suf =>
    rw [hK] at h hp
    obtain ⟨h1, h2⟩ := t2_two hp.ok Z h
    have hh : pre.head? = some b.r := hp.head
    refine ⟨_, to_sg hp h1 (fun v hv => ?_) (last_append (last_append hp.last)), ?_, h2⟩
    · simp [Kd.verts] at hv ⊢; tauto
    · simp [List.head?_append, hh]

theorem le_t1 {Z : List V} (h : Clean G Z b) (ht : IsT1 b.K) (g : V) {c : ℕ} (h1 : 1 ≤ c)
    (h2 : c ≤ X G [g] b.K.D) : ∃ B, X G [g] B = c ∧ (∀ f, X G [f] B ≤ X G [f] b.K.D) ∧
      LE G Z b g (X G Z B) := by
  have hp := hb.placed
  unfold Clean at h
  cases hK : b.K with
  | t2 => rw [hK] at ht; exact ht.elim
  | t1 pre D suf =>
    rw [hK] at h hp h2
    rw [X_count] at h2
    obtain ⟨F, z, B, hD, hz, hc⟩ := split_suffix (fun v => G.Adj g v) h1 h2
    replace hD : D = F ++ z :: B := hD
    obtain ⟨k1, k2⟩ := t1_left hp.ok Z h hD
    refine ⟨z :: B, by rw [X_count]; exact hc, fun f => ?_, _, to_sg hp k1 (fun v hv => ?_)
      (last_append hp.last), ⟨z, rfl, hz⟩, k2⟩
    · show _ ≤ X G [f] D
      rw [hD, X_append_right]; omega
    · simp only [Kd.verts, hD, List.mem_append, List.mem_cons] at hv ⊢; tauto

theorem re_miss {L : List V} (h1 : ∀ v ∈ L, v ∈ b.K.verts) (h2 : b.e ∉ L) :
    (∀ v ∈ L, v = b.r ∨ v ∈ b.X) ∧ ∀ v ∈ L, v ∉ b.Y ∧ Miss G v b.Y :=
  ⟨fun v hv => hb.placed.mem v (h1 v hv), fun v hv =>
    ⟨hb.placed.nY v (h1 v hv), hb.placed.miss v (h1 v hv) fun e => h2 (e ▸ hv)⟩⟩

theorem re_t1 {Z : List V} (h : Clean G Z b) (ht : IsT1 b.K) (g : V) {c : ℕ} (h1 : 1 ≤ c)
    (h2 : c ≤ X G [g] b.K.D) : ∃ B, X G [g] B = c ∧ (∀ f, X G [f] B ≤ X G [f] b.K.D) ∧
      RE G Z b g (X G Z B) := by
  have hp := hb.placed
  have hq := fun L : List V => re_miss hb (L := L)
  unfold Clean at h
  cases hK : b.K with
  | t2 => rw [hK] at ht; exact ht.elim
  | t1 pre D suf =>
    rw [hK] at h hp h2 hq
    rw [X_count] at h2
    obtain ⟨F, z, B, hD, hz, hc⟩ := split_prefix (fun v => G.Adj g v) h1 h2
    replace hD : D = F ++ z :: B := hD
    obtain ⟨k1, k2, k3⟩ := t1_right hp.ok Z h hD
    have hh : pre.head? = some b.r := hp.head
    have he : b.e ∈ suf := List.mem_of_getLast? hp.last
    obtain ⟨q1, q2⟩ := hq (pre ++ (F ++ [z]))
      (fun v hv => by simp only [Kd.verts, hD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto) (fun h => k3 _ h he)
    refine ⟨F ++ [z], by rw [X_count]; exact hc, fun f => ?_, _, k1, q1, ?_, ⟨z, ?_, hz⟩, q2, k2⟩
    · show _ ≤ X G [f] D
      rw [hD, show F ++ z :: B = (F ++ [z]) ++ B by simp, X_append_right _ (F ++ [z])]; omega
    · simp [List.head?_append, hh]
    · rw [← List.append_assoc, List.getLast?_concat]

theorem le_t2 {g : V} (h : Clean G [g] b) (ht : ¬ IsT1 b.K) (h2 : 1 ≤ X G [g] b.K.D) :
    ∃ s ≤ 1, ∀ w, (w = 0 ∨ w = 1 + s) → LE G [g] b g (1 + w) := by
  have hp := hb.placed
  unfold Clean at h
  cases hK : b.K with
  | t1 => rw [hK] at ht; exact absurd trivial ht
  | t2 pre x y c D u v1 v2 suf =>
    rw [hK] at h hp h2
    rw [X_count] at h2
    obtain ⟨F, z, B, hD, hz, hc⟩ := split_prefix (fun v => G.Adj g v) le_rfl h2
    replace hD : D = F ++ z :: B := hD
    have hD' : D = (F ++ [z]) ++ B := by simpa using hD
    refine ⟨_, (t2_cut hp.ok hD' (by simp)).2.2.1, ?_⟩
    intro w hw
    obtain ⟨L, k1, k2, k3, k4⟩ := t2_left hp.ok [g] h hD' (by simp) w hw
    rw [X_count, hc] at k4
    have hl : L.getLast? = some b.e := k3.trans hp.last
    refine ⟨_, to_sg hp k1 (fun v hv => ?_) (last_append hl), ⟨z, by simp, hz⟩, k4⟩
    rcases List.mem_append.1 hv with hv | hv
    · simp only [Kd.verts, hD, List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at hv ⊢; tauto
    · exact Kd.frame_verts _ v (k2 v hv)

theorem re_t2 {g : V} (h : Clean G [g] b) (ht : ¬ IsT1 b.K) (h2 : 1 ≤ X G [g] b.K.D) :
    ∃ s ≤ 1, ∀ w, (w = 0 ∨ w = 1 + s) → RE G [g] b g (1 + w) := by
  have hp := hb.placed
  have hq := fun L : List V => re_miss hb (L := L)
  unfold Clean at h
  cases hK : b.K with
  | t1 => rw [hK] at ht; exact absurd trivial ht
  | t2 pre x y c D u v1 v2 suf =>
    rw [hK] at h hp h2 hq
    rw [X_count] at h2
    obtain ⟨F, z, B, hD, hz, hc⟩ := split_prefix (fun v => G.Adj g v) le_rfl h2
    replace hD : D = F ++ z :: B := hD
    have hD' : D = (F ++ [z]) ++ B := by simpa using hD
    refine ⟨_, (t2_cut hp.ok hD' (by simp)).2.2.1, ?_⟩
    intro w hw
    obtain ⟨L, k1, k2, k4⟩ := t2_right hp.ok [g] h hD' (by simp) w hw
    rw [X_count, hc] at k4
    have hh : pre.head? = some b.r := hp.head
    have he : b.e ∈ suf := List.mem_of_getLast? hp.last
    have n := t2_ne hp.ok
    have hmem : ∀ v ∈ pre ++ L ++ (F ++ [z]), v ∈ pre ∨ (v = x ∨ v = y ∨ v = c) ∨ v ∈ D := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · rcases List.mem_append.1 hv with hv | hv
        · exact Or.inl hv
        · exact Or.inr (Or.inl (k2 v hv))
      · exact Or.inr (Or.inr (by rw [hD']; exact List.mem_append_left _ hv))
    obtain ⟨q1, q2⟩ := hq (pre ++ L ++ (F ++ [z])) (fun v hv => by
        have := hmem v hv; simp [Kd.verts]; tauto) (fun h => by
        have ne := n.2.1 _ he
        rcases hmem _ h with h | (h | h | h) | h
        · exact (n.1 _ h).2.2.2.2.2.2.2 he
        · exact ne.1 h
        · exact ne.2.1 h
        · exact ne.2.2.1 h
        · exact ne.2.2.2.2.2.2 h)
    refine ⟨_, k1, q1, ?_, ⟨z, ?_, hz⟩, q2, k4⟩
    · simp [List.head?_append, hh]
    · rw [← List.append_assoc, List.getLast?_concat]
end block

/-- A cycle through one outside vertex. -/
theorem cyc_via {g : V} {P : List V} {k : ℕ} (h : Pth G P) (hg : g ∉ P) (h2 : 2 ≤ P.length)
    (hh : ∃ z, P.head? = some z ∧ G.Adj g z) (hl : ∃ z, P.getLast? = some z ∧ G.Adj g z)
    (hw : Wt G [g] P (k + 2)) : HasCyc G k := by
  obtain ⟨z, hz, hgz⟩ := hh
  obtain ⟨z', hz', hgz'⟩ := hl
  refine ⟨[g] ++ P, by simp; omega, ?_, ?_, ?_⟩
  · rw [pth_append]
    refine ⟨pth_single g, h, ?_, ?_⟩
    · intro x hx y hy
      rw [hz] at hy
      obtain rfl : g = x := by simpa using hx
      obtain rfl : z = y := by simpa using hy
      exact hgz
    · intro x hx y hy e
      rw [List.mem_singleton.1 hx] at e
      exact hg (e ▸ hy)
  · intro x hx y hy
    rw [last_append hz'] at hy
    obtain rfl : g = x := by simpa using hx
    obtain rfl : z' = y := by simpa using hy
    exact hgz'.symm
  · unfold Wt at hw
    rw [E_append, E_single]
    simp only [List.length_append, List.length_singleton]
    omega

/-- A vertex off an induced path has at most `k+1` neighbours on it. -/
theorem offpath {g : V} {L : List V} {k : ℕ} (hk : ¬ HasCyc G k) (h : Ind G L) (hg : g ∉ L) :
    X G [g] L ≤ k + 1 := by
  by_contra hlt
  rw [X_count] at hlt
  obtain ⟨A, z, B, rfl, hz, hc⟩ := split_suffix (fun v => G.Adj g v) (l := L) (c := k + 2)
    (by omega) (by omega)
  obtain ⟨C, w, D, hB, hw, hc'⟩ := split_prefix (fun v => G.Adj g v) (l := z :: B) (c := k + 2)
    (by omega) hc.ge
  have hI : Ind G (C ++ [w]) := by
    have h1 := h.right
    rw [hB, show C ++ w :: D = (C ++ [w]) ++ D by simp] at h1
    exact h1.left
  cases C with
  | nil => simp [List.countP_cons] at hc'; split at hc' <;> omega
  | cons z' C =>
    obtain rfl : z = z' := by simpa using congrArg List.head? hB
    refine hk (cyc_via hI.pth ?_ (by simp) ⟨z, rfl, hz⟩ ⟨w, by rw [List.getLast?_concat], hw⟩ ?_)
    · intro hm
      refine hg (List.mem_append_right _ ?_)
      rw [hB]; simp at hm ⊢; tauto
    · have := ind_wt (Z := [g]) hI (by simp)
      rwa [X_count, hc'] at this

section chain
variable {A H : Set V} {N : ℕ} {b : ℕ → Blk V} (c : Chn G A H N b)
include c

theorem X_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) : (b j).X ⊆ (b i).X := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [← (c.link j (by omega)).2]
    exact (c.good j (by omega)).YX.trans (ih (by omega))

theorem r_mem {i j : ℕ} (h : i < j) (hj : j ≤ N) : (b j).r ∈ (b i).X := by
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← (c.link j (by omega)).1]
  exact X_mono c (by omega) (by omega) (c.good j (by omega)).eX

theorem W_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) :
    insert (b j).r (b j).X ⊆ insert (b i).r (b i).X := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · rintro v (rfl | hv)
    · exact Or.inr (r_mem c h hj)
    · exact Or.inr (X_mono c h.le hj hv)

theorem W_H {i : ℕ} (hi : i < N) : insert (b i).r (b i).X ⊆ H := by
  rintro v (rfl | hv)
  · exact (c.good i hi).rH
  · exact (c.good i hi).XH hv

omit c in
theorem sg_start {i : ℕ} : Sg G (insert (b i).r (b i).X) (b i).r (b i).X [(b i).r] :=
  ⟨pth_single _, by simp, [], rfl, by simp⟩

theorem ext_block {i m : ℕ} (him : i ≤ m) (hm : m < N) {L R : List V}
    (hL : Sg G (insert (b i).r (b i).X) (b m).r (b m).X L)
    (hR : Sg G (insert (b m).r (b m).X) (b m).e (b m).Y R) (hh : R.head? = some (b m).r) :
    ∃ L', Sg G (insert (b i).r (b i).X) (b (m + 1)).r (b (m + 1)).X L' ∧ L'.head? = L.head? ∧
      ∀ Z w1 w2, Wt G Z L w1 → Wt G Z R w2 → X G Z [(b m).r] = 0 → Wt G Z L' (w1 + w2) := by
  obtain ⟨h1, h2⟩ := c.link m hm
  rw [← h1, ← h2]
  exact glue_sg hL hR hh (c.good m hm).YX (W_mono c him hm.le)

/-- Along a window, prescribed weights can be collected in blocks that offer them. -/
theorem reach (Z : List V) (S : ℕ → Prop) (i n : ℕ) (hn : i + n ≤ N)
    (hr : ∀ m, i ≤ m → m ≤ i + n → X G Z [(b m).r] = 0)
    (h0 : ∀ m, i ≤ m → m < i + n → OF G Z (b m) 0) : ∀ ws : List ℕ,
    (∀ m, i ≤ m → m < i + n → S m → ∀ w ∈ ws, OF G Z (b m) w) → ws.length ≤ cnt S i n →
    ∃ L, Sg G (insert (b i).r (b i).X) (b (i + n)).r (b (i + n)).X L ∧
      L.head? = some (b i).r ∧ Wt G Z L ws.sum := by
  induction n with
  | zero =>
    intro ws _ hc
    obtain rfl : ws = [] := by simpa using hc
    refine ⟨_, sg_start, rfl, ?_⟩
    unfold Wt; rw [hr i le_rfl le_rfl]; simp
  | succ n ih =>
    intro ws hS hc
    have ih := ih (by omega) (fun m h1 h2 => hr m h1 (by omega)) (fun m h1 h2 => h0 m h1 (by omega))
    have key : ∀ (ws' : List ℕ) (w : ℕ), ws.sum = ws'.sum + w → (∀ x ∈ ws', x ∈ ws) → ws'.length ≤ cnt S i n →
        OF G Z (b (i + n)) w → ∃ L, Sg G (insert (b i).r (b i).X) (b (i + (n + 1))).r
          (b (i + (n + 1))).X L ∧ L.head? = some (b i).r ∧ Wt G Z L ws.sum := by
      intro ws' w hs hsub hl hw
      obtain ⟨L, l1, l2, l3⟩ := ih ws' (fun m h1 h2 h3 x hx => hS m h1 (by omega) h3 x (hsub x hx)) hl
      obtain ⟨R, r1, r2, r3⟩ := hw
      obtain ⟨L', k1, k2, k3⟩ := ext_block c (by omega) (by omega) l1 r1 r2
      exact ⟨L', k1, k2.trans l2, hs ▸ k3 Z _ _ l3 r3 (hr _ (by omega) (by omega))⟩
    by_cases h : ws.length ≤ cnt S i n
    · exact key ws 0 rfl (fun _ h => h) h (h0 _ (by omega) (by omega))
    · rw [cnt_add, cnt_one] at hc
      have hSn : S (i + n) := by by_contra h'; rw [ite_eq_right h'] at hc; omega
      rw [ite_eq_left hSn] at hc
      cases ws with
      | nil => simp at h
      | cons w ws =>
        refine key ws w (by simp [Nat.add_comm]) (fun x hx => List.mem_cons_of_mem _ hx)
          (by simpa using hc) (hS _ (by omega) (by omega) hSn w (by simp))

/-- A path from a contact in block `p` to a contact in a later block. -/
theorem thru {Z : List V} {S : ℕ → Prop} {p n : ℕ} {g1 g2 : V} {w1 w2 : ℕ} (hq : p + 1 + n < N)
    (hg : g1 ∈ Z) (hcl : ∀ m, p ≤ m → m ≤ p + 1 + n → Clean G Z (b m)) (hL : LE G Z (b p) g1 w1)
    (hR : RE G Z (b (p + 1 + n)) g2 w2) (ws : List ℕ)
    (hS : ∀ m, p + 1 ≤ m → m < p + 1 + n → S m → ∀ w ∈ ws, OF G Z (b m) w)
    (hc : ws.length ≤ cnt S (p + 1) n) :
    ∃ P, Pth G P ∧ 2 ≤ P.length ∧ (∀ v ∈ P, v ∈ insert (b p).r (b p).X) ∧
      (∃ z, P.head? = some z ∧ G.Adj g1 z) ∧ (∃ z, P.getLast? = some z ∧ G.Adj g2 z) ∧
      (∀ v ∈ P, v ∉ (b (p + 1 + n)).Y ∧ Miss G v (b (p + 1 + n)).Y) ∧
      Wt G Z P (w1 + ws.sum + w2) := by
  have hr : ∀ m, p ≤ m → m ≤ p + 1 + n → X G Z [(b m).r] = 0 := fun m h1 h2 =>
    r_clean (c.good m (by omega)) (hcl m h1 h2)
  obtain ⟨L, l1, l2, l3⟩ := reach c Z S (p + 1) n (by omega) (fun m h1 h2 => hr m (by omega) h2)
    (fun m h1 h2 => of_zero (c.good m (by omega)) (hcl m (by omega) (by omega))) ws hS hc
  obtain ⟨L0, m1, ⟨z, m2, m3⟩, m4⟩ := hL
  obtain ⟨e1, e2⟩ := c.link p (by omega)
  rw [e1, e2] at m1
  obtain ⟨L', k1, k2, k3⟩ := glue_sg m1 l1 l2 (X_mono c (by omega) (by omega))
    (W_mono c (by omega) (by omega))
  obtain ⟨R, r1, r2, r3, r4, r5, r6⟩ := hR
  obtain ⟨P, q1, q2, q3, q4, q5⟩ := glue k1 r1 r3 r2
  have hY := (c.good _ hq).YX
  have hw := q5 Z _ _ (k3 Z _ _ m4 l3 (hr _ (by omega) (by omega))) r6 (hr _ (by omega) le_rfl)
  obtain ⟨z', r41, r42⟩ := r4
  refine ⟨P ++ R, q2, ?_, ?_, ⟨z, (q3.trans k2).trans m2, m3⟩, ⟨z', last_append r41, r42⟩, ?_, hw⟩
  · have h1 : R ≠ [] := by rintro rfl; simp at r3
    have h2 : P ≠ [] := by
      rintro rfl
      have : (b (p + 1 + n)).r = z := by
        have := k2.trans m2
        rw [q1] at this
        simpa using this
      exact X_eq_zero.1 (hr _ (by omega) le_rfl) g1 hg _ (by simp) (this ▸ m3)
    have := List.length_pos_iff.2 h1
    have := List.length_pos_iff.2 h2
    rw [List.length_append]; omega
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact k1.mem v (by rw [q1]; simp [hv])
    · exact W_mono c (by omega) hq.le (r2 v hv)
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact ⟨fun h => (q4 v hv).1 (hY h), fun s hs => (q4 v hv).2 s (hY hs)⟩
    · exact r5 v hv

/-- One induced route per block gives an induced path along a window. -/
theorem run_ind (R : ℕ → List V) (g : V) (i n : ℕ) (hn : i + n ≤ N)
    (h : ∀ m, i ≤ m → m < i + n → Ind G (R m) ∧ (∀ v ∈ R m, v ∈ (b m).K.verts) ∧
      (R m).head? = some (b m).r ∧ (R m).getLast? = some (b m).e) :
    ∃ L, Ind G L ∧ Sg G (insert (b i).r (b i).X) (b (i + n)).r (b (i + n)).X L ∧
      L.head? = some (b i).r ∧
      cnt (fun m => ∃ v ∈ (R m).tail, G.Adj g v) i n ≤ X G [g] L := by
  induction n with
  | zero => exact ⟨[(b i).r], trivial, sg_start, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨L, l1, l2, l3, l4⟩ := ih (by omega) (fun m h1 h2 => h m h1 (by omega))
    obtain ⟨r1, r2, r3, r4⟩ := h (i + n) (by omega) (by omega)
    have hg := c.good (i + n) (by omega)
    have hs := to_sg hg.placed r1.pth r2 r4
    obtain ⟨P, p1, p2, p3, p4, -⟩ := glue l2 r1.pth r3 hs.mem
    obtain ⟨L', k1, k2, -⟩ := ext_block c (by omega) (by omega) l2 hs r3
    cases hR : R (i + n) with
    | nil => rw [hR] at r3; simp at r3
    | cons z Q =>
      rw [hR] at r1 r3 r4 p2 p3 hs
      obtain rfl : z = (b (i + n)).r := by simpa using r3
      have hQ : ∀ v ∈ Q, v ∈ (b (i + n)).X := fun v hv =>
        (hs.mem v (by simp [hv])).resolve_left fun e => (List.nodup_cons.1 r1.pth.2).1 (e ▸ hv)
      obtain ⟨P2, h6, h7⟩ := hs.P
      obtain ⟨f1, f2⟩ := c.link (i + n) (by omega)
      have hY := hg.YX
      refine ⟨P ++ (b (i + n)).r :: Q, ?_, ⟨p2, ?_, P ++ P2, ?_, ?_⟩, p3.trans l3, ?_⟩
      · rw [ind_join, ← p1]
        exact ⟨l1, r1, fun a ha d hd => ⟨(p4 a ha).2 d (hQ d hd), fun e => (p4 a ha).1 (e ▸ hQ d hd)⟩⟩
      · intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact l2.mem v (by rw [p1]; simp [hv])
        · exact W_mono c (by omega) (by omega) (hs.mem v hv)
      · rw [h6, show i + (n + 1) = i + n + 1 by omega, ← f1]; simp
      · rw [show i + (n + 1) = i + n + 1 by omega, ← f2]
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact ⟨fun h => (p4 v hv).1 (hY h), fun s hs => (p4 v hv).2 s (hY hs)⟩
        · exact h7 v hv
      · rw [cnt_add, show P ++ (b (i + n)).r :: Q = L ++ Q by rw [p1]; simp, X_append_right]
        have : cnt (fun m => ∃ v ∈ (R m).tail, G.Adj g v) (i + n) 1 ≤ X G [g] Q := by
          rw [cnt_one]
          split
          · rename_i hv
            obtain ⟨v, hv, hgv⟩ := hv
            rw [hR] at hv
            rw [X_count]
            exact List.countP_pos_iff.2 ⟨v, hv, by simpa using hgv⟩
          · omega
        omega

theorem run_back (g : V) (i n : ℕ) (hn : i + n ≤ N) :
    ∃ L, Ind G L ∧ Sg G (insert (b i).r (b i).X) (b (i + n)).r (b (i + n)).X L ∧
      L.head? = some (b i).r := by
  obtain ⟨L, h1, h2, h3, -⟩ := run_ind c (fun m => (b m).K.back) g i n hn (fun m h1 h2 => by
    have := (c.good m (by omega)).placed
    exact ⟨this.ok.back, Kd.back_sub _, this.back_head, this.back_last⟩)
  exact ⟨L, h1, h2, h3⟩

/-- The path from one parent to a later one along the anchors. -/
theorem late {S : ℕ → Prop} {i n j : ℕ} (hij : i + 1 + n < j) (hj : j < N)
    (hcl : ∀ m, i ≤ m → m < i + 1 + n → Clean G [(b j).f] (b m)) (ws : List ℕ)
    (hS : ∀ m, i + 1 ≤ m → m < i + 1 + n → S m → ∀ w ∈ ws, OF G [(b j).f] (b m) w)
    (hc : ws.length ≤ cnt S (i + 1) n) :
    ∃ B, Pth G B ∧ (∀ v ∈ B, v ∈ insert (b i).r (b i).X) ∧
      (∃ z, B.head? = some z ∧ G.Adj (b i).f z) ∧ (∃ z, B.getLast? = some z ∧ G.Adj (b j).f z) ∧
      X G [(b i).f] B = 1 ∧ Wt G [(b j).f] B (ws.sum + 1) := by
  set g := (b j).f with hg
  have gi := c.good i (by omega)
  obtain ⟨li1, li2⟩ := c.link i (by omega)
  have hr : ∀ m, i ≤ m → m ≤ i + 1 + n → X G [g] [(b m).r] = 0 := by
    intro m h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · exact r_clean gi (hcl i le_rfl (by omega))
    · obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rw [← (c.link m (by omega)).1]
      exact e_clean (c.good m (by omega)) (hcl m (by omega) (by omega))
  obtain ⟨L, l1, l2, l3⟩ := reach c [g] S (i + 1) n (by omega) (fun m h1 h2 => hr m (by omega) h2)
    (fun m h1 h2 => of_zero (c.good m (by omega)) (hcl m (by omega) (by omega))) ws hS hc
  -- from the end of the window to the first neighbour of `g`
  obtain ⟨Q, q1, q2, q3⟩ := run_back c g (i + 1 + n) (j - (i + 1 + n)) (by omega)
  have ej : i + 1 + n + (j - (i + 1 + n)) = j := by omega
  rw [ej] at q2
  obtain ⟨Q0, hQ0, -⟩ := q2.P
  obtain ⟨F, z, F', hF, hz, hcF⟩ := split_prefix (fun v => G.Adj g v) (l := Q) (c := 1) le_rfl
    (List.countP_pos_iff.2 ⟨(b j).r, by rw [hQ0]; simp, by simpa using (c.good j hj).fr⟩)
  have hQF : Q = (F ++ [z]) ++ F' := by simpa using hF
  have hI : Ind G (F ++ [z]) := by rw [hQF] at q1; exact q1.left
  have hFh : (F ++ [z]).head? = some (b (i + 1 + n)).r := by
    rw [hQF, List.head?_append] at q3
    cases h : (F ++ [z]).head? with
    | none => simp at h
    | some w => rw [h] at q3; simpa using q3
  have hFw : Wt G [g] (F ++ [z]) 1 := by
    have := ind_wt (Z := [g]) hI (by simp)
    rwa [X_count, hcF] at this
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := glue l1 hI.pth hFh
    (fun v hv => q2.mem v (by rw [hQF]; exact List.mem_append_left _ hv))
  have pw := p5 [g] _ _ l3 hFw (hr _ (by omega) le_rfl)
  have pm : ∀ v ∈ P ++ (F ++ [z]), v ∈ insert (b (i + 1)).r (b (i + 1)).X := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact l1.mem v (by rw [p1]; simp [hv])
    · exact W_mono c (by omega) (by omega) (q2.mem v (by rw [hQF]; exact List.mem_append_left _ hv))
  -- the entry
  obtain ⟨z0, B0, hz0, hz1, hz2⟩ := gi.ent
  have es := to_sg gi.placed gi.entI.pth (fun v hv => Kd.back_sub _ v (gi.entB v hv)) gi.entL
  have ew : Wt G [g] (b i).ent 0 := by
    have := ind_wt (Z := [g]) gi.entI (by simp [hz0])
    rwa [x_sub (hcl i le_rfl (by omega)) (fun v hv => Kd.back_frame _ v (gi.entB v hv))] at this
  rw [li1, li2] at es
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := glue es p2 (p3.trans l2) pm
  have tw := t5 [g] _ _ ew pw (hr _ (by omega) (by omega))
  refine ⟨_, t2, ?_, ⟨z0, by rw [t3, hz0]; rfl, hz1⟩, ⟨z, ?_, hz⟩, ?_, by simpa using tw⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact es.mem v (by rw [t1]; simp [hv])
    · exact W_mono c (by omega) (by omega) (pm v hv)
  · exact last_append (last_append (by simp))
  · have h1 : X G [(b i).f] (b i).ent = 1 := by
      rw [hz0, X_cons_right, X_single, ite_eq_left hz1, X_eq_zero.2 (fun a ha d hd => ?_)]
      rw [List.mem_singleton.1 ha]; exact hz2 d hd
    have h2 : X G [(b i).f] [(b (i + 1)).r] = 0 := by rw [← li1, X_single, ite_eq_right gi.fe]
    have h3 : X G [(b i).f] (P ++ (F ++ [z])) = 0 := by
      refine X_eq_zero.2 fun a ha d hd => ?_
      rw [List.mem_singleton.1 ha]
      rcases pm d hd with rfl | hd
      · rw [← li1]; exact gi.fe
      · rw [← li2] at hd; exact gi.fY d hd
    rw [t1, X_append_right] at h1
    rw [X_append_right]; omega

theorem f_ne {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < N) : (b i).f ≠ (b j).f := by
  intro e
  have h1 := (c.good j hj).fr
  rw [← e] at h1
  refine (c.good i (by omega)).fY (b j).r ?_ h1
  rw [(c.link i (by omega)).2]
  exact r_mem c (by omega) hj.le

/-- Closing the path between two parents through the levels above. -/
theorem close_top {k : ℕ} (cA : Conn G A) (mA : ∀ a ∈ A, Miss G a H) (dA : ∀ a ∈ A, a ∉ H)
    {S : ℕ → Prop} {i n j : ℕ} (hij : i + 1 + n < j) (hj : j < N)
    (hcl : ∀ m, i ≤ m → m < i + 1 + n → Clean G [(b j).f] (b m)) (ws : List ℕ)
    (hS : ∀ m, i + 1 ≤ m → m < i + 1 + n → S m → ∀ w ∈ ws, OF G [(b j).f] (b m) w)
    (hc : ws.length ≤ cnt S (i + 1) n) (hk : ws.sum = k) : HasCyc G k := by
  obtain ⟨B, b1, b2, ⟨z, b3, b3'⟩, ⟨z', b4, b4'⟩, b5, b6⟩ := late c hij hj hcl ws hS hc
  have gi := c.good i (by omega)
  have gj := c.good j hj
  have hfg := f_ne c (i := i) (j := j) (by omega) hj
  obtain ⟨T, t1, t2⟩ := link_path cA gi.fA hfg.symm gj.fs gi.fs
  set f := (b i).f
  set g := (b j).f
  have hBH : ∀ v ∈ B, v ∈ H := fun v hv => W_H c (i := i) (by omega) (b2 v hv)
  have hs := ind_split (A := g :: T) (B := [f]) t1 (by simp) (by simp)
  have hBg : B ≠ [] := by rintro rfl; simp at b3
  have hBT : X G B (g :: T) = X G [g] B := by
    rw [X_symm, X_cons_left]
    rw [X_eq_zero.2 (fun a ha d hd => mA a (t2 a ha) d (hBH d hd)), Nat.add_zero]
  refine ⟨[f] ++ (B ++ (g :: T)), ?_, ?_, ?_, ?_⟩
  · have := List.length_pos_iff.2 hBg; simp; omega
  · rw [pth_append, pth_append]
    refine ⟨pth_single f, ⟨b1, hs.2.2.2.1, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx y hy
      rw [b4] at hx
      obtain rfl : z' = x := by simpa using hx
      obtain rfl : g = y := by simpa using hy
      exact b4'.symm
    · intro x hx y hy e
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd (hBH x hx) (by rw [e]; exact gj.fH)
      · exact dA y (t2 y hy) (e ▸ hBH x hx)
    · intro x hx y hy
      obtain rfl : f = x := by simpa using hx
      rw [List.head?_append, b3] at hy
      obtain rfl : z = y := by simpa using hy
      exact b3'
    · intro x hx y hy e
      rw [List.mem_singleton.1 hx] at e
      rcases List.mem_append.1 hy with hy | hy
      · exact absurd (hBH y hy) (by rw [← e]; exact gi.fH)
      · exact hs.2.2.2.2.2.2 y hy f (by simp) e.symm
  · intro x hx y hy
    obtain rfl : f = x := by simpa using hx
    refine hs.2.2.2.2.2.1 y ?_ f rfl
    have : (g :: T) ≠ [] := by simp
    cases h : (g :: T).getLast? with
    | none => simp at h
    | some w => rw [last_append (last_append h)] at hy; exact hy
  · have e1 := hs.1
    rw [X_symm] at e1
    have e2 := hs.2.1
    unfold Wt at b6
    rw [E_append, E_append, X_append_right, E_single, hBT, b5, e1]
    simp only [List.length_append, List.length_singleton]
    omega
end chain
end ExactChords
