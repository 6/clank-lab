import Chain

/-! Exact edge counts for the routes through a block, whole or cut at a contact. -/
namespace ExactChords
open Classical

variable {V : Type*} {G : SimpleGraph V}

/-- The path `L`, together with outside vertices `Z`, has weight `w`: chords of `L` plus edges
from `Z` to `L`. -/
def Wt (G : SimpleGraph V) (Z L : List V) (w : ℕ) : Prop := X G Z L + E G L + 1 = L.length + w

theorem wt_join {Z P Q : List V} {e : V} {w1 w2 : ℕ} (h1 : Wt G Z (P ++ [e]) w1)
    (h2 : Wt G Z (e :: Q) w2) (h3 : X G Z [e] = 0) (h4 : X G P Q = 0) :
    Wt G Z (P ++ e :: Q) (w1 + w2) := by
  unfold Wt at *
  rw [X_append_right, E_append, E_single] at h1
  rw [X_cons_right, E_cons] at h2
  rw [X_append_right, X_cons_right, E_append, E_cons, X_cons_right P]
  simp only [List.length_append, List.length_cons, List.length_nil] at *
  omega

theorem pth_append {A B : List V} : Pth G (A ++ B) ↔ Pth G A ∧ Pth G B ∧
    (∀ x ∈ A.getLast?, ∀ y ∈ B.head?, G.Adj x y) ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
  unfold Pth
  rw [List.isChain_append, List.nodup_append]
  tauto

theorem pth_single (a : V) : Pth G [a] := by simp [Pth]

theorem Pth.reverse {l : List V} (h : Pth G l) : Pth G l.reverse := by
  refine ⟨?_, List.nodup_reverse.2 h.2⟩
  rw [List.isChain_reverse]
  exact h.1.imp fun a b hab => hab.symm

/-- Data extracted from an induced path split in two. -/
theorem ind_split {A B : List V} (h : Ind G (A ++ B)) (hA : A ≠ []) (hB : B ≠ []) :
    X G A B = 1 ∧ E G A + 1 = A.length ∧ E G B + 1 = B.length ∧ Pth G A ∧ Pth G B ∧
      (∀ x ∈ A.getLast?, ∀ y ∈ B.head?, G.Adj x y) ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
  have h1 := h.E (by simp [hA])
  have h2 := h.left.E hA
  have h3 := h.right.E hB
  rw [E_append, List.length_append] at h1
  exact ⟨by omega, h2, h3, pth_append.1 h.pth⟩

theorem lad {pre suf : List V} {p q : V} (h : Ind G (pre ++ p :: q :: suf)) (h1 : pre ≠ [])
    (h2 : suf ≠ []) : X G pre [p] = 1 ∧ X G pre [q] = 0 ∧ X G pre suf = 0 ∧ X G [p] [q] = 1 ∧
      X G [p] suf = 0 ∧ X G [q] suf = 1 ∧ E G pre + 1 = pre.length ∧ E G suf + 1 = suf.length := by
  obtain ⟨a1, a2, a3⟩ := ind_join.1 h
  have b1 := ind_split a1 h1 (by simp)
  have b2 := ind_split (A := [q]) (B := suf) a2.tail (by simp) h2
  refine ⟨b1.1, ?_, ?_, ?_, ?_, b2.1, b1.2.1, b2.2.2.1⟩
  · exact X_eq_zero.2 fun a ha b hb => (a3 a ha b (by simp at hb; simp [hb])).1
  · exact X_eq_zero.2 fun a ha b hb => (a3 a ha b (by simp [hb])).1
  · rw [X_single, ite_eq_left a2.1]
  · refine X_eq_zero.2 fun a ha b hb => ?_
    rw [List.mem_singleton.1 ha]; exact (a2.2.1 b hb).1

def Kd.D : Kd V → List V
  | .t1 _ D _ => D
  | .t2 _ _ _ _ D _ _ _ _ => D

/-- The vertices of a block outside its detour `D`. -/
def Kd.frame : Kd V → List V
  | .t1 pre _ suf => pre ++ suf
  | .t2 pre x y b _ u v1 v2 suf => pre ++ [x] ++ [y] ++ [b] ++ [u] ++ [v1] ++ [v2] ++ suf

theorem Kd.back_frame (K : Kd V) : ∀ v ∈ K.back, v ∈ K.frame := by
  cases K <;> intro v hv <;> simp [Kd.back, Kd.frame] at hv ⊢ <;> tauto
theorem Kd.frame_verts (K : Kd V) : ∀ v ∈ K.frame, v ∈ K.verts := by
  cases K <;> intro v hv <;> simp [Kd.verts, Kd.frame] at hv ⊢ <;> tauto

theorem x_sub {Z A B : List V} (h : X G Z B = 0) (hs : ∀ v ∈ A, v ∈ B) : X G Z A = 0 :=
  X_eq_zero.2 fun a ha b hb => X_eq_zero.1 h a ha b (hs b hb)

theorem ind_wt {Z L : List V} (h : Ind G L) (hL : L ≠ []) : Wt G Z L (X G Z L) := by
  have := h.E hL
  unfold Wt; omega

/-! #### First shape -/
section t1
variable {pre D suf : List V}

theorem t1_full (h : (Kd.t1 pre D suf).Ok G) (Z : List V)
    (hZ : X G Z (Kd.t1 pre D suf).frame = 0) :
    Pth G (pre ++ D ++ suf) ∧ Wt G Z (pre ++ D ++ suf) (X G Z D + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have a := ind_split h4 h1 h3
  have b := ind_split h5 h1 h2
  have c := ind_split h6 h2 h3
  constructor
  · rw [pth_append]
    refine ⟨h5.pth, a.2.2.2.2.1, ?_, ?_⟩
    · rw [List.getLast?_append]
      intro x hx y hy
      refine c.2.2.2.2.2.1 x ?_ y hy
      cases hD : D.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hD) h2
      | some z => rw [hD] at hx; simpa using hx
    · intro x hx y hy
      rcases List.mem_append.1 hx with hx | hx
      · exact a.2.2.2.2.2.2 x hx y hy
      · exact c.2.2.2.2.2.2 x hx y hy
  · unfold Wt
    simp only [Kd.frame, X_append_right] at hZ
    simp only [E_append, X_append_left, X_append_right, List.length_append]
    omega

theorem t1_left (h : (Kd.t1 pre D suf).Ok G) (Z : List V)
    (hZ : X G Z (Kd.t1 pre D suf).frame = 0) {F B : List V} {z : V} (hD : D = F ++ z :: B) :
    Pth G (z :: B ++ suf) ∧ Wt G Z (z :: B ++ suf) (X G Z (z :: B)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have : Ind G (z :: B ++ suf) := by
    rw [hD, List.append_assoc] at h6; exact h6.right
  refine ⟨this.pth, ?_⟩
  have h7 := ind_wt (Z := Z) this (by simp)
  simp only [Kd.frame, X_append_right] at hZ
  rwa [X_append_right, show X G Z suf = 0 by omega] at h7

theorem t1_right (h : (Kd.t1 pre D suf).Ok G) (Z : List V)
    (hZ : X G Z (Kd.t1 pre D suf).frame = 0) {F B : List V} {z : V} (hD : D = F ++ z :: B) :
    Pth G (pre ++ (F ++ [z])) ∧ Wt G Z (pre ++ (F ++ [z])) (X G Z (F ++ [z])) ∧
      ∀ v ∈ pre ++ (F ++ [z]), v ∉ suf := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have : Ind G (pre ++ (F ++ [z])) := by
    rw [hD, show pre ++ (F ++ z :: B) = (pre ++ (F ++ [z])) ++ B by simp] at h5; exact h5.left
  refine ⟨this.pth, ?_, ?_⟩
  · have h7 := ind_wt (Z := Z) this (by simp)
    simp only [Kd.frame, X_append_right Z pre suf] at hZ
    rwa [X_append_right Z pre, show X G Z pre = 0 by omega, Nat.zero_add] at h7
  · intro v hv hs
    rcases List.mem_append.1 hv with hv | hv
    · exact (ind_split h4 h1 h3).2.2.2.2.2.2 v hv v hs rfl
    · refine (ind_split h6 h2 h3).2.2.2.2.2.2 v ?_ v hs rfl
      rw [hD]; simp at hv ⊢; tauto
end t1

/-! #### Second shape -/
section t2
variable {pre D suf : List V} {x y b u v1 v2 : V}

/-- All edge counts between the parts of a block of the second shape. -/
theorem t2_facts (h : (Kd.t2 pre x y b D u v1 v2 suf).Ok G) :
    X G pre [x] = 1 ∧ X G pre [y] = 0 ∧ X G pre suf = 0 ∧ X G [x] [y] = 1 ∧ X G [x] suf = 0 ∧
    X G [y] suf = 1 ∧ E G pre + 1 = pre.length ∧ E G suf + 1 = suf.length ∧
    X G pre [b] = 1 ∧ X G [b] [y] = 1 ∧ X G [b] suf = 0 ∧ X G pre D = 0 ∧ X G D [y] = 0 ∧
    X G D suf = 0 ∧ X G [x] [b] = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have a := lad h4 h1 h3
  have c := lad h5 h1 h3
  refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1,
    a.2.2.2.2.2.2.2, c.1, c.2.2.2.1, c.2.2.2.2.1, X_eq_zero.2 fun p hp d hd => (h7 p hp d hd).1,
    X_eq_zero.2 fun d hd p hp => (h8 d hd p (by simp at hp; simp [hp])).1,
    X_eq_zero.2 fun d hd p hp => (h8 d hd p (by simp [hp])).1, ?_⟩
  cases D with
  | nil => exact absurd rfl h2
  | cons d D =>
    have := (h6.2.1 b (by simp)).1
    rw [X_single, ite_eq_right this]

theorem t2_ne (h : (Kd.t2 pre x y b D u v1 v2 suf).Ok G) :
    (∀ p ∈ pre, p ≠ x ∧ p ≠ y ∧ p ≠ b ∧ p ≠ u ∧ p ≠ v1 ∧ p ≠ v2 ∧ p ∉ D ∧ p ∉ suf) ∧
    (∀ p ∈ suf, p ≠ x ∧ p ≠ y ∧ p ≠ b ∧ p ≠ u ∧ p ≠ v1 ∧ p ≠ v2 ∧ p ∉ D) ∧
    (∀ p ∈ D, p ≠ x ∧ p ≠ y ∧ p ≠ b) ∧ x ≠ y ∧ x ≠ b ∧ b ≠ y ∧
    b ≠ v1 ∧ b ≠ u ∧ b ≠ v2 ∧ v1 ≠ u ∧ v1 ≠ v2 ∧ u ≠ v2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have n4 := h4.pth.2
  have n5 := h5.pth.2
  have n6 := h6.pth.2
  have n9 := h9.pth.2
  have n10 := h10.pth.2
  rw [List.nodup_append] at n4 n5 n9 n10
  simp only [List.nodup_cons, List.mem_cons, not_or, List.cons_append, List.mem_append,
    List.not_mem_nil, or_false, List.nodup_append] at n4 n5 n6 n9 n10
  refine ⟨?_, ?_, ?_, n4.2.1.1.1, n6.1.2, n5.2.1.1.1, n9.2.1.1.1, h11.2, h13.ne, h14.ne', h12.2,
    n10.2.1.1.1⟩
  · intro p hp
    exact ⟨n4.2.2 p hp x (by simp), n4.2.2 p hp y (by simp), n5.2.2 p hp b (by simp),
      n10.2.2 p hp u (by simp), n9.2.2 p hp v1 (by simp), n10.2.2 p hp v2 (by simp),
      fun hd => (h7 p hp p hd).2 rfl, fun hs => n4.2.2 p hp p (by simp [hs]) rfl⟩
  · intro p hp
    exact ⟨fun e => n4.2.1.1.2 (e ▸ hp), fun e => n4.2.1.2.1 (e ▸ hp), fun e => n5.2.1.1.2 (e ▸ hp),
      fun e => n10.2.1.1.2 (e ▸ hp), fun e => n9.2.1.2.1 (e ▸ hp), fun e => n10.2.1.2.1 (e ▸ hp),
      fun hd => (h8 p hd p (by simp [hp])).2 rfl⟩
  · intro p hp
    exact ⟨fun e => n6.1.1 (e ▸ hp), (h8 p hp y (by simp)).2, n6.2.2.2 p hp b rfl⟩

theorem frame_facts {Z : List V} (hZ : X G Z (Kd.t2 pre x y b D u v1 v2 suf).frame = 0) :
    X G Z pre = 0 ∧ X G Z [x] = 0 ∧ X G Z [y] = 0 ∧ X G Z [b] = 0 ∧ X G Z [u] = 0 ∧
      X G Z [v1] = 0 ∧ X G Z [v2] = 0 ∧ X G Z suf = 0 := by
  simp only [Kd.frame, X_append_right] at hZ
  omega

theorem last_adj {A B : List V} {a b : V} (h : Ind G (A ++ B)) (hA : A.getLast? = some a)
    (hB : B.head? = some b) : G.Adj a b :=
  (pth_append.1 h.pth).2.2.1 a hA b hB

theorem t2_two (h : (Kd.t2 pre x y b D u v1 v2 suf).Ok G) (Z : List V)
    (hZ : X G Z (Kd.t2 pre x y b D u v1 v2 suf).frame = 0) :
    Pth G (pre ++ ([x] ++ D ++ [b]) ++ ([y] ++ suf)) ∧
      Wt G Z (pre ++ ([x] ++ D ++ [b]) ++ ([y] ++ suf)) (X G Z D + 2) := by
  have f := t2_facts h
  have n := t2_ne h
  have z := frame_facts hZ
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  have e6 : E G ([x] ++ D ++ [b]) + 1 = ([x] ++ D ++ [b]).length := Ind.E h6 (by simp)
  constructor
  · rw [pth_append, pth_append]
    refine ⟨⟨h4.left.pth, h6.pth, ?_, ?_⟩, h4.right.tail.pth, ?_, ?_⟩
    · intro p hp q hq; exact (pth_append.1 h4.pth).2.2.1 p hp q (by simpa using hq)
    · intro p hp q hq
      have := n.1 p hp
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with (rfl | hq) | rfl
      · exact this.1
      · exact fun e => this.2.2.2.2.2.2.1 (e ▸ hq)
      · exact this.2.2.1
    · intro p hp q hq
      have hb : b = p := by
        rw [← List.append_assoc, List.getLast?_concat] at hp
        simpa using hp
      have hy : y = q := by simpa using hq
      rw [← hb, ← hy]; exact h5.right.1
    · intro p hp q hq
      simp only [List.mem_append, List.mem_singleton] at hp hq
      rcases hq with rfl | hq
      · rcases hp with hp | (rfl | hp) | rfl
        · exact (n.1 p hp).2.1
        · exact n.2.2.2.1
        · exact (n.2.2.1 p hp).2.1
        · exact n.2.2.2.2.2.1
      · have := n.2.1 q hq
        rcases hp with hp | (rfl | hp) | rfl
        · exact fun e => (n.1 p hp).2.2.2.2.2.2.2 (e ▸ hq)
        · exact this.1.symm
        · exact fun e => this.2.2.2.2.2.2 (e ▸ hp)
        · exact this.2.2.1.symm
  · unfold Wt
    simp only [E_append, X_append_left, X_append_right, List.length_append, E_single,
      List.length_singleton] at e6 ⊢
    omega

theorem t2_three (h : (Kd.t2 pre x y b D u v1 v2 suf).Ok G) (Z : List V)
    (hZ : X G Z (Kd.t2 pre x y b D u v1 v2 suf).frame = 0) :
    Pth G ((pre ++ [b] ++ [v1]) ++ ([u] ++ [v2] ++ suf)) ∧
      Wt G Z ((pre ++ [b] ++ [v1]) ++ ([u] ++ [v2] ++ suf)) 3 := by
  have n := t2_ne h
  have z := frame_facts hZ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have a := lad h9 h1 h3
  have c := lad h10 h1 h3
  have q1 : X G [b] [u] = 0 := by rw [X_single, ite_eq_right h11.1]
  have q2 : X G [b] [v2] = 1 := by rw [X_single, ite_eq_left h13]
  have q3 : X G [v1] [u] = 1 := by rw [X_single, ite_eq_left h14.symm]
  have q4 : X G [v1] [v2] = 0 := by rw [X_single, ite_eq_right h12.1]
  constructor
  · have i9 : Ind G ((pre ++ [b] ++ [v1]) ++ suf) := by simpa using h9
    have i10 : Ind G (pre ++ ([u] ++ [v2] ++ suf)) := by simpa using h10
    rw [pth_append]
    refine ⟨i9.left.pth, i10.right.pth, ?_, ?_⟩
    · intro p hp q hq
      have h1 : v1 = p := by simpa [List.getLast?_append] using hp
      have h2 : u = q := by simpa using hq
      rw [← h1, ← h2]; exact h14.symm
    · intro p hp q hq
      simp only [List.mem_append, List.mem_singleton] at hp hq
      rcases hq with (rfl | rfl) | hq
      · rcases hp with (hp | rfl) | rfl
        · exact (n.1 p hp).2.2.2.1
        · exact n.2.2.2.2.2.2.2.1
        · exact n.2.2.2.2.2.2.2.2.2.1
      · rcases hp with (hp | rfl) | rfl
        · exact (n.1 p hp).2.2.2.2.2.1
        · exact n.2.2.2.2.2.2.2.2.1
        · exact n.2.2.2.2.2.2.2.2.2.2.1
      · have := n.2.1 q hq
        rcases hp with (hp | rfl) | rfl
        · exact fun e => (n.1 p hp).2.2.2.2.2.2.2 (e ▸ hq)
        · exact this.2.2.1.symm
        · exact this.2.2.2.2.1.symm
  · unfold Wt
    simp only [E_append, X_append_left, X_append_right, List.length_append, E_single,
      List.length_singleton]
    omega

/-- Facts about an initial part `F` of the detour. -/
theorem t2_cut (h : (Kd.t2 pre x y b D u v1 v2 suf).Ok G) {F B : List V} (hD : D = F ++ B)
    (hF : F ≠ []) : X G [x] F = 1 ∧ E G F + 1 = F.length ∧ X G F [b] ≤ 1 ∧ X G pre F = 0 ∧
      X G F [y] = 0 ∧ X G F suf = 0 ∧ Pth G ([x] ++ F) := by
  have f := t2_facts h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  have i1 : Ind G (([x] ++ F) ++ (B ++ [b])) := by rw [hD] at h6; simpa using h6
  have i2 := ind_split i1.left (by simp) hF
  have i3 : Ind G (D ++ [b]) := h6.tail
  have i4 := ind_split i3 h2 (by simp)
  rw [hD] at f i4
  simp only [X_append_left, X_append_right] at f i4
  exact ⟨i2.1, i2.2.2.1, by omega, by omega, by omega, by omega, i1.left.pth⟩

theorem t2_left (h : (Kd.t2 pre x y b D u v1 v2 suf).Ok G) (Z : List V)
    (hZ : X G Z (Kd.t2 pre x y b D u v1 v2 suf).frame = 0) {F B : List V} (hD : D = F ++ B)
    (hF : F ≠ []) : ∀ w, (w = 0 ∨ w = 1 + X G F [b]) → ∃ L, Pth G (F.reverse ++ L) ∧
      (∀ v ∈ L, v ∈ (Kd.t2 pre x y b D u v1 v2 suf).frame) ∧ L.getLast? = suf.getLast? ∧
      Wt G Z (F.reverse ++ L) (X G Z F + w) := by
  have f := t2_facts h
  have n := t2_ne h
  have z := frame_facts hZ
  have c := t2_cut h hD hF
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hsl : ∀ A : List V, (A ++ suf).getLast? = suf.getLast? := by
    intro A
    rw [List.getLast?_append]
    cases hs : suf.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hs) h3
    | some z => rfl
  have hFr : Pth G (F.reverse ++ [x]) := by
    have := c.2.2.2.2.2.2.reverse; simpa using this
  have hFx : X G F [x] = 1 := by rw [X_symm]; exact c.1
  have hFD : ∀ v ∈ F, v ∈ D := fun v hv => by rw [hD]; simp [hv]
  rintro w (rfl | rfl)
  · refine ⟨[x] ++ ([y] ++ suf), ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc, pth_append]
      refine ⟨hFr, h4.right.tail.pth, ?_, ?_⟩
      · intro p hp q hq
        have h1 : x = p := by simpa [List.getLast?_append] using hp
        have h2 : y = q := by simpa using hq
        rw [← h1, ← h2]; exact h4.right.1
      · intro p hp q hq
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hp hq
        rcases hq with rfl | hq
        · rcases hp with hp | rfl
          · exact (n.2.2.1 p (hFD p hp)).2.1
          · exact n.2.2.2.1
        · rcases hp with hp | rfl
          · exact fun e => (n.2.1 q hq).2.2.2.2.2.2 (e ▸ hFD p hp)
          · exact (n.2.1 q hq).1.symm
    · intro v hv; simp [Kd.frame] at hv ⊢; tauto
    · rw [← List.append_assoc]; exact hsl _
    · unfold Wt
      simp only [E_append, X_append_right, X_reverse_right, E_reverse, List.length_append, E_single,
        List.length_singleton, List.length_reverse, X_symm F.reverse]
      simp only [X_symm _ F, X_append_right] at *
      omega
  · obtain ⟨pre0, a, rfl⟩ : ∃ pre0 a, pre = pre0 ++ [a] := by
      rcases pre.eq_nil_or_concat with h | ⟨p, a, h⟩
      · exact absurd h h1
      · exact ⟨p, a, by simpa using h⟩
    have ax : G.Adj a x := last_adj h4 (by simp) rfl
    have ab : G.Adj a b := last_adj h5 (by simp) rfl
    have na := n.1 a (by simp)
    have k1 : X G [a] [y] = 0 := by have := f.2.1; rw [X_append_left] at this; omega
    have k2 : X G [a] suf = 0 := by have := f.2.2.1; rw [X_append_left] at this; omega
    have k3 : X G [a] F = 0 := by have := c.2.2.2.1; rw [X_append_left] at this; omega
    have k4 : X G [x] [a] = 1 := by rw [X_single, ite_eq_left ax.symm]
    have k5 : X G [a] [b] = 1 := by rw [X_single, ite_eq_left ab]
    have k6 : X G Z [a] = 0 := by have := z.1; rw [X_append_right] at this; omega
    refine ⟨[x] ++ ([a] ++ ([b] ++ [y] ++ suf)), ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc, pth_append]
      have hI : Ind G ([a] ++ ([b] ++ [y] ++ suf)) := by
        have : Ind G (pre0 ++ ([a] ++ ([b] ++ [y] ++ suf))) := by simpa using h5
        exact this.right
      refine ⟨hFr, hI.pth, ?_, ?_⟩
      · intro p hp q hq
        have h1 : x = p := by simpa [List.getLast?_append] using hp
        have h2 : a = q := by simpa using hq
        rw [← h1, ← h2]; exact ax.symm
      · intro p hp q hq
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hp hq
        rcases hq with rfl | (rfl | rfl) | hq
        · rcases hp with hp | rfl
          · exact fun e => na.2.2.2.2.2.2.1 (e ▸ hFD p hp)
          · exact na.1.symm
        · rcases hp with hp | rfl
          · exact (n.2.2.1 p (hFD p hp)).2.2
          · exact n.2.2.2.2.1
        · rcases hp with hp | rfl
          · exact (n.2.2.1 p (hFD p hp)).2.1
          · exact n.2.2.2.1
        · rcases hp with hp | rfl
          · exact fun e => (n.2.1 q hq).2.2.2.2.2.2 (e ▸ hFD p hp)
          · exact (n.2.1 q hq).1.symm
    · intro v hv; simp [Kd.frame] at hv ⊢; tauto
    · simp only [← List.append_assoc]; exact hsl _
    · unfold Wt
      simp only [E_append, X_append_right, X_reverse_right, E_reverse, List.length_append, E_single,
        List.length_singleton, List.length_reverse, X_symm F.reverse]
      simp only [X_symm _ F, X_append_right, X_append_left] at *
      omega

theorem t2_right (h : (Kd.t2 pre x y b D u v1 v2 suf).Ok G) (Z : List V)
    (hZ : X G Z (Kd.t2 pre x y b D u v1 v2 suf).frame = 0) {F B : List V} (hD : D = F ++ B)
    (hF : F ≠ []) : ∀ w, (w = 0 ∨ w = 1 + X G F [b]) → ∃ L, Pth G (pre ++ L ++ F) ∧
      (∀ v ∈ L, v = x ∨ v = y ∨ v = b) ∧ Wt G Z (pre ++ L ++ F) (X G Z F + w) := by
  have f := t2_facts h
  have n := t2_ne h
  have z := frame_facts hZ
  have c := t2_cut h hD hF
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hFD : ∀ v ∈ F, v ∈ D := fun v hv => by rw [hD]; simp [hv]
  rintro w (rfl | rfl)
  · refine ⟨[x], ?_, by simp, ?_⟩
    · rw [List.append_assoc, pth_append]
      refine ⟨h4.left.pth, c.2.2.2.2.2.2, ?_, ?_⟩
      · intro p hp q hq; exact (pth_append.1 h4.pth).2.2.1 p hp q (by simpa using hq)
      · intro p hp q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with rfl | hq
        · exact (n.1 p hp).1
        · exact fun e => (n.1 p hp).2.2.2.2.2.2.1 (e ▸ hFD q hq)
    · unfold Wt
      simp only [E_append, X_append_left, X_append_right, List.length_append, E_single,
        List.length_singleton]
      omega
  · refine ⟨[b] ++ [y] ++ [x], ?_, by intro v hv; simp at hv; tauto, ?_⟩
    · have i5 : Ind G ((pre ++ [b] ++ [y]) ++ suf) := by simpa using h5
      rw [show pre ++ ([b] ++ [y] ++ [x]) ++ F = (pre ++ [b] ++ [y]) ++ ([x] ++ F) by simp,
        pth_append]
      refine ⟨i5.left.pth, c.2.2.2.2.2.2, ?_, ?_⟩
      · intro p hp q hq
        have e1 : y = p := by simpa [List.getLast?_append] using hp
        have e2 : x = q := by simpa using hq
        rw [← e1, ← e2]; exact h4.right.1.symm
      · intro p hp q hq
        simp only [List.mem_append, List.mem_singleton] at hp hq
        rcases hq with rfl | hq
        · rcases hp with (hp | rfl) | rfl
          · exact (n.1 p hp).1
          · exact n.2.2.2.2.1.symm
          · exact n.2.2.2.1.symm
        · rcases hp with (hp | rfl) | rfl
          · exact fun e => (n.1 p hp).2.2.2.2.2.2.1 (e ▸ hFD q hq)
          · exact ((n.2.2.1 q (hFD q hq)).2.2).symm
          · exact ((n.2.2.1 q (hFD q hq)).2.1).symm
    · unfold Wt
      have e1 : X G [b] [x] = 0 := by rw [X_symm]; omega
      have e2 : X G [y] [x] = 1 := by rw [X_symm]; omega
      have e3 : X G [b] F = X G F [b] := X_symm _ _
      have e4 : X G [y] F = 0 := by rw [X_symm]; omega
      simp only [E_append, X_append_left, X_append_right, List.length_append, E_single,
        List.length_singleton]
      omega
end t2
end ExactChords
