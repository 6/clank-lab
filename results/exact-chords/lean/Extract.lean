import PathLemma

/-! Proof of the path lemma: five stages, a long path at the bottom, and its parents. -/
namespace ExactChords
open Classical

variable {V : Type*} {G : SimpleGraph V}

theorem Stage.mono {S O O' B A H : Set V} {r : V} (st : Stage G r S O B A H) (h : O ⊆ O')
    (h' : O' ⊆ S) : Stage G r S O' B A H :=
  ⟨st.rB, st.cB, st.cH, st.AB, st.cA, st.miss, st.disj, st.HO.trans h, h', st.BS, fun u hu => by
    obtain ⟨p, hp, h1⟩ := st.par u hu; exact ⟨p, h hp, h1⟩⟩

theorem Par.mono {O O' B A H Y : Set V} {p : V} (hp : Par G O B A H Y p) (h : O ⊆ O') :
    Par G O' B A H Y p := ⟨h hp.O, hp.B, hp.H, hp.A, hp.Y⟩

theorem cont_join {L L2 : List V} {e : V} {Y1 Y2 : Set V} (h1 : Cont G (L ++ [e]) Y1)
    (h2 : Cont G L2 Y2) (hh : L2.head? = some e) (hm : ∀ x ∈ L2, x = e ∨ x ∈ Y1) (hY : Y2 ⊆ Y1) :
    Cont G (L ++ L2) Y2 := by
  obtain ⟨h3, h4, L', e', h5, h6, h7⟩ := h1
  obtain ⟨rfl, he⟩ := List.append_inj' h5 rfl
  obtain rfl : e = e' := by simpa using he
  cases L2 with
  | nil => simp at hh
  | cons z T =>
    obtain rfl : z = e := by simpa using hh
    have hz : z ∉ T := (List.nodup_cons.1 h2.1.pth.2).1
    refine cont_mk (P' := []) (ind_join.2 ⟨h3, h2.1, ?_⟩) (by simp) h2 ?_
    · intro c hc d hd
      have hd' : d ∈ Y1 := (hm d (by simp [hd])).resolve_left (fun e => hz (e ▸ hd))
      exact ⟨h7 c hc d hd', fun e => h4 c (by simp [hc]) (e ▸ hd')⟩
    · intro c hc
      exact ⟨fun h => h4 c (by simp [hc]) (hY h), fun s hs => h7 c hc s (hY hs)⟩

theorem colb_nbrs {t : ℕ} (hN : ∀ v, Colb G {w | G.Adj v w} t) (l : List V) :
    Colb G {w | ∃ p ∈ l, G.Adj p w} (l.length * t) := by
  induction l with
  | nil => exact (colb_empty _).mono (by rintro w ⟨p, hp, -⟩; simp at hp) le_rfl
  | cons a l ih =>
    refine ((hN a).union ih).mono ?_ (by simp only [List.length_cons]; ring_nf; omega)
    rintro w ⟨p, hp, hpw⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl hpw
    · exact Or.inr ⟨p, hp, hpw⟩

/-- An induced path on at least three vertices, continued into a large reservoir. -/
theorem three_path {H : Set V} {c t : ℕ} (hH : Conn G H) (hN : ∀ v, Colb G {w | G.Adj v w} t)
    (h : ¬ Colb G H (c + t + t + 1)) :
    ∃ u0 u1 u2 W e Y, Cont G (u0 :: u1 :: u2 :: W) Y ∧ (u0 :: u1 :: u2 :: W).getLast? = some e ∧
      Conn G Y ∧ ¬ Colb G Y c ∧ Y ⊆ H ∧ ∀ v ∈ u0 :: u1 :: u2 :: W, v ∈ H := by
  obtain ⟨u0, hu0⟩ := nonempty_of_not_colb h
  obtain ⟨Y0, h1, h2, h3, ρ, hρ, hρY⟩ := delete hH h (colb_singleton u0) ⟨u0, hu0, rfl⟩
  obtain rfl : ρ = u0 := hρ.2
  obtain ⟨Y1, k1, k2, k3, L1, k4, k5, k6⟩ := bridge h2 (fun h => (h1 h).2 rfl) hρY h3 (hN ρ)
  obtain ⟨-, k7, L, e1, rfl, k8, k9⟩ := id k4
  have hL : L ≠ [] := by
    rintro rfl
    obtain rfl : e1 = ρ := by simpa using k5
    obtain ⟨s, hs, h⟩ := k8
    exact (k1 hs).2 h
  obtain ⟨Y2, m1, m2, m3, L2, m4, m5, m6⟩ := bridge k2 (k7 e1 (by simp)) k8 k3 (hN e1)
  have hc := cont_join k4 m4 m5 m6 (fun x hx => (m1 hx).1)
  obtain ⟨-, -, L', e2, rfl, m8, -⟩ := id m4
  have hL' : L' ≠ [] := by
    rintro rfl
    obtain rfl : e2 = e1 := by simpa using m5
    obtain ⟨s, hs, h⟩ := m8
    exact (m1 hs).2 h
  have hmem : ∀ v ∈ L ++ (L' ++ [e2]), v ∈ H := by
    intro v hv
    have hL1 : ∀ v ∈ L ++ [e1], v ∈ H := fun v hv =>
      (k6 v hv).elim (fun h => h ▸ hρ.1) fun h => (h1 h).1
    rcases List.mem_append.1 hv with hv | hv
    · exact hL1 v (by simp [hv])
    · rcases m6 v hv with rfl | hv
      · exact hL1 v (by simp)
      · exact (h1 (k1 hv).1).1
  have hlast : (L ++ (L' ++ [e2])).getLast? = some e2 := by simp
  have hYH : Y2 ⊆ H := fun v hv => (h1 (k1 (m1 hv).1).1).1
  match L, L', hL, hL' with
  | a :: [], b :: [], _, _ => exact ⟨a, b, e2, [], e2, Y2, hc, hlast, m2, m3, hYH, hmem⟩
  | a :: [], b :: b' :: L', _, _ =>
    exact ⟨a, b, b', L' ++ [e2], e2, Y2, hc, hlast, m2, m3, hYH, hmem⟩
  | a :: a' :: [], b :: L', _, _ => exact ⟨a, a', b, L' ++ [e2], e2, Y2, hc, hlast, m2, m3, hYH, hmem⟩
  | a :: a' :: a'' :: L, b :: L', _, _ =>
    exact ⟨a, a', a'', L ++ (b :: L' ++ [e2]), e2, Y2, hc, hlast, m2, m3, hYH, hmem⟩

theorem ladder {R : List V} {a p q w : V} {W : List V} {H : Set V} (hR : Ind G (R ++ [a]))
    (hRH : ∀ c ∈ R, ∀ d ∈ H, ¬ G.Adj c d ∧ c ≠ d) (haH : a ∉ H) (hp : p ∈ H) (hq : q ∈ H)
    (hW : ∀ v ∈ w :: W, v ∈ H) (hI : Ind G (w :: W)) (hap : G.Adj a p) (hpq : G.Adj p q)
    (hqw : G.Adj q w) (haq : ¬ G.Adj a q) (haW : ∀ v ∈ w :: W, ¬ G.Adj a v)
    (hpW : ∀ v ∈ w :: W, ¬ G.Adj p v ∧ p ≠ v) (hqW : ∀ v ∈ W, ¬ G.Adj q v ∧ q ≠ v) :
    Ind G ((R ++ [a]) ++ p :: q :: w :: W) := by
  rw [List.append_assoc, List.singleton_append, ind_glue]
  refine ⟨hR, ⟨hpq, hpW, hqw, hqW, hI⟩, hap, ?_, ?_⟩
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨haq, fun e => haH (e ▸ hq)⟩
    · exact ⟨haW d hd, fun e => haH (e ▸ hW d hd)⟩
  · intro c hc d hd
    refine hRH c hc d ?_
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hp
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact hq
      · exact hW d hd

/-- Chromatic number used up by the path lemma. -/
def big (B t : ℕ) : ℕ :=
  let c5 := B + 11 * t + t + t + 1
  let c4 := c5 + c5 + t
  let c3 := c4 + c4 + t
  let c2 := c3 + c3 + t
  let c1 := c2 + c2 + t
  c1 + c1

set_option maxHeartbeats 2000000 in
/-- **Path lemma.** -/
theorem path_lemma {S : Set V} {r : V} {B t : ℕ} (hS : Conn G S) (hr : r ∉ S) (hs : Sees G r S)
    (hN : ∀ v, Colb G {w | G.Adj v w} t) (h : ¬ Colb G S (big B t)) :
    ∃ K e Y, Placed G K r e S Y ∧ Y ⊆ S ∧ Conn G Y ∧ ¬ Colb G Y B := by
  by_cases hno : ∃ pre D suf e Y, Placed G (.t1 pre D suf) r e S Y ∧ Y ⊆ S ∧ Conn G Y ∧
      ¬ Colb G Y B
  · obtain ⟨pre, D, suf, e, Y, h⟩ := hno
    exact ⟨_, e, Y, h⟩
  unfold big at h
  obtain ⟨A1, H1, s1, h1⟩ := first_stage hS hr hs hN h (by omega)
  obtain ⟨B2, A2, H2, s2, a2, h2⟩ := next_stage s1 hN h1 (by omega)
  obtain ⟨B3, A3, H3, s3, a3, h3⟩ := next_stage s2 hN h2 (by omega)
  obtain ⟨B4, A4, H4, s4, a4, h4⟩ := next_stage s3 hN h3 (by omega)
  obtain ⟨B5, A5, H5, s5, a5, h5⟩ := next_stage s4 hN h4 (by omega)
  obtain ⟨u0, u1, u2, W0, e0, Y0, q1, q2, q3, q4, q5, q6⟩ := three_path s5.cH hN h5
  have i5 := s5.HO
  have i4 := s4.HO
  have i3 := s3.HO
  have i2 := s2.HO
  have m0 : u0 ∈ H5 := q6 u0 (by simp)
  have m1 : u1 ∈ H5 := q6 u1 (by simp)
  have m2 : u2 ∈ H5 := q6 u2 (by simp)
  obtain ⟨a, a01, a02, a03, a04, a05⟩ := s1.par u0 (i2 (i3 (i4 (i5 m0))))
  obtain ⟨p20, b01, b02, b03, b04, b05⟩ := s2.par u0 (i3 (i4 (i5 m0)))
  obtain ⟨b, b11, b12, b13, b14, b15⟩ := s2.par u1 (i3 (i4 (i5 m1)))
  obtain ⟨p30, c01, c02, c03, c04, c05⟩ := s3.par u0 (i4 (i5 m0))
  obtain ⟨u, c11, c12, c13, c14, c15⟩ := s3.par u1 (i4 (i5 m1))
  obtain ⟨p40, d01, d02, d03, d04, d05⟩ := s4.par u0 (i5 m0)
  obtain ⟨p41, d11, d12, d13, d14, d15⟩ := s4.par u1 (i5 m1)
  obtain ⟨v1, d21, d22, d23, d24, d25⟩ := s4.par u2 (i5 m2)
  obtain ⟨p50, e01, e02, e03, e04, e05⟩ := s5.par u0 m0
  obtain ⟨p51, e11, e12, e13, e14, e15⟩ := s5.par u1 m1
  obtain ⟨v2, e21, e22, e23, e24, e25⟩ := s5.par u2 m2
  obtain ⟨-, n1, L0, e0', n2, n3, n4⟩ := id q1
  obtain rfl : e0' = e0 := by
    have := congrArg List.getLast? n2
    rw [q2] at this
    simpa using this.symm
  obtain ⟨Y, y1, y2, y3, L, y4, y5, y6⟩ := bridge q3 (n1 e0' (by rw [n2]; simp)) n3 q4
    (colb_nbrs hN [a, p20, b, p30, u, p40, p41, v1, p50, p51, v2])
  have hYH : Y ⊆ H5 := fun v hv => q5 (y1 hv).1
  have hmiss : ∀ p ∈ [a, p20, b, p30, u, p40, p41, v1, p50, p51, v2], Miss G p Y :=
    fun p hp s hs hps => (y1 hs).2 ⟨p, hp, hps⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmiss
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11⟩ := hmiss
  -- the long path
  have hP : ∃ W, Cont G (u0 :: u1 :: u2 :: W) Y ∧ ∀ v ∈ u0 :: u1 :: u2 :: W, v ∈ H5 := by
    have hj := cont_join (n2 ▸ q1) y4 y5 y6 (fun x hx => (y1 hx).1)
    have hm : ∀ v ∈ L0 ++ L, v ∈ H5 := by
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact q6 v (by rw [n2]; simp [hv])
      · rcases y6 v hv with rfl | hv
        · exact q6 v (by rw [n2]; simp)
        · exact q5 hv
    cases L with
    | nil => simp at y5
    | cons z L =>
      obtain rfl : z = e0' := by simpa using y5
      have e : L0 ++ z :: L = u0 :: u1 :: u2 :: (W0 ++ L) := by
        rw [show L0 ++ z :: L = (L0 ++ [z]) ++ L by simp, ← n2]; simp
      rw [e] at hj hm
      exact ⟨_, hj, hm⟩
  obtain ⟨W, hP, hPH⟩ := hP
  have hYS : Y ⊆ S := fun v hv => s1.HO (i2 (i3 (i4 (i5 (hYH hv)))))
  have hno : ∀ pre D suf e, ¬ Placed G (.t1 pre D suf) r e S Y := fun pre D suf e hp =>
    hno ⟨pre, D, suf, e, Y, hp, hYS, y2, y3⟩
  -- reservoirs and stages, seen from the outer ones
  have Y4 : Y ⊆ H4 := hYH.trans i5
  have Y3 : Y ⊆ H3 := Y4.trans i4
  have Y2 : Y ⊆ H2 := Y3.trans i3
  have Y1 : Y ⊆ H1 := Y2.trans i2
  have P4 : ∀ v ∈ u0 :: u1 :: u2 :: W, v ∈ H4 := fun v hv => i5 (hPH v hv)
  have P3 : ∀ v ∈ u0 :: u1 :: u2 :: W, v ∈ H3 := fun v hv => i4 (P4 v hv)
  have P2 : ∀ v ∈ u0 :: u1 :: u2 :: W, v ∈ H2 := fun v hv => i3 (P3 v hv)
  have P1 : ∀ v ∈ u0 :: u1 :: u2 :: W, v ∈ H1 := fun v hv => i2 (P2 v hv)
  have tl : ∀ {H : Set V}, (∀ v ∈ u0 :: u1 :: u2 :: W, v ∈ H) → ∀ v ∈ u1 :: u2 :: W, v ∈ H :=
    fun h v hv => h v (List.mem_cons_of_mem _ hv)
  have hP' : Cont G (u1 :: u2 :: W) Y := by
    obtain ⟨g1, g2, L, e, g3, g4, g5⟩ := hP
    refine ⟨g1.tail, fun x hx => g2 x (List.mem_cons_of_mem _ hx), ?_⟩
    cases L with
    | nil => simp at g3
    | cons z L => exact ⟨L, e, by simpa using (List.cons.inj g3).2, g4,
        fun x hx => g5 x (List.mem_cons_of_mem _ hx)⟩
  have hP'' : Cont G (u2 :: W) Y := by
    obtain ⟨g1, g2, L, e, g3, g4, g5⟩ := hP'
    refine ⟨g1.tail, fun x hx => g2 x (List.mem_cons_of_mem _ hx), ?_⟩
    cases L with
    | nil => simp at g3
    | cons z L => exact ⟨L, e, by simpa using (List.cons.inj g3).2, g4,
        fun x hx => g5 x (List.mem_cons_of_mem _ hx)⟩
  have s31 := s3.mono i2 s2.OS
  have s41 := s4.mono (i3.trans i2) s2.OS
  have s42 := s4.mono i3 s3.OS
  have s51 := s5.mono ((i4.trans i3).trans i2) s2.OS
  have s52 := s5.mono (i4.trans i3) s3.OS
  have s53 := s5.mono i4 s4.OS
  have A31 := a3.trans i2
  have A42 := a4.trans i3
  have A41 := A42.trans i2
  have A53 := a5.trans i4
  have A52 := A53.trans i3
  have A51 := A52.trans i2
  have pa : Par G S A1 A1 H1 Y a := ⟨a01, a02, a03, a05, z1⟩
  have p2' : Par G H1 B2 A2 H2 Y p20 := ⟨b01, b02, b03, b05, z2⟩
  have pb : Par G H1 B2 A2 H2 Y b := ⟨b11, b12, b13, b15, z3⟩
  have p3' : Par G H2 B3 A3 H3 Y p30 := ⟨c01, c02, c03, c05, z4⟩
  have pu : Par G H2 B3 A3 H3 Y u := ⟨c11, c12, c13, c15, z5⟩
  have p4' : Par G H3 B4 A4 H4 Y p40 := ⟨d01, d02, d03, d05, z6⟩
  have p4'' : Par G H3 B4 A4 H4 Y p41 := ⟨d11, d12, d13, d15, z7⟩
  have pv1 : Par G H3 B4 A4 H4 Y v1 := ⟨d21, d22, d23, d25, z8⟩
  have p5' : Par G H4 B5 A5 H5 Y p50 := ⟨e01, e02, e03, e05, z9⟩
  have p5'' : Par G H4 B5 A5 H5 Y p51 := ⟨e11, e12, e13, e15, z10⟩
  have pv2 : Par G H4 B5 A5 H5 Y v2 := ⟨e21, e22, e23, e25, z11⟩
  -- the forced edges and non-edges
  obtain ⟨ab, D, D0, DH, DY, D1, D2, D3⟩ := pc1 hno s1 s2 a2 Y2 P2 hP pa p2' pb a04 b04 b14
  have au := (pc1 hno s1 s31 A31 Y3 P3 hP pa (p3'.mono i2) (pu.mono i2) a04 c04 c14).1
  have bv1 := (pc1 hno s2 s42 A42 Y4 (tl P4) hP' pb (p4''.mono i3) (pv1.mono i3) b14 d14 d24).1
  have bv2 := (pc1 hno s2 s52 A52 hYH (tl hPH) hP' pb (p5''.mono (i4.trans i3))
    (pv2.mono (i4.trans i3)) b14 e14 e24).1
  have uv1 := (pc1 hno s3 s4 a4 Y4 (tl P4) hP' pu p4'' pv1 c14 d14 d24).1
  have uv2 := (pc1 hno s3 s53 A53 hYH (tl hPH) hP' pu (p5''.mono i4) (pv2.mono i4) c14 e14 e24).1
  have bu := pc0 hno s2 s3 Y3 (tl P3) hP' pb pu b14 c14
  have v12 := pc0 hno s4 s5 hYH (fun v hv => tl hPH v (List.mem_cons_of_mem _ hv)) hP'' pv1 pv2 d24 e24
  have av1 := pc2 hno s1 s41 A41 Y4 P4 hP pa (p4'.mono (i3.trans i2)) (pv1.mono (i3.trans i2))
    a04 d04 d24
  have av2 := pc2 hno s1 s51 A51 hYH hPH hP pa (p5'.mono ((i4.trans i3).trans i2))
    (pv2.mono ((i4.trans i3).trans i2)) a04 e04 e24
  -- contacts of the parents with the long path
  have oa := only (L1 := []) (pr_rule hno s1 Y1 pa P1 hP) a04
  have ob := only (L1 := [u0]) (L2 := u2 :: W) (pr_rule hno s2 Y2 pb P2 hP) b14
  have ou := only (L1 := [u0]) (L2 := u2 :: W) (pr_rule hno s3 Y3 pu P3 hP) c14
  have o1 := only (L1 := [u0, u1]) (L2 := W) (pr_rule hno s4 Y4 pv1 P4 hP) d24
  have o2 := only (L1 := [u0, u1]) (L2 := W) (pr_rule hno s5 hYH pv2 hPH hP) e24
  obtain ⟨R, hR0, hR1, hR2, hR3⟩ := root_path s1.cB s1.rB a02 a05
  have hRH : ∀ c ∈ R, ∀ d ∈ H1, ¬ G.Adj c d ∧ c ≠ d := fun c hc d hd =>
    ⟨s1.miss c (hR3 c hc) d hd, fun e => s1.disj c (hR3 c hc) (e ▸ hd)⟩
  have hu1 : u ∈ H1 := i2 c11
  have hv1 : v1 ∈ H1 := i2 (i3 d21)
  have hv2 : v2 ∈ H1 := i2 (i3 (i4 e21))
  have hPn := hP.1.pth.2
  have hu02 : ∀ v ∈ u2 :: W, ¬ G.Adj u0 v ∧ u0 ≠ v := hP.1.2.1
  have hu1W : ∀ v ∈ W, ¬ G.Adj u1 v ∧ u1 ≠ v := hP.1.2.2.2.1
  have hsuf1 : ∀ v ∈ u2 :: W, v ∈ H1 := fun v hv => P1 v (by simp at hv ⊢; tauto)
  have haW : ∀ v ∈ u2 :: W, ¬ G.Adj a v := fun v hv => oa v (Or.inr (by simp at hv ⊢; tauto))
  have hbH : ∀ v ∈ u0 :: u1 :: u2 :: W, b ≠ v := fun v hv e => b13 (e ▸ P2 v hv)
  have huH : ∀ v ∈ u0 :: u1 :: u2 :: W, u ≠ v := fun v hv e => c13 (e ▸ P3 v hv)
  have hv1H : ∀ v ∈ u0 :: u1 :: u2 :: W, v1 ≠ v := fun v hv e => d23 (e ▸ P4 v hv)
  have hv2H : ∀ v ∈ u0 :: u1 :: u2 :: W, v2 ≠ v := fun v hv e => e23 (e ▸ hPH v hv)
  have hbu : b ≠ u := fun e => b13 (e ▸ c11)
  have hv12 : v1 ≠ v2 := fun e => d23 (e ▸ e21)
  have hbW : ∀ v ∈ u2 :: W, ¬ G.Adj b v ∧ b ≠ v := fun v hv =>
    ⟨ob v (Or.inr hv), hbH v (by simp at hv ⊢; tauto)⟩
  have huW : ∀ v ∈ u2 :: W, ¬ G.Adj u v ∧ u ≠ v := fun v hv =>
    ⟨ou v (Or.inr hv), huH v (by simp at hv ⊢; tauto)⟩
  have hv1W : ∀ v ∈ W, ¬ G.Adj v1 v ∧ v1 ≠ v := fun v hv =>
    ⟨o1 v (Or.inr hv), hv1H v (by simp [hv])⟩
  have hv2W : ∀ v ∈ W, ¬ G.Adj v2 v ∧ v2 ≠ v := fun v hv =>
    ⟨o2 v (Or.inr hv), hv2H v (by simp [hv])⟩
  have m0' : u0 ∈ H1 := P1 u0 (by simp)
  have m1' : u1 ∈ H1 := P1 u1 (by simp)
  have hsufI : Ind G (u2 :: W) := hP''.1
  have hu12 : G.Adj u1 u2 := hP.1.2.2.1
  obtain ⟨-, r2, Lz, ez, r3, r4, r5⟩ := id hP''
  have hlast : (u2 :: W).getLast? = some ez := by rw [r3]; simp
  have hall : ∀ v ∈ (Kd.t2 (R ++ [a]) u0 u1 b D u v1 v2 (u2 :: W)).verts,
      v ∈ R ∨ v = a ∨ v = u0 ∨ v = u1 ∨ v = b ∨ v = u ∨ v = v1 ∨ v = v2 ∨ v ∈ D ∨ v ∈ u2 :: W := by
    intro v hv; simp [Kd.verts] at hv ⊢; tauto
  have hx0 : ∀ v, v = u0 ∨ v = u1 → v ∉ Y ∧ Miss G v Y := by
    obtain ⟨-, g2, L, e, g3, -, g5⟩ := hP
    rintro v hv
    refine ⟨g2 v (by simp; tauto), g5 v ?_⟩
    match L with
    | [] => simp at g3
    | [z] => simp at g3
    | z :: z' :: L => simp at g3 ⊢; rcases hv with h | h <;> simp [h, g3.1, g3.2.1]
  refine ⟨.t2 (R ++ [a]) u0 u1 b D u v1 v2 (u2 :: W), ez, Y,
    ⟨⟨by simp, D0, by simp, ?_, ?_, D1, ?_, D3, ?_, ?_, ⟨bu, hbu⟩, ⟨v12, hv12⟩, bv2, uv1⟩,
    ?_, hlast, ?_, ?_, ?_, r4⟩, hYS, y2, y3⟩
  · exact ladder hR1 hRH a03 m0' m1' hsuf1 hsufI a04 hP.1.1 hu12 (oa u1 (by simp)) haW hu02 hu1W
  · exact ladder hR1 hRH a03 b11 m1' hsuf1 hsufI ab b14 hu12 (oa u1 (by simp)) haW hbW hu1W
  · intro c hc d hd
    rcases List.mem_append.1 hc with hc | hc
    · exact hRH c hc d (DH d hd)
    · rw [List.mem_singleton.1 hc]
      exact ⟨D2 d hd, fun e => a03 (e ▸ DH d hd)⟩
  · exact ladder hR1 hRH a03 b11 hv1 hsuf1 hsufI ab bv1 d24 av1 haW hbW hv1W
  · exact ladder hR1 hRH a03 hu1 hv2 hsuf1 hsufI au uv2 e24 av2 haW huW hv2W
  · show (R ++ [a]).head? = some r
    rw [List.head?_append, hR2]; rfl
  · have hH1S : ∀ v ∈ H1, v = r ∨ v ∈ S := fun v hv => Or.inr (s1.HO hv)
    intro v hv
    rcases hall v hv with hv | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hv | hv
    · exact s1.BS (hR3 v hv)
    · exact Or.inr a01
    all_goals first
      | exact hH1S _ (by assumption)
      | exact hH1S _ b11
      | exact hH1S _ (DH v hv)
      | exact hH1S _ (hsuf1 v hv)
  · intro v hv
    rcases hall v hv with hv | rfl | h | h | rfl | rfl | rfl | rfl | hv | hv
    · exact fun h => s1.disj v (hR3 v hv) (Y1 h)
    · exact fun h => a03 (Y1 h)
    · exact (hx0 v (Or.inl h)).1
    · exact (hx0 v (Or.inr h)).1
    · exact fun h => b13 (Y2 h)
    · exact fun h => c13 (Y3 h)
    · exact fun h => d23 (Y4 h)
    · exact fun h => e23 (hYH h)
    · exact (DY v hv).1
    · exact r2 v hv
  · intro v hv hve
    rcases hall v hv with hv | rfl | h | h | rfl | rfl | rfl | rfl | hv | hv
    · exact fun s hs => s1.miss v (hR3 v hv) s (Y1 hs)
    · exact z1
    · exact (hx0 v (Or.inl h)).2
    · exact (hx0 v (Or.inr h)).2
    · exact z3
    · exact z5
    · exact z8
    · exact z11
    · exact (DY v hv).2
    · rw [r3] at hv
      rcases List.mem_append.1 hv with h | h
      · exact r5 v h
      · exact absurd (List.mem_singleton.1 h) hve

end ExactChords
