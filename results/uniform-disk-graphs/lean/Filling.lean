import AreaForm

/-!
# A linear bound for the signed area of loops

`Surgery` lists what the surgery process of the paper gives for a finite family of
meridians and a guide `x`. From it alone we bound the signed area sum of every closed
walk by a fixed multiple of its length.
-/

open SimpleGraph

namespace DiskGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- A run of `N` simultaneous surgeries towards `x`, defined on a finite family `A`. -/
structure Surgery (G : SimpleGraph V) (x : V) (A : Finset V) (N : ℕ) (F : ℕ → V → V) :
    Prop where
  start : ∀ v ∈ A, F 0 v = v
  guide : ∀ t ≤ N, F t x = x
  step : ∀ t < N, ∀ v ∈ A, G.dist (F t v) (F (t + 1) v) ≤ 2
  edge : ∀ t ≤ N, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → G.dist (F t u) (F t v) ≤ 1
  finish : ∀ v ∈ A, G.dist x (F N v) ≤ 1
  fourEdge : ∀ t ≤ N, ∀ P ∈ A, ∀ E ∈ A, ∀ M ∈ A, ∀ B ∈ A, ∀ Q ∈ A,
    G.Adj P E → G.Adj E M → G.Adj M B → G.Adj B Q → G.dist P Q = 4 →
    10 ≤ G.dist M (F t M) → G.dist (F t P) (F t Q) ≤ 3

/-- Every finite family has a surgery run towards each of its members. -/
def HasSurgery (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ (A : Finset V), ∀ x ∈ A, ∃ N F, Surgery G x A N F

theorem Surgery.walk {x : V} {A : Finset V} {N : ℕ} {F : ℕ → V → V}
    (S : Surgery G x A N F) (hG : G.Connected) {t : ℕ} (ht : t ≤ N) {u v : V}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ A) :
    G.dist (F t u) (F t v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have h1 := S.edge t ht u (hp u (by simp)) w (hp w (by simp)) e
    have h2 := ih (fun z hz => hp z (by simp [hz]))
    have h3 := hG.dist_triangle (u := F t u) (v := F t w) (w := F t v)
    rw [Walk.length_cons]; omega

/-- Error made by exchanging one block for its image. -/
def faceBound : ℤ := 33050

/-- The constant in the area bound. -/
def areaBound : ℤ := 96250

/-- One face: an old path of at most four edges, a new one of at most three, and two
connecting pairs at distance at most `125`. -/
theorem face {f g : V → ℤ} (hf : Lip G f) (hg : Lip G g) (hG : G.Connected)
    {u v u' v' : V} (p : G.Walk u v) (q : G.Walk u' v') (hp : p.length ≤ 4)
    (hq : q.length ≤ 3) (hu : G.dist u u' ≤ 125) (hv : G.dist v v' ≤ 125) :
    |area f g p + form f g v v' - area f g q - form f g u u'| ≤ faceBound := by
  have hp' : (p.length : ℤ) ≤ 4 := by exact_mod_cast hp
  have hq' : (q.length : ℤ) ≤ 3 := by exact_mod_cast hq
  have hu' : (G.dist u u' : ℤ) ≤ 125 := by exact_mod_cast hu
  have hv' : (G.dist v v' : ℤ) ≤ 125 := by exact_mod_cast hv
  have b0 : |f u' - f u| ≤ 125 := by
    have := hf.dist hG u u'
    rw [abs_sub_comm]; linarith
  have b1 : |f v - f u| ≤ 4 := by
    have := hf.walk p; rw [abs_sub_comm]; linarith
  have b2 : |f v' - f u| ≤ 129 := by
    have h1 := hf.walk p
    have h2 := hf.dist hG v v'
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have a1 := area_short hf hg p (f u) 0 (by simp)
  have a2 := area_short hf hg q (f u) 125 b0
  have a3 := form_short (f := f) (g := g) (u := v) (v := v') (f u) 4 129 125 b1 b2
    ((hg.dist hG v v').trans hv')
  have a4 := form_short (f := f) (g := g) (u := u) (v := u') (f u) 0 125 125 (by simp) b0
    ((hg.dist hG u u').trans hu')
  have c1 : 2 * (0 + (p.length : ℤ)) * p.length ≤ 32 := by nlinarith [Int.natCast_nonneg p.length]
  have c2 : 2 * (125 + (q.length : ℤ)) * q.length ≤ 768 := by
    nlinarith [Int.natCast_nonneg q.length]
  unfold faceBound
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- The connecting path at an end of the stretch. -/
theorem connector {f g : V → ℤ} (hf : Lip G f) (hg : Lip G g)
    {u v : V} (p : G.Walk u v) (hp : p.length ≤ 9) :
    |area f g p - form f g u v| ≤ 243 := by
  have hp' : (p.length : ℤ) ≤ 9 := by exact_mod_cast hp
  have a1 := area_short hf hg p (f u) 0 (by simp)
  have a2 := form_short (f := f) (g := g) (u := u) (v := v) (f u) 0 9 9 (by simp)
    (by have := hf.walk p; rw [abs_sub_comm]; linarith) ((hg.walk p).trans hp')
  have c1 : 2 * (0 + (p.length : ℤ)) * p.length ≤ 162 := by
    nlinarith [Int.natCast_nonneg p.length]
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Exchange `k` blocks of four edges, and then `r` single edges. -/
theorem exchange {f g : V → ℤ} (hf : Lip G f) (hg : Lip G g) (hG : G.Connected)
    (s : ℕ → V) (n : ℕ) (hs : ∀ i < n, G.Adj (s i) (s (i + 1))) (F : V → V)
    (hF1 : ∀ i < n, G.dist (F (s i)) (F (s (i + 1))) ≤ 1)
    (hm : ∀ i ≤ n, G.dist (s i) (F (s i)) ≤ 125) (p q : ℕ) (hq : q ≤ n)
    (hF4 : ∀ i, p ≤ i → i + 4 ≤ q → G.dist (F (s i)) (F (s (i + 4))) ≤ 3) :
    ∀ k r : ℕ, p + 4 * k + r ≤ q → ∃ w : G.Walk (F (s p)) (F (s (p + 4 * k + r))),
      w.length ≤ 3 * k + r ∧
      |seqArea f g s p (p + 4 * k + r) + form f g (s (p + 4 * k + r)) (F (s (p + 4 * k + r)))
        - area f g w - form f g (s p) (F (s p))| ≤ faceBound * (k + r) := by
  have single : ∀ (a b l : ℕ), p ≤ a → a ≤ b → b ≤ q → b ≤ a + 4 →
      G.dist (F (s a)) (F (s b)) ≤ l → l ≤ 3 → ∀ (w : G.Walk (F (s p)) (F (s a))) (e : ℤ),
      |seqArea f g s p a + form f g (s a) (F (s a)) - area f g w - form f g (s p) (F (s p))| ≤ e →
      ∃ w' : G.Walk (F (s p)) (F (s b)), w'.length ≤ w.length + l ∧
      |seqArea f g s p b + form f g (s b) (F (s b)) - area f g w' - form f g (s p) (F (s p))|
        ≤ e + faceBound := by
    intro a b l h1 h2 h3 h4 h5 h5' w e h6
    obtain ⟨o, o1, o2, -⟩ := exists_segment f g s n hs h2 (by omega)
    obtain ⟨v, v1⟩ := hG.exists_walk_length_eq_dist (F (s a)) (F (s b))
    refine ⟨w.append v, by rw [Walk.length_append]; omega, ?_⟩
    have := face hf hg hG o v (by omega) (by omega) (hm a (by omega)) (hm b (by omega))
    rw [area_append, seqArea_add f g s h1 h2, ← o2]
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2, h6.1, h6.2]
  intro k r
  induction r with
  | zero =>
    induction k with
    | zero => intro _; exact ⟨.nil, by simp, by simp [seqArea_self]⟩
    | succ k ih =>
      intro h
      obtain ⟨w, w1, w2⟩ := ih (by omega)
      obtain ⟨w', w1', w2'⟩ := single (p + 4 * k + 0) (p + 4 * (k + 1) + 0) 3 (by omega)
        (by omega) (by omega) (by omega) (hF4 _ (by omega) (by omega)) le_rfl w _ w2
      refine ⟨w', by omega, w2'.trans (le_of_eq ?_)⟩
      push_cast; ring
  | succ r ih =>
    intro h
    obtain ⟨w, w1, w2⟩ := ih (by omega)
    obtain ⟨w', w1', w2'⟩ := single (p + 4 * k + r) (p + 4 * k + (r + 1)) 1 (by omega)
      (by omega) (by omega) (by omega) (hF1 _ (by omega)) (by omega) w _ w2
    refine ⟨w', by omega, w2'.trans (le_of_eq ?_)⟩
    push_cast; ring

theorem seqArea_walk (f g : V → ℤ) {u v : V} (c : G.Walk u v) :
    area f g c = seqArea f g c.getVert 0 c.length := by
  induction c with
  | nil => simp [seqArea]
  | cons h p ih =>
    rw [area_cons, ih, Walk.length_cons, seqArea, seqArea, ← Finset.range_eq_Ico,
      ← Finset.range_eq_Ico, Finset.sum_range_succ']
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero]
    rw [add_comm]

/-- **Linear filling.** The signed area sum of a closed walk is at most a fixed multiple
of its length. -/
theorem area_le (h : HasSurgery G) {f g : V → ℤ} (hf : Lip G f) (hg : Lip G g) :
    ∀ (n : ℕ) (x : V) (c : G.Walk x x), c.length = n → |area f g c| ≤ areaBound * n := by
  classical
  obtain ⟨hG, hS⟩ := h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x c hc
  by_cases near : ∀ w ∈ c.support, G.dist w x ≤ 125
  · have := area_ball hg (f x) 125 c (fun w hw => (hf.dist hG w x).trans
      (by exact_mod_cast near w hw))
    rw [hc] at this
    simp only [sub_self, mul_zero, sub_zero] at this
    refine this.trans ?_
    unfold areaBound
    nlinarith [Int.natCast_nonneg n]
  push Not at near
  obtain ⟨w0, hw0, far⟩ := near
  obtain ⟨i0, hi0, hi0'⟩ := (Walk.mem_support_iff_exists_getVert).1 hw0
  set s := c.getVert with hsdef
  have hs : ∀ i < n, G.Adj (s i) (s (i + 1)) := fun i hi => c.adj_getVert_succ (by omega)
  have s0 : s 0 = x := c.getVert_zero
  have sn : s n = x := by rw [← hc]; exact c.getVert_length
  choose geo hgeo using fun u v => hG.exists_walk_length_eq_dist u v
  let A : Finset V := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion
    fun ij => (geo (s ij.1) (s ij.2)).support.toFinset
  have hA : ∀ i ≤ n, ∀ j ≤ n, ∀ w ∈ (geo (s i) (s j)).support, w ∈ A := by
    intro i hi j hj w hw
    simp only [A, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range]
    exact ⟨(i, j), ⟨by omega, by omega⟩, by simpa using hw⟩
  have hsA : ∀ i ≤ n, s i ∈ A := fun i hi => hA i hi i hi _ (Walk.start_mem_support _)
  obtain ⟨N, F, S⟩ := hS A x (by rw [← s0]; exact hsA 0 (by omega))
  -- the first stage at which some vertex has moved by 124
  have ex : ∃ t, t ≤ N ∧ ∃ i ≤ n, 124 ≤ G.dist (s i) (F t (s i)) := by
    refine ⟨N, le_rfl, i0, by omega, ?_⟩
    have h1 := S.finish (s i0) (hsA i0 (by omega))
    have h2 := hG.dist_triangle (u := s i0) (v := F N (s i0)) (w := x)
    rw [G.dist_comm (u := F N (s i0))] at h2
    rw [← hi0] at far
    omega
  obtain ⟨htN, im, him, hbig⟩ := Nat.find_spec ex
  set t := Nat.find ex with ht
  have hsmall : ∀ i ≤ n, G.dist (s i) (F t (s i)) ≤ 125 := by
    intro i hi
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, S.start _ (hsA i hi)]; simp
    · have hnot := Nat.find_min ex (m := t - 1) (by omega)
      push Not at hnot
      have h1 := hnot (by omega) i hi
      have h2 := S.step (t - 1) (by omega) (s i) (hsA i hi)
      rw [Nat.sub_add_cancel hpos] at h2
      have h3 := hG.dist_triangle (u := s i) (v := F (t - 1) (s i)) (w := F t (s i))
      omega
  have hF1 : ∀ i < n, G.dist (F t (s i)) (F t (s (i + 1))) ≤ 1 := fun i hi =>
    S.edge t htN _ (hsA i (by omega)) _ (hsA (i + 1) (by omega)) (hs i hi)
  have hslow : ∀ i < n, G.dist (s i) (F t (s i)) ≤ G.dist (s (i + 1)) (F t (s (i + 1))) + 2 ∧
      G.dist (s (i + 1)) (F t (s (i + 1))) ≤ G.dist (s i) (F t (s i)) + 2 := by
    intro i hi
    have h1 := hF1 i hi
    have h2 : G.dist (s i) (s (i + 1)) = 1 := dist_eq_one_iff_adj.2 (hs i hi)
    have a1 := hG.dist_triangle (u := s i) (v := s (i + 1)) (w := F t (s i))
    have a2 := hG.dist_triangle (u := s (i + 1)) (v := F t (s (i + 1))) (w := F t (s i))
    have a3 := hG.dist_triangle (u := s (i + 1)) (v := s i) (w := F t (s (i + 1)))
    have a4 := hG.dist_triangle (u := s i) (v := F t (s i)) (w := F t (s (i + 1)))
    rw [G.dist_comm (u := F t (s (i + 1)))] at a2
    rw [G.dist_comm (u := s (i + 1)) (v := s i)] at a3
    omega
  set m := fun i => G.dist (s i) (F t (s i)) with hmdef
  have m0 : m 0 = 0 := by simp only [hmdef, s0, S.guide t htN, dist_self]
  have mn : m n = 0 := by simp only [hmdef, sn, S.guide t htN, dist_self]
  -- the ends of the stretch
  obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p ≤ im, m p < 10 ∧ ∀ i, p < i → i ≤ im → 10 ≤ m i := by
    obtain ⟨P, hPd⟩ : ∃ P, P = (Finset.range (im + 1)).filter fun i => m i < 10 := ⟨_, rfl⟩
    have hmem : ∀ i, i ∈ P ↔ i < im + 1 ∧ m i < 10 := by
      intro i; rw [hPd, Finset.mem_filter, Finset.mem_range]
    have hP : P.Nonempty := ⟨0, (hmem 0).2 ⟨by omega, by omega⟩⟩
    have h1 := (hmem _).1 (P.max'_mem hP)
    refine ⟨P.max' hP, by omega, h1.2, fun i h2 h3 => ?_⟩
    by_contra h4
    have := P.le_max' i ((hmem i).2 ⟨by omega, by omega⟩)
    omega
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ : ∃ q, im ≤ q ∧ q ≤ n ∧ m q < 10 ∧
      ∀ i, im ≤ i → i < q → 10 ≤ m i := by
    have hex : ∃ q, im ≤ q ∧ m q < 10 := ⟨n, him, by omega⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨him, by omega⟩,
      (Nat.find_spec hex).2, fun i h1 h2 => ?_⟩
    by_contra h3
    exact Nat.find_min hex h2 ⟨h1, by omega⟩
  have hbig' : 124 ≤ m im := hbig
  have up : ∀ d, p + d ≤ n → m (p + d) ≤ m p + 2 * d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := (hslow (p + d) (by omega)).2
      simp only [hmdef] at *
      rw [← add_assoc]
      omega
  have down : ∀ d, im + d ≤ n → m im ≤ m (im + d) + 2 * d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := (hslow (im + d) (by omega)).1
      simp only [hmdef] at *
      rw [← add_assoc]
      omega
  have long : p + 116 ≤ q := by
    have h1 := up (im - p) (by omega)
    have h2 := down (q - im) (by omega)
    rw [show p + (im - p) = im by omega] at h1
    rw [show im + (q - im) = q by omega] at h2
    omega
  have hmid : ∀ i, p < i → i < q → 10 ≤ m i := by
    intro i h1 h2
    rcases le_total i im with h | h
    · exact hp3 i h1 h
    · exact hq4 i h h2
  have hF4 : ∀ i, p ≤ i → i + 4 ≤ q → G.dist (F t (s i)) (F t (s (i + 4))) ≤ 3 := by
    intro i h1 h2
    have hd : G.dist (s i) (s (i + 4)) ≤ 4 := by
      obtain ⟨w, w1, -, -⟩ := exists_segment f g s n hs (show i ≤ i + 4 by omega) (by omega)
      have := G.dist_le w
      omega
    rcases Nat.lt_or_ge (G.dist (s i) (s (i + 4))) 4 with h3 | h3
    · have := S.walk hG htN (geo (s i) (s (i + 4))) (hA i (by omega) (i + 4) (by omega))
      rw [hgeo] at this
      omega
    · exact S.fourEdge t htN (s i) (hsA _ (by omega)) (s (i + 1)) (hsA _ (by omega))
        (s (i + 2)) (hsA _ (by omega)) (s (i + 3)) (hsA _ (by omega)) (s (i + 4))
        (hsA _ (by omega)) (hs i (by omega)) (hs (i + 1) (by omega)) (hs (i + 2) (by omega))
        (hs (i + 3) (by omega)) (by omega) (hmid (i + 2) (by omega) (by omega))
  obtain ⟨k, r, hr, hkr⟩ : ∃ k r : ℕ, r ≤ 3 ∧ p + 4 * k + r = q :=
    ⟨(q - p) / 4, (q - p) % 4, by omega, by omega⟩
  obtain ⟨w, w1, w2⟩ := exchange hf hg hG s n hs (F t) hF1 hsmall p q hq2 hF4 k r hkr.le
  subst hkr
  obtain ⟨a, a1, a2, -⟩ := exists_segment f g s n hs (Nat.zero_le p) (by omega)
  obtain ⟨b, b1, b2, -⟩ := exists_segment f g s n hs hq2 le_rfl
  obtain ⟨g1, g1'⟩ := hG.exists_walk_length_eq_dist (s p) (F t (s p))
  obtain ⟨g2, g2'⟩ := hG.exists_walk_length_eq_dist (F t (s (p + 4 * k + r)))
    (s (p + 4 * k + r))
  have l1 : g1.length ≤ 9 := by rw [g1']; exact Nat.le_of_lt_succ hp2
  have l2 : g2.length ≤ 9 := by
    rw [g2', G.dist_comm]; exact Nat.le_of_lt_succ hq3
  have closed : ∀ (u v : V) (W : G.Walk u v), u = v → W.length < n →
      |area f g W| ≤ areaBound * W.length := by
    rintro u v W rfl hW
    exact IH _ hW u W rfl
  have hlen : (a.append (g1.append (w.append (g2.append b)))).length + k ≤ n + 18 := by
    simp only [Walk.length_append]; omega
  have hk : 29 ≤ k := by omega
  have main := closed _ _ (a.append (g1.append (w.append (g2.append b)))) (s0.trans sn.symm)
    (by omega)
  have e1 := connector hf hg g1 l1
  have e2 := connector hf hg g2 l2
  rw [form_swap] at e2
  simp only [area_append] at main
  have total : area f g c = seqArea f g s 0 p + seqArea f g s p (p + 4 * k + r)
      + seqArea f g s (p + 4 * k + r) n := by
    rw [seqArea_walk, hc, ← seqArea_add _ _ _ (by omega) (by omega),
      ← seqArea_add _ _ _ (by omega) (by omega)]
  rw [total, ← a2, ← b2]
  have hlen' : ((a.append (g1.append (w.append (g2.append b)))).length : ℤ) ≤ n + 18 - k := by
    have : ((a.append (g1.append (w.append (g2.append b)))).length : ℤ) + k ≤ n + 18 := by
      exact_mod_cast hlen
    linarith
  have hr' : (r : ℤ) ≤ 3 := by exact_mod_cast hr
  have hk' : (29 : ℤ) ≤ k := by exact_mod_cast hk
  unfold areaBound at *
  unfold faceBound at w2
  rw [abs_le] at *
  constructor <;> linarith [main.1, main.2, e1.1, e1.2, e2.1, e2.2, w2.1, w2.2]

end DiskGraphs
