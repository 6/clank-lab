import Window
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! The case of one contact per detour, the bound for bounded neighbourhoods, and the induction on
clique number. -/
namespace ExactChords
open Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Two parents, joined once through early detours and once along the anchors. -/
theorem two_parents {A H : Set V} {N k : ℕ} {b : ℕ → Blk V} (c : Chn G A H N b)
    {p i n j : ℕ} (hpi : p + 4 ≤ i) (hij : i + 1 + n < j) (hj : j < N) (hk : 4 ≤ k)
    (hko : k % 2 = 1) (hn : k ≤ n)
    (hf : ∀ m, p ≤ m → m < p + 3 → Clean G [(b i).f] (b m) ∧ IsT1 (b m).K ∧
      X G [(b i).f] (b m).K.D = 1)
    (hg : ∀ m, p ≤ m → m < i + 1 + n → Clean G [(b j).f] (b m) ∧ IsT1 (b m).K ∧
      X G [(b j).f] (b m).K.D = 1) : HasCyc G k := by
  have gi := c.good i (by omega)
  have gj := c.good j hj
  have hfg := f_ne c (i := i) (j := j) (by omega) hj
  set f := (b i).f with hfdef
  set g := (b j).f with hgdef
  have hfH : f ∉ H := gi.fH
  have hgH : g ∉ H := gj.fH
  have two : ∀ L, X G [f, g] L = X G [f] L + X G [g] L := fun L => X_cons_left f [g] L
  have hcl : ∀ m, p ≤ m → m < p + 3 → Clean G [f, g] (b m) := by
    intro m h1 h2
    have e1 := (hf m h1 h2).1
    have e2 := (hg m h1 (by omega)).1
    unfold Clean at *
    rw [two]; omega
  obtain ⟨B1, b1, b2, b3⟩ := le_t1 (c.good p (by omega)) (hcl p le_rfl (by omega))
    (hf p le_rfl (by omega)).2.1 f (c := 1) le_rfl (hf p le_rfl (by omega)).2.2.ge
  obtain ⟨B2, c1, c2, c3⟩ := re_t1 (c.good (p + 1 + 1) (by omega)) (hcl _ (by omega) (by omega))
    (hf (p + 1 + 1) (by omega) (by omega)).2.1 g (c := 1) le_rfl
    (hg (p + 1 + 1) (by omega) (by omega)).2.2.ge
  have a1 := b2 g
  rw [(hg p le_rfl (by omega)).2.2] at a1
  have a3 := c2 f
  rw [(hf (p + 1 + 1) (by omega) (by omega)).2.2] at a3
  rw [two] at b3 c3
  have hmid : OF G [f, g] (b (p + 1)) 3 := by
    have := of_t1 (c.good (p + 1) (by omega)) (hcl (p + 1) (by omega) (by omega))
      (hf (p + 1) (by omega) (by omega)).2.1
    rwa [two, (hf (p + 1) (by omega) (by omega)).2.2, (hg (p + 1) (by omega) (by omega)).2.2] at this
  -- how much the early path and the possible edge `fg` contribute
  have ht : X G [f] [g] ≤ 1 := by rw [X_single]; split <;> omega
  obtain ⟨ws, hws1, hws2, m, hm⟩ : ∃ ws : List ℕ, ws.length ≤ 1 ∧ (∀ w ∈ ws, w = 3) ∧
      ∃ m, X G [g] B1 + X G [f] B2 + ws.sum + X G [f] [g] + 2 * m = k := by
    by_cases h : (X G [g] B1 + X G [f] B2 + X G [f] [g]) % 2 = 1
    · refine ⟨[], by simp, by simp, (k - (X G [g] B1 + X G [f] B2 + X G [f] [g])) / 2, ?_⟩
      simp only [List.sum_nil]; omega
    · refine ⟨[3], by simp, by simp, (k - 3 - (X G [g] B1 + X G [f] B2 + X G [f] [g])) / 2, ?_⟩
      simp only [List.sum_singleton]; omega
  obtain ⟨P, p1, p2, p3, ⟨z, p4, p4'⟩, ⟨z', p5, p5'⟩, p6, p7⟩ := thru c (Z := [f, g])
    (S := fun _ => True) (p := p) (n := 1) (by omega) (by simp)
    (fun m h1 h2 => hcl m h1 (by omega)) b3 c3 ws
    (fun q q1 q2 _ w hw => by
      obtain rfl : q = p + 1 := by omega
      rw [hws2 w hw]; exact hmid)
    (by rw [cnt_all (fun _ _ _ => trivial)]; exact hws1)
  obtain ⟨Q, q1, q2, ⟨y, q3, q3'⟩, ⟨y', q4, q4'⟩, q5, q6⟩ := late c (S := fun _ => True) (n := n)
    hij hj (fun m h1 h2 => (hg m (by omega) h2).1) (List.replicate m 2)
    (fun q h1 h2 _ w hw => by
      obtain ⟨k1, k2, k3⟩ := hg q (by omega) h2
      have := of_t1 (c.good q (by omega)) k1 k2
      rw [k3] at this
      rw [List.eq_of_mem_replicate hw]; exact this)
    (by rw [cnt_all (fun _ _ _ => trivial), List.length_replicate]; omega)
  rw [List.sum_replicate, smul_eq_mul, ← hgdef] at q6
  rw [← hfdef] at q5
  -- the two paths are disjoint and there is no edge between them
  have hQX : ∀ v ∈ Q, v ∈ (b (p + 1 + 1)).Y := by
    intro v hv
    rw [(c.link (p + 1 + 1) (by omega)).2]
    rcases q2 v hv with rfl | hv
    · exact r_mem c (by omega) (by omega)
    · exact X_mono c (by omega) (by omega) hv
  have hPQ : X G P Q = 0 := X_eq_zero.2 fun a ha d hd => (p6 a ha).2 d (hQX d hd)
  have hPH : ∀ v ∈ P, v ∈ H := fun v hv => W_H c (i := p) (by omega) (p3 v hv)
  have hQH : ∀ v ∈ Q, v ∈ H := fun v hv => W_H c (i := i) (by omega) (q2 v hv)
  refine ⟨[f] ++ (P ++ ([g] ++ Q.reverse)), ?_, ?_, ?_, ?_⟩
  · simp; omega
  · rw [pth_append, pth_append, pth_append]
    refine ⟨pth_single f, ⟨p1, ⟨pth_single g, q1.reverse, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx w hw
      obtain rfl : g = x := by simpa using hx
      rw [List.head?_reverse, q4] at hw
      obtain rfl : y' = w := by simpa using hw
      exact q4'
    · intro x hx w hw e
      rw [List.mem_singleton.1 hx] at e
      exact hgH (by rw [e]; exact hQH w (List.mem_reverse.1 hw))
    · intro x hx w hw
      rw [p5] at hx
      obtain rfl : z' = x := by simpa using hx
      obtain rfl : g = w := by simpa using hw
      exact p5'.symm
    · intro x hx w hw e
      rcases List.mem_append.1 hw with hw | hw
      · rw [List.mem_singleton.1 hw] at e
        exact hgH (by rw [← e]; exact hPH x hx)
      · exact (p6 x hx).1 (by rw [e]; exact hQX w (List.mem_reverse.1 hw))
    · intro x hx w hw
      obtain rfl : f = x := by simpa using hx
      rw [List.head?_append, p4] at hw
      obtain rfl : z = w := by simpa using hw
      exact p4'
    · intro x hx w hw e
      rw [List.mem_singleton.1 hx] at e
      rcases List.mem_append.1 hw with hw | hw
      · exact hfH (by rw [e]; exact hPH w hw)
      · rcases List.mem_append.1 hw with hw | hw
        · exact hfg (e.trans (List.mem_singleton.1 hw))
        · exact hfH (by rw [e]; exact hQH w (List.mem_reverse.1 hw))
  · intro x hx w hw
    obtain rfl : f = x := by simpa using hx
    have : Q.reverse.getLast? = some y := by rw [List.getLast?_reverse, q3]
    rw [last_append (last_append (last_append this))] at hw
    obtain rfl : y = w := by simpa using hw
    exact q3'.symm
  · unfold Wt at p7 q6
    rw [two] at p7
    have e1 : X G P [g] = X G [g] P := X_symm _ _
    rw [E_append, E_append, E_append, X_append_right, X_append_right, X_append_right, E_single,
      E_single, E_reverse, X_reverse_right, X_reverse_right, X_reverse_right, hPQ, q5, e1]
    simp only [List.length_append, List.length_singleton, List.length_reverse]
    omega

/-- Length of the chain that is needed. -/
def chainLen (k : ℕ) : ℕ := wn k (wn k 3 + 4 + k) + 2

/-- A long chain contains a cycle with exactly `k` chords. -/
theorem cycle_of_chain {A H : Set V} {k : ℕ} {b : ℕ → Blk V} (hk : 4 ≤ k)
    (c : Chn G A H (chainLen k) b) (cA : Conn G A) (mA : ∀ a ∈ A, Miss G a H)
    (dA : ∀ a ∈ A, a ∉ H) : HasCyc G k := by
  by_contra hno
  unfold chainLen at c
  set M := wn k 3 + 4 + k with hM
  obtain ⟨i0, h1, h2, h3⟩ := good_window c hno cA mA dA hk (i := 0) (j := wn k M + 1) (M := M)
    (by omega) (by omega)
  have hwin : i0 + M < wn k M + 1 := by omega
  by_cases he : k % 2 = 0
  · have := col_d c hno (i := i0) (j := wn k M + 1) (n := M) (by omega) hwin
      (fun m m1 m2 => (h3 m m1 m2).1) (d := 1) (x := 0) (y := 0) (z := k / 2) (by omega) (by omega)
      (by omega)
    rw [cnt_all (fun m m1 m2 => (h3 m m1 m2).2)] at this
    omega
  · obtain ⟨p, g1, g2, g3⟩ := good_window c hno cA mA dA hk (i := i0) (j := i0 + wn k 3 + 2)
      (M := 3) (by omega) (by omega)
    exact hno (two_parents c (p := p) (i := i0 + wn k 3 + 2) (n := k) (j := wn k M + 1) (by omega)
      (by omega) (by omega) hk (by omega) le_rfl g3 (fun m m1 m2 => h3 m (by omega) (by omega)))

/-- The bound when every neighbourhood is `t`-colourable. -/
def nb (k t : ℕ) : ℕ := (Lb t (chainLen k) + 1 + t) + (Lb t (chainLen k) + 1 + t) + 1

theorem bound_nbhd {k t : ℕ} (hk : 4 ≤ k) (hN : ∀ v, Colb G {w | G.Adj v w} t)
    (hno : ¬ HasCyc G k) : Colb G Set.univ (nb k t) := by
  by_contra h
  unfold nb at h
  obtain ⟨C, -, hC, hCb, -⟩ := component h
  obtain ⟨v, hv⟩ := nonempty_of_not_colb hCb
  obtain ⟨S, s1, s2, s3, ρ, hρ, hρS⟩ := delete hC hCb (colb_singleton v) ⟨v, hv, rfl⟩
  obtain rfl : ρ = v := hρ.2
  obtain ⟨A, H, -, -, h3, h4, h5, h6, h7, h8, h9⟩ := levels s2 (fun h => (s1 h).2 rfl) hρS s3 (hN ρ)
    (by omega)
  obtain ⟨r, hr⟩ := nonempty_of_not_colb h6
  obtain ⟨X0, x1, x2, x3, r', hr', x4⟩ := delete h5
    (fun h => h6 (h.mono le_rfl (Nat.le_add_right _ t))) (colb_singleton r) ⟨r, hr, rfl⟩
  obtain rfl : r' = r := hr'.2
  obtain ⟨b, c, -, -⟩ := chain_exists hN
    (fun u hu => by obtain ⟨p, -, hp⟩ := h9 u hu; exact ⟨p, hp⟩) (chainLen k) r' X0 hr
    (fun v hv => (x1 hv).1) x2 (fun h => (x1 h).2 rfl) x4 x3
  exact hno (cycle_of_chain hk c h4 h7 h8)

/-! ### Induction on clique number -/

theorem hasCyc_induce {S : Set V} {k : ℕ} (h : HasCyc (G.induce S) k) : HasCyc G k := by
  have hX : ∀ A B : List S, X G (A.map (↑)) (B.map (↑)) = X (G.induce S) A B := by
    intro A B
    unfold X
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp, List.countP_map]
    rfl
  have hE : ∀ A : List S, E G (A.map (↑)) = E (G.induce S) A := by
    intro A
    induction A with
    | nil => rfl
    | cons a A ih => rw [List.map_cons, E_cons, E_cons, ih, ← hX]; rfl
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  refine ⟨c.map (↑), by simpa using h1, ⟨?_, h2.2.map Subtype.val_injective⟩, ?_, ?_⟩
  · rw [List.isChain_map]; exact h2.1
  · intro a ha b hb
    rw [List.head?_map] at ha
    rw [List.getLast?_map] at hb
    simp only [Option.mem_def, Option.map_eq_some_iff] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact h3 a ha b hb
  · rw [hE, h4, List.length_map]

theorem colb_of_induce {S : Set V} {c : ℕ} (h : Colb (G.induce S) Set.univ c) : Colb G S c := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro v hv; simp only [hv, dite_true]; exact h1 _ trivial
  · intro u hu v hv huv
    simp only [hu, hv, dite_true]
    exact h2 _ trivial _ trivial huv

theorem cliqueFree_nbhd {n : ℕ} (h : G.CliqueFree (n + 1)) (v : V) :
    (G.induce {w | G.Adj v w}).CliqueFree n := by
  intro s hs
  have h1 := hs.map (f := Function.Embedding.subtype _)
  have h2 : G.IsNClique n (s.map (Function.Embedding.subtype _)) :=
    h1.mono (SimpleGraph.map_comap_le _ _)
  refine h _ (h2.insert (a := v) ?_)
  intro b hb
  simp only [Finset.mem_map] at hb
  obtain ⟨b, -, rfl⟩ := hb
  exact b.2

/-- The bounding function, by recursion on clique number. -/
def bnd (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => nb k (bnd k s)

/-- Every graph without `K_{s+1}` and without a cycle with exactly `k` chords is
`bnd k s`-colourable. -/
theorem colb_bnd {k : ℕ} (hk : 4 ≤ k) (s : ℕ) : ∀ (V : Type u) (G : SimpleGraph V),
    G.CliqueFree (s + 1) → ¬ HasCyc G k → Colb G Set.univ (bnd k s) := by
  induction s with
  | zero =>
    intro V G h _
    have : IsEmpty V := ⟨fun v => h {v} (by simp [SimpleGraph.isNClique_iff])⟩
    exact ⟨fun _ => 0, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  | succ s ih =>
    intro V G h hno
    exact bound_nbhd hk (fun v => colb_of_induce (ih _ _ (cliqueFree_nbhd h v)
      fun hc => hno (hasCyc_induce hc))) hno

end ExactChords
