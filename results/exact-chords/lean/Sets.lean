import Basic

/-! Colourable sets, connected sets, shortest paths and distance levels. -/
namespace ExactChords
open Classical

variable {V : Type*} (G : SimpleGraph V)

/-- The subgraph induced on `S` has a proper colouring with `c` colours. -/
def Colb (S : Set V) (c : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ S, f v < c) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v

def Sees (a : V) (S : Set V) : Prop := ∃ s ∈ S, G.Adj a s
def Miss (a : V) (S : Set V) : Prop := ∀ s ∈ S, ¬ G.Adj a s

/-- One step along an edge into `S`. -/
def Stp (S : Set V) (a b : V) : Prop := G.Adj a b ∧ b ∈ S

/-- `S` induces a connected (possibly empty) subgraph. -/
def Conn (S : Set V) : Prop := ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (Stp G S) u v

variable {G}

theorem Colb.mono {S T : Set V} {c d : ℕ} (h : Colb G T c) (hS : S ⊆ T) (hc : c ≤ d) :
    Colb G S d := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, fun v hv => (h1 v (hS hv)).trans_le hc, fun u hu v hv => h2 u (hS hu) v (hS hv)⟩

theorem Colb.union {S T : Set V} {c d : ℕ} (h : Colb G S c) (h' : Colb G T d) :
    Colb G (S ∪ T) (c + d) := by
  obtain ⟨f, h1, h2⟩ := h
  obtain ⟨g, h3, h4⟩ := h'
  refine ⟨fun v => if v ∈ S then f v else c + g v, ?_, ?_⟩
  · intro v hv
    by_cases hS : v ∈ S
    · simp only [hS, ite_true]; have := h1 v hS; omega
    · simp only [hS, ite_false]; have := h3 v (hv.resolve_left hS); omega
  · intro u hu v hv huv
    by_cases hS : u ∈ S <;> by_cases hS' : v ∈ S <;> simp only [hS, hS', ite_true, ite_false]
    · exact h2 u hS v hS' huv
    · have := h1 u hS; omega
    · have := h1 v hS'; omega
    · have := h4 u (hu.resolve_left hS) v (hv.resolve_left hS') huv; omega

theorem not_colb_diff {S T : Set V} {c d : ℕ} (h : ¬ Colb G S (c + d)) (h' : Colb G T d) :
    ¬ Colb G (S \ T) c := fun h1 =>
  h ((h1.union h').mono (fun v hv => by by_cases hT : v ∈ T <;> simp [hv, hT]) le_rfl)

theorem colb_empty (c : ℕ) : Colb G ∅ c := ⟨fun _ => 0, by simp, by simp⟩

theorem nonempty_of_not_colb {S : Set V} {c : ℕ} (h : ¬ Colb G S c) : S.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; rintro rfl; exact h (colb_empty c)

theorem colb_singleton (v : V) : Colb G {v} 1 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro a ha b hb hab
  rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb] at hab
  exact absurd hab (G.loopless.irrefl _)

theorem rtg_symm {S : Set V} {u v : V} (hu : u ∈ S) (h : Relation.ReflTransGen (Stp G S) u v) :
    Relation.ReflTransGen (Stp G S) v u ∧ v ∈ S := by
  induction h with
  | refl => exact ⟨.refl, hu⟩
  | tail _ h2 ih => exact ⟨.head ⟨h2.1.symm, ih.2⟩ ih.1, h2.2⟩

theorem conn_of_root {S : Set V} {r : V} (h : ∀ v ∈ S, Relation.ReflTransGen (Stp G S) v r) :
    Conn G S := fun u hu v hv => (h u hu).trans (rtg_symm hv (h v hv)).1

theorem Rtg.mono {S T : Set V} (h : S ⊆ T) {u v : V} (h' : Relation.ReflTransGen (Stp G S) u v) :
    Relation.ReflTransGen (Stp G T) u v := by
  induction h' with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail ⟨hab.1, h hab.2⟩

/-- Joining two connected sets by an edge. -/
theorem Conn.join {S T : Set V} (hS : Conn G S) (hT : Conn G T) {a b : V} (ha : a ∈ S) (hb : b ∈ T)
    (hab : G.Adj a b) : Conn G (S ∪ T) := by
  refine conn_of_root (r := a) ?_
  rintro v (hv | hv)
  · exact Rtg.mono Set.subset_union_left (hS v hv a ha)
  · exact (Rtg.mono Set.subset_union_right (hT v hv b hb)).tail ⟨hab.symm, Or.inl ha⟩

theorem conn_singleton (v : V) : Conn G {v} := by
  intro a ha b hb
  rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb]

/-! ### Shortest paths -/

/-- A vertex satisfying `T` is reached in exactly `n` steps inside `S`. -/
def Rch (G : SimpleGraph V) (S : Set V) (T : V → Prop) : ℕ → V → Prop
  | 0, r => T r
  | n + 1, r => ∃ s ∈ S, G.Adj r s ∧ Rch G S T n s

theorem rch_of_rtg {S : Set V} {T : V → Prop} {r v : V}
    (h : Relation.ReflTransGen (Stp G S) r v) (hv : T v) : ∃ n, Rch G S T n r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hv⟩
  | head h1 _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, h1.2, h1.1, hn⟩

theorem shortest_aux {S : Set V} {T : V → Prop} (n : ℕ) : ∀ r : V, Rch G S T n r →
    (∀ m < n, ¬ Rch G S T m r) → ∃ l : List V, Ind G (r :: l) ∧
      (∀ x ∈ l, x ∈ S ∧ ∃ m < n, Rch G S T m x) ∧
      ∃ L v, r :: l = L ++ [v] ∧ T v ∧ ∀ x ∈ L, ¬ T x := by
  induction n with
  | zero => intro r h _; exact ⟨[], trivial, by simp, [], r, rfl, h, by simp⟩
  | succ n ih =>
    rintro r ⟨s, hs, hrs, hn⟩ hmin
    obtain ⟨l, h1, h2, L, v, h3, h4, h5⟩ := ih s hn fun m hm h => hmin (m + 1) (by omega) ⟨s, hs, hrs, h⟩
    refine ⟨s :: l, ⟨hrs, ?_, h1⟩, ?_, r :: L, v, by rw [h3]; rfl, h4, ?_⟩
    · intro c hc
      obtain ⟨hcS, m, hm, hmc⟩ := h2 c hc
      refine ⟨fun h => hmin (m + 1) (by omega) ⟨c, hcS, h, hmc⟩, ?_⟩
      rintro rfl
      exact hmin m (by omega) hmc
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hs, n, by omega, hn⟩
      · obtain ⟨hxS, m, hm, hmx⟩ := h2 x hx
        exact ⟨hxS, m, by omega, hmx⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hmin 0 (by omega)
      · exact h5 x hx

/-- A shortest path from `r` inside `S` to the first vertex satisfying `T`. -/
theorem shortest {S : Set V} {T : V → Prop} {r v : V}
    (h : Relation.ReflTransGen (Stp G S) r v) (hv : T v) :
    ∃ L v, Ind G (L ++ [v]) ∧ (L ++ [v]).head? = some r ∧
      (∀ x ∈ L ++ [v], x = r ∨ x ∈ S) ∧ T v ∧ ∀ x ∈ L, ¬ T x := by
  have hex := rch_of_rtg h hv
  obtain ⟨l, h1, h2, L, w, h3, h4, h5⟩ := shortest_aux (Nat.find hex) r (Nat.find_spec hex)
    fun m hm => Nat.find_min hex hm
  refine ⟨L, w, h3 ▸ h1, by rw [← h3]; rfl, ?_, h4, h5⟩
  rw [← h3]
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (h2 x hx).1

/-- An induced path from the root `r` of a connected set `B` to a vertex just outside it. -/
theorem root_path {B : Set V} (hB : Conn G B) {r p : V} (hr : r ∈ B) (hp : p ∉ B)
    (h : Sees G p B) : ∃ R, R ≠ [] ∧ Ind G (R ++ [p]) ∧ R.head? = some r ∧ ∀ x ∈ R, x ∈ B := by
  obtain ⟨b, hb, hpb⟩ := h
  obtain ⟨L, v, h1, h2, h3, h4, h5⟩ :=
    shortest (T := fun x => G.Adj x p) (hB r hr b hb) hpb.symm
  have h3' : ∀ x ∈ L ++ [v], x ∈ B := fun x hx => (h3 x hx).elim (fun h => h ▸ hr) id
  refine ⟨L ++ [v], by simp, ?_, h2, h3'⟩
  rw [List.append_assoc, List.singleton_append, ind_glue]
  refine ⟨h1, trivial, h4, by simp, ?_⟩
  intro c hc d hd
  rw [List.mem_singleton.1 hd]
  exact ⟨h5 c hc, fun e => hp (e ▸ h3' c (by simp [hc]))⟩

/-- An induced path between two vertices attached to a connected set. -/
theorem link_path {A : Set V} (hA : Conn G A) {u v : V} (hv : v ∉ A) (huv : u ≠ v)
    (h : Sees G u A) (h' : Sees G v A) : ∃ M, Ind G (u :: M ++ [v]) ∧ ∀ x ∈ M, x ∈ A := by
  obtain ⟨a, ha, hua⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  obtain ⟨L, w, h1, h2, h3, h4, h5⟩ :=
    shortest (T := fun x => G.Adj x v) ((hA a ha b hb).head ⟨hua, ha⟩) hvb.symm
  have h6 : Ind G ((L ++ [w]) ++ [v]) := by
    rw [List.append_assoc, List.singleton_append, ind_glue]
    refine ⟨h1, trivial, h4, by simp, ?_⟩
    intro c hc d hd
    rw [List.mem_singleton.1 hd]
    refine ⟨h5 c hc, ?_⟩
    rintro rfl
    rcases h3 c (by simp [hc]) with h | h
    · exact huv h.symm
    · exact hv h
  cases hl : L ++ [w] with
  | nil => simp at hl
  | cons x M =>
    rw [hl] at h2 h3 h6
    obtain rfl : x = u := by simpa using h2
    refine ⟨M, h6, ?_⟩
    intro y hy
    refine (h3 y (by simp [hy])).resolve_left ?_
    rintro rfl
    exact absurd h6.pth.2 (by simp [hy])

/-! ### Components and levels -/

theorem component {S : Set V} {c : ℕ} (h : ¬ Colb G S c) :
    ∃ Y ⊆ S, Conn G Y ∧ ¬ Colb G Y c ∧ ∀ y ∈ Y, ∀ x ∈ S, G.Adj y x → x ∈ Y := by
  by_contra hcon
  push Not at hcon
  let K : V → Set V := fun u => {v | v ∈ S ∧ Relation.ReflTransGen (Stp G S) v u}
  have hK : ∀ u ∈ S, Colb G (K u) c := by
    intro u hu
    by_contra hc
    have hstep : ∀ v, Relation.ReflTransGen (Stp G S) v u → v ∈ S →
        Relation.ReflTransGen (Stp G (K u)) v u := by
      intro v hv
      induction hv using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact .refl
      | head h1 h2 ih => intro _; exact (ih h1.2).head ⟨h1.1, h1.2, h2⟩
    obtain ⟨y, hy, x, hx, hyx, hxY⟩ := hcon (K u) (fun v hv => hv.1)
      (conn_of_root fun v hv => hstep v hv.2 hv.1) hc
    exact hxY ⟨hx, hy.2.head ⟨hyx.symm, hy.1⟩⟩
  choose! f hf using hK
  have hKe : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → K u = K v := by
    intro u hu v hv huv
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.tail ⟨huv, hv⟩⟩, fun hx => ⟨hx.1, hx.2.tail ⟨huv.symm, hu⟩⟩⟩
  -- a colouring chosen for each class
  let g : Set V → V → ℕ := fun T => if h : ∃ u ∈ S, K u = T then f h.choose else fun _ => 0
  have hg : ∀ u ∈ S, (∀ v ∈ K u, g (K u) v < c) ∧
      ∀ a ∈ K u, ∀ b ∈ K u, G.Adj a b → g (K u) a ≠ g (K u) b := by
    intro u hu
    have hex : ∃ w ∈ S, K w = K u := ⟨u, hu, rfl⟩
    have e : g (K u) = f hex.choose := by simp only [g, dite_eq_left hex]
    have := hf _ hex.choose_spec.1
    rw [hex.choose_spec.2] at this
    rw [e]
    exact this
  refine h ⟨fun v => g (K v) v, fun v hv => (hg v hv).1 v ⟨hv, .refl⟩, ?_⟩
  intro u hu v hv huv
  have e := hKe u hu v hv huv
  show g (K u) u ≠ g (K v) v
  rw [← e]
  exact (hg u hu).2 u ⟨hu, .refl⟩ v (e ▸ ⟨hv, .refl⟩) huv

/-- Delete a colourable set `M` from a connected set and keep a large component that is still
attached to a deleted vertex. -/
theorem delete {H M : Set V} {c m : ℕ} (hH : Conn G H) (h : ¬ Colb G H (c + m)) (hM : Colb G M m)
    (hne : (H ∩ M).Nonempty) : ∃ Y ⊆ H \ M, Conn G Y ∧ ¬ Colb G Y c ∧
      ∃ ρ ∈ H ∩ M, Sees G ρ Y := by
  obtain ⟨Y, h1, h2, h3, h4⟩ := component (not_colb_diff h hM)
  refine ⟨Y, h1, h2, h3, ?_⟩
  obtain ⟨y, hy⟩ := nonempty_of_not_colb h3
  obtain ⟨u, hu, huM⟩ := hne
  have key : ∀ v, Relation.ReflTransGen (Stp G H) v u → v ∈ Y → ∃ ρ ∈ H ∩ M, Sees G ρ Y := by
    intro v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => intro hy; exact absurd huM (h1 hy).2
    | @head a b hab _ ih =>
      intro ha
      by_cases hb : b ∈ M
      · exact ⟨b, ⟨hab.2, hb⟩, a, ha, hab.1.symm⟩
      · exact ih (h4 a ha b ⟨hab.2, hb⟩ hab.1)
  exact key y (hH y (h1 hy).1 u hu) hy

/-- Distance levels: from `ρ` attached to a large connected set `S` we reach a connected set `A`
and beyond it a large connected set `H` that `A` misses, every vertex of `H` having a parent. -/
theorem levels {S : Set V} {ρ : V} {c t : ℕ} (hS : Conn G S) (hρ : ρ ∉ S) (hs : Sees G ρ S)
    (h : ¬ Colb G S (c + c)) (ht : Colb G {v | G.Adj ρ v} t) (htc : t ≤ c) :
    ∃ A H : Set V, ρ ∈ A ∧ A ⊆ insert ρ S ∧ H ⊆ S ∧ Conn G A ∧ Conn G H ∧ ¬ Colb G H c ∧
      (∀ a ∈ A, Miss G a H) ∧ (∀ a ∈ A, a ∉ H) ∧
      ∀ u ∈ H, ∃ p ∈ S, p ∉ A ∧ p ∉ H ∧ G.Adj p u ∧ Sees G p A := by
  set W : Set V := insert ρ S with hW
  obtain ⟨s, hsS, hρs⟩ := hs
  have hreach : ∀ v ∈ W, ∃ n, Rch G W (· = ρ) n v := by
    rintro v (rfl | hv)
    · exact ⟨0, rfl⟩
    · exact rch_of_rtg ((Rtg.mono (Set.subset_insert _ _) (hS v hv s hsS)).tail
        ⟨hρs.symm, Set.mem_insert _ _⟩) rfl
  let lev : V → ℕ := fun v => if h : ∃ n, Rch G W (· = ρ) n v then Nat.find h else 0
  have hlev : ∀ v ∈ W, Rch G W (· = ρ) (lev v) v := by
    intro v hv
    simp only [lev, dite_eq_left (hreach v hv)]
    exact Nat.find_spec (hreach v hv)
  have hmin : ∀ v n, Rch G W (· = ρ) n v → lev v ≤ n := by
    intro v n hn
    have hex : ∃ n, Rch G W (· = ρ) n v := ⟨n, hn⟩
    simp only [lev, dite_eq_left hex]
    exact Nat.find_min' hex hn
  have hstep : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → lev u ≤ lev v + 1 := fun u _ v hv huv =>
    hmin u _ ⟨v, hv, huv, hlev v hv⟩
  have hdown : ∀ v ∈ W, ∀ n, lev v = n + 1 → ∃ s ∈ W, G.Adj v s ∧ lev s = n := by
    intro v hv n hn
    have h1 := hlev v hv
    rw [hn] at h1
    obtain ⟨s, hs, hvs, hr⟩ := h1
    refine ⟨s, hs, hvs, ?_⟩
    have := hmin s n hr
    have := hstep v hv s hs hvs
    omega
  have hzero : ∀ v ∈ W, lev v = 0 → v = ρ := by
    intro v hv h0
    have h1 := hlev v hv
    rw [h0] at h1
    exact h1
  have hρ0 : lev ρ = 0 := Nat.le_zero.1 (hmin ρ 0 rfl)
  -- some level is large
  have hlarge : ∃ d, ¬ Colb G {v | v ∈ S ∧ lev v = d} c := by
    by_contra hcon
    push Not at hcon
    choose f hf using hcon
    refine h ⟨fun v => f (lev v) v + c * (lev v % 2), ?_, ?_⟩
    · intro v hv
      have := (hf (lev v)).1 v ⟨hv, rfl⟩
      show f (lev v) v + c * (lev v % 2) < c + c
      rcases Nat.mod_two_eq_zero_or_one (lev v) with h | h <;> rw [h] <;> omega
    · intro u hu v hv huv
      have h1 := (hf (lev u)).1 u ⟨hu, rfl⟩
      have h2 := (hf (lev v)).1 v ⟨hv, rfl⟩
      have h3 := hstep u (Or.inr hu) v (Or.inr hv) huv
      have h4 := hstep v (Or.inr hv) u (Or.inr hu) huv.symm
      show f (lev u) u + c * (lev u % 2) ≠ f (lev v) v + c * (lev v % 2)
      by_cases he : lev u = lev v
      · have := (hf (lev u)).2 u ⟨hu, rfl⟩ v ⟨hv, he.symm⟩ huv
        rw [← he]
        omega
      · rcases Nat.mod_two_eq_zero_or_one (lev u) with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one (lev v) with h' | h' <;> rw [h, h'] <;> omega
  obtain ⟨d, hd⟩ := hlarge
  obtain ⟨H, h1, h2, h3, -⟩ := component hd
  have hd2 : 2 ≤ d := by
    by_contra hlt
    refine hd (ht.mono ?_ htc)
    rintro v ⟨hv, hvd⟩
    have h0 : lev v ≠ 0 := fun h0 => hρ (hzero v (Or.inr hv) h0 ▸ hv)
    obtain ⟨s, hs, hvs, hs0⟩ := hdown v (Or.inr hv) 0 (by omega)
    rw [hzero s hs hs0] at hvs
    exact hvs.symm
  refine ⟨{v | v ∈ W ∧ lev v + 2 ≤ d}, H, ⟨Or.inl rfl, by omega⟩, fun v hv => hv.1,
    fun v hv => (h1 hv).1, ?_, h2, h3, ?_, ?_, ?_⟩
  · refine conn_of_root (r := ρ) ?_
    have : ∀ n v, lev v = n → v ∈ W → lev v + 2 ≤ d →
        Relation.ReflTransGen (Stp G {v | v ∈ W ∧ lev v + 2 ≤ d}) v ρ := by
      intro n
      induction n with
      | zero => intro v h0 hv _; rw [hzero v hv h0]
      | succ n ih =>
        intro v hn hv hvd
        obtain ⟨s, hs, hvs, hsn⟩ := hdown v hv n hn
        exact (ih s hsn hs (by omega)).head ⟨hvs, hs, by omega⟩
    exact fun v hv => this _ v rfl hv.1 hv.2
  · intro a ha s hs has
    have := hstep s (Or.inr (h1 hs).1) a ha.1 has.symm
    have := (h1 hs).2
    have := ha.2
    omega
  · intro a ha hs
    have := (h1 hs).2
    have := ha.2
    omega
  · intro u hu
    obtain ⟨hu1, hu2⟩ := h1 hu
    obtain ⟨p, hp, hup, hpd⟩ := hdown u (Or.inr hu1) (d - 1) (by omega)
    obtain ⟨q, hq, hpq, hqd⟩ := hdown p hp (d - 2) (by omega)
    refine ⟨p, hp.resolve_left ?_, ?_, ?_, hup.symm, q, ⟨hq, by omega⟩, hpq⟩
    · rintro rfl; omega
    · intro h; have := h.2; omega
    · intro h; have := (h1 h).2; omega

/-! ### Paths that can be continued into a reservoir -/

/-- `Q` is an induced path whose last vertex, and no other, sees `Y`; `Q` avoids `Y`. -/
def Cont (G : SimpleGraph V) (Q : List V) (Y : Set V) : Prop :=
  Ind G Q ∧ (∀ x ∈ Q, x ∉ Y) ∧ ∃ L e, Q = L ++ [e] ∧ Sees G e Y ∧ ∀ x ∈ L, Miss G x Y

/-- Walk from `r` through `S` towards a large component of `S \ M`, stopping just before it. -/
theorem bridge {S M : Set V} {r : V} {c m : ℕ} (hS : Conn G S) (hr : r ∉ S) (hrs : Sees G r S)
    (h : ¬ Colb G S (c + m)) (hM : Colb G M m) :
    ∃ Y ⊆ S \ M, Conn G Y ∧ ¬ Colb G Y c ∧ ∃ L, Cont G L Y ∧ L.head? = some r ∧
      ∀ x ∈ L, x = r ∨ x ∈ S := by
  obtain ⟨Y, h1, h2, h3, h4⟩ := component (not_colb_diff h hM)
  refine ⟨Y, h1, h2, h3, ?_⟩
  obtain ⟨y, hy⟩ := nonempty_of_not_colb h3
  obtain ⟨s, hs, hrs⟩ := hrs
  -- the predecessor of the first vertex in `Y`
  have key : ∃ v, Relation.ReflTransGen (Stp G (S \ Y)) r v ∧ Sees G v Y := by
    have : ∀ v, Relation.ReflTransGen (Stp G S) r v →
        (∃ v, Relation.ReflTransGen (Stp G (S \ Y)) r v ∧ Sees G v Y) ∨
          Relation.ReflTransGen (Stp G (S \ Y)) r v := by
      intro v hv
      induction hv with
      | refl => exact Or.inr .refl
      | @tail a b _ hab ih =>
        rcases ih with ih | ih
        · exact Or.inl ih
        · by_cases hb : b ∈ Y
          · exact Or.inl ⟨a, ih, b, hb, hab.1⟩
          · exact Or.inr (ih.tail ⟨hab.1, hab.2, hb⟩)
    rcases this y ((hS s hs y (h1 hy).1).head ⟨hrs, hs⟩) with h | h
    · exact h
    · rcases h.cases_tail with h | ⟨_, _, h⟩
      · exact absurd (h1 hy).1 (h ▸ hr)
      · exact absurd hy h.2.2
  obtain ⟨v, hv1, hv2⟩ := key
  obtain ⟨L, w, g1, g2, g3, g4, g5⟩ := shortest (T := fun x => Sees G x Y) hv1 hv2
  refine ⟨L ++ [w], ⟨g1, ?_, L, w, rfl, g4, ?_⟩, g2, ?_⟩
  · intro x hx
    rcases g3 x hx with rfl | hx
    · exact fun h => hr (h1 h).1
    · exact hx.2
  · intro x hx s hs hxs
    exact g5 x hx ⟨s, hs, hxs⟩
  · intro x hx
    exact (g3 x hx).imp id fun h => h.1

end ExactChords
