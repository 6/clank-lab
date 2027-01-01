import TreeClosure.PathMaps
/-! Conditions (S) and (N) of `Criterion.lean` are decided by a computation. Sets of maps and subsets of the algebra are listed by one search procedure, `search`. -/
namespace DTD
open OneLayer

/-! ### Search with a proved bound -/

/-- `K` has at most `c` elements. -/
def Bdd (K : Type) (c : Nat) : Prop := ∃ u : List K, u.length ≤ c ∧ ∀ k, k ∈ u

theorem Bdd.fin (n : Nat) : Bdd (Fin n) n := ⟨List.finRange n, by simp, List.mem_finRange⟩
theorem Bdd.bool : Bdd Bool 2 := ⟨[true, false], by simp, by intro x; cases x <;> simp⟩

theorem Bdd.map {K K' : Type} {c : Nat} (f : K → K') (hf : ∀ y, ∃ x, f x = y) : Bdd K c → Bdd K' c
  | ⟨u, h, h'⟩ => ⟨u.map f, by simpa using h, fun y => by obtain ⟨x, rfl⟩ := hf y; exact List.mem_map.2 ⟨x, h' x, rfl⟩⟩

theorem length_flatMap_le {X Y : Type} (c : Nat) (g : X → List Y) (hg : ∀ x, (g x).length ≤ c) :
    ∀ l : List X, (l.flatMap g).length ≤ l.length * c
  | [] => by simp
  | x :: l => by
      have := length_flatMap_le c g hg l
      have := hg x
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem Bdd.funFin {K : Type} {c : Nat} (h : Bdd K c) : ∀ n, Bdd (Fin n → K) (c ^ n)
  | 0 => ⟨[fun i => i.elim0], by simp, fun k => List.mem_singleton.2 (funext fun i => i.elim0)⟩
  | n+1 => by
      obtain ⟨u, a, b⟩ := h
      obtain ⟨w, a', b'⟩ := Bdd.funFin ⟨u, a, b⟩ n
      refine ⟨w.flatMap fun g => u.map fun x => Fin.cases (motive := fun _ => K) x g, ?_, fun k => ?_⟩
      · refine Nat.le_trans (length_flatMap_le c _ (fun g => by simpa using a) w) ?_
        rw [Nat.pow_succ]; exact Nat.mul_le_mul_right c a'
      · refine List.mem_flatMap.2 ⟨fun i => k i.succ, b' _, List.mem_map.2 ⟨k 0, b _, ?_⟩⟩
        funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem Bdd.fun {D K : Type} {d c : Nat} (hD : Bdd D d) (hK : Bdd K c) (hc : 1 ≤ c) : Bdd (D → K) (c ^ d) := by
  obtain ⟨u, a, b⟩ := hD
  have h : ∀ x, ∃ i : Fin u.length, u[i] = x := fun x => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (b x); exact ⟨⟨i, hi⟩, e⟩
  obtain ⟨w, p, q⟩ := (hK.funFin u.length).map
    (fun (g : Fin u.length → K) x => g (Classical.choose (h x))) (fun k => ⟨fun i => k u[i], funext fun x => by
      show k _ = k x; rw [Classical.choose_spec (h x)]⟩)
  exact ⟨w, Nat.le_trans p (Nat.pow_le_pow_right hc a), q⟩

/-- Depth-first search from `todo`. Elements with `same x y` count as one. The number `e` serves only for termination:
`search_spec` needs that there are fewer than `2^e` classes. -/
def search {X : Type} (same : X → X → Bool) (next : X → List X) (e : Nat) (seen : List X) : List X → List X
  | [] => seen
  | x :: todo =>
    if seen.any (same x) then search same next e seen todo
    else if _h : seen.length = 0 ∨ Nat.log2 seen.length < e then search same next e (x :: seen) (next x ++ todo)
    else seen
  termination_by todo => (2 ^ e - seen.length, todo.length)
  decreasing_by
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · apply Prod.Lex.left
      have h2 : seen.length < 2 ^ e := by
        rcases _h with h | h
        · rw [h]; exact Nat.pow_pos (Nat.succ_pos 1)
        · by_cases h0 : seen.length = 0
          · rw [h0]; exact Nat.pow_pos (Nat.succ_pos 1)
          · exact (Nat.log2_lt h0).1 h
      exact Nat.sub_lt_sub_left h2 (Nat.lt_succ_self _)

theorem search_spec {X K : Type} (same : X → X → Bool) (next : X → List X) (e : Nat) (key : X → K) {c : Nat}
    (hK : Bdd K c) (hc : c < 2 ^ e) (hs : ∀ x y, same x y = true ↔ key x = key y) (init : List X) :
    (∀ x, x ∈ init → ∃ y, y ∈ search same next e [] init ∧ key y = key x) ∧
    (∀ x, x ∈ search same next e [] init → ∀ y, y ∈ next x → ∃ z, z ∈ search same next e [] init ∧ key z = key y) ∧
    (∀ P : X → Prop, (∀ x, x ∈ init → P x) → (∀ x, P x → ∀ y, y ∈ next x → P y) →
      ∀ x, x ∈ search same next e [] init → P x) := by
  classical
  have bound : ∀ l : List X, (l.map key).Nodup → l.length ≤ c := by
    intro l h
    obtain ⟨u, a, b⟩ := hK
    have := List.Nodup.length_le_of_subset h (l₂ := u) (fun k _ => b k)
    simp at this; omega
  have main : ∀ (seen todo : List X), (seen.map key).Nodup →
      (∀ x, x ∈ seen → ∀ y, y ∈ next x → ∃ z, (z ∈ seen ∨ z ∈ todo) ∧ key z = key y) →
      (∀ x, x ∈ seen ∨ x ∈ todo → ∃ y, y ∈ search same next e seen todo ∧ key y = key x) ∧
      (∀ x, x ∈ search same next e seen todo → ∀ y, y ∈ next x → ∃ z, z ∈ search same next e seen todo ∧ key z = key y) ∧
      (∀ P : X → Prop, (∀ x, x ∈ seen ∨ x ∈ todo → P x) → (∀ x, P x → ∀ y, y ∈ next x → P y) →
        ∀ x, x ∈ search same next e seen todo → P x) := by
    intro seen todo
    fun_induction search same next e seen todo with
    | case1 seen =>
      intro _ h
      simp only [List.not_mem_nil, or_false] at h ⊢
      exact ⟨fun x hx => ⟨x, hx, rfl⟩, h, fun P a _ => a⟩
    | case2 seen x todo hx ih =>
      intro nd h
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hx
      have hxy := (hs _ _).1 hxy
      have swap : ∀ z, z ∈ seen ∨ z ∈ x :: todo → ∃ w, (w ∈ seen ∨ w ∈ todo) ∧ key w = key z := by
        rintro z (hz | hz)
        · exact ⟨z, .inl hz, rfl⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact ⟨y, .inl hy, hxy.symm⟩
          · exact ⟨z, .inr hz, rfl⟩
      obtain ⟨i1, i2, i3⟩ := ih nd (fun a ha b hb => by
        obtain ⟨z, hz, e1⟩ := h a ha b hb
        obtain ⟨w, hw, e2⟩ := swap z hz
        exact ⟨w, hw, e2.trans e1⟩)
      refine ⟨fun z hz => ?_, i2, fun P a b => i3 P (fun z hz => a z (hz.imp id (List.mem_cons_of_mem _))) b⟩
      obtain ⟨w, hw, e2⟩ := swap z hz
      obtain ⟨v, hv, e3⟩ := i1 w hw
      exact ⟨v, hv, e3.trans e2⟩
    | case3 seen x todo hx hl ih =>
      intro nd h
      have hx' : ∀ y, y ∈ seen → key y ≠ key x := fun y hy q =>
        hx (List.any_eq_true.2 ⟨y, hy, (hs _ _).2 q.symm⟩)
      obtain ⟨i1, i2, i3⟩ := ih (by
          simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
          exact ⟨hx', nd⟩) (by
        intro a ha b hb
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨b, .inr (List.mem_append_left _ hb), rfl⟩
        · obtain ⟨z, hz, e1⟩ := h a ha b hb
          refine ⟨z, ?_, e1⟩
          rcases hz with hz | hz
          · exact .inl (List.mem_cons_of_mem _ hz)
          · rcases List.mem_cons.1 hz with rfl | hz
            · exact .inl (List.mem_cons_self ..)
            · exact .inr (List.mem_append_right _ hz))
      refine ⟨fun z hz => i1 z ?_, i2, fun P a b => i3 P (fun z hz => ?_) b⟩
      · rcases hz with hz | hz
        · exact .inl (List.mem_cons_of_mem _ hz)
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact .inl (List.mem_cons_self ..)
          · exact .inr (List.mem_append_right _ hz)
      · rcases hz with hz | hz
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact a _ (.inr (List.mem_cons_self ..))
          · exact a _ (.inl hz)
        · rcases List.mem_append.1 hz with hz | hz
          · exact b x (a _ (.inr (List.mem_cons_self ..))) _ hz
          · exact a _ (.inr (List.mem_cons_of_mem _ hz))
    | case4 seen x todo hx hl =>
      intro nd _
      exfalso
      apply hl
      by_cases h0 : seen.length = 0
      · exact .inl h0
      · exact .inr ((Nat.log2_lt h0).2 (Nat.lt_of_le_of_lt (bound _ nd) hc))
  obtain ⟨a, b, c⟩ := main [] init (by simp) (by simp)
  exact ⟨fun x hx => a x (.inr hx), b, fun P p q => c P (fun x hx => p x (hx.resolve_left (by simp))) q⟩

/-! ### Maps and subsets as vectors -/

abbrev Map (n : Nat) := Vector (Fin n) n
abbrev Sub (n : Nat) := Vector Bool n

def Map.fn {n : Nat} (m : Map n) : Fin n → Fin n := fun i => m[i]
def tab {n : Nat} (f : Fin n → Fin n) : Map n := Vector.ofFn f

theorem fn_tab {n : Nat} (f : Fin n → Fin n) : (tab f).fn = f := by funext i; simp [tab, Map.fn]
theorem fn_inj {n : Nat} {a b : Map n} (h : a.fn = b.fn) : a = b := by
  apply Vector.ext; intro i hi; exact congrFun h ⟨i, hi⟩
theorem tab_fn {n : Nat} (m : Map n) : tab m.fn = m := fn_inj (fn_tab _)

theorem bdd_map (n : Nat) : Bdd (Map n) (n ^ n) := ((Bdd.fin n).funFin n).map tab fun m => ⟨m.fn, tab_fn m⟩
theorem bdd_sub (n : Nat) : Bdd (Sub n) (2 ^ n) :=
  (Bdd.bool.funFin n).map Vector.ofFn fun m => ⟨fun i => m[i], by apply Vector.ext; intro i hi; simp⟩

variable {p n : Nat} (op : Fin p → Fin n → Fin n → Fin n)

def letters (p : Nat) : List (Fin p × Bool) := (List.finRange p).flatMap fun f => [(f, false), (f, true)]
theorem mem_letters (γ : Fin p × Bool) : γ ∈ letters p := by
  obtain ⟨f, b⟩ := γ
  exact List.mem_flatMap.2 ⟨f, List.mem_finRange f, by cases b <;> simp⟩

def comp (a b : Map n) : Map n := tab fun i => a[b[i]]
theorem fn_comp (a b : Map n) : (comp a b).fn = a.fn ∘ b.fn := fn_tab _
def sideV (γ : Fin p × Bool) (b : Fin n) : Map n := tab (side op γ b)
theorem fn_sideV (γ : Fin p × Bool) (b : Fin n) : (sideV op γ b).fn = side op γ b := fn_tab _

/-! ### Condition (S) -/

/-- All products, without repetitions. -/
def prodL (l l' : List (Map n)) : List (Map n) := (l.flatMap fun a => l'.map (comp a)).eraseDups
def letterL (γ : Fin p × Bool) : List (Map n) := ((List.finRange n).map (sideV op γ)).eraseDups
def sameL (l l' : List (Map n)) : Bool := l.all (fun a => l'.contains a) && l'.all (fun a => l.contains a)

theorem mem_prodL (l l' : List (Map n)) (m : Map n) : m ∈ prodL l l' ↔ ∃ a, a ∈ l ∧ ∃ b, b ∈ l' ∧ comp a b = m := by
  simp [prodL, List.mem_eraseDups, List.mem_flatMap]
theorem mem_letterL (γ : Fin p × Bool) (m : Map n) : m ∈ letterL op γ ↔ ∃ b, sideV op γ b = m := by
  simp [letterL, List.mem_eraseDups]
theorem sameL_iff (l l' : List (Map n)) : sameL l l' = true ↔ (fun m => decide (m ∈ l)) = (fun m => decide (m ∈ l')) := by
  simp only [sameL, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨a, b⟩; funext m; exact decide_eq_decide.2 ⟨a m, b m⟩
  · intro h
    have := fun m => decide_eq_decide.1 (congrFun h m)
    exact ⟨fun m => (this m).1, fun m => (this m).2⟩

/-- The sets `Φ(v)`, `v` not empty, as lists. -/
def phis : List (List (Map n)) :=
  search sameL (fun l => (letters p).map fun γ => prodL (letterL op γ) l) (n ^ n + 1) [] ((letters p).map (letterL op))

/-- Condition (S) for one set `Φ(v)`. -/
def okS (l : List (Map n)) : Bool :=
  !sameL (prodL l l) l || l.all fun e => l.all fun k =>
    decide (comp (comp e k) k = comp e k) && l.all fun k' => decide (comp (comp e k) k' = comp (comp e k') k)

def decS : Bool := (phis op).all okS

/-- `l` lists `Φ(v)`. -/
def Lists (l : List (Map n)) (v : List (Fin p × Bool)) : Prop := ∀ m, m ∈ l ↔ Phi op v m.fn

theorem lists_letter (γ : Fin p × Bool) : Lists op (letterL op γ) [γ] := by
  intro m
  rw [mem_letterL]
  constructor
  · rintro ⟨b, rfl⟩; rw [fn_sideV]; exact Phi_single op γ b
  · rintro ⟨b, m', rfl, e⟩; exact ⟨b, fn_inj (by rw [fn_sideV, e]; rfl)⟩

theorem lists_prod {l l' : List (Map n)} {v w} (h : Lists op l v) (h' : Lists op l' w) :
    Lists op (prodL l l') (v ++ w) := by
  intro m
  rw [mem_prodL, Phi_append]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨_, _, (h a).1 ha, (h' b).1 hb, fn_comp a b⟩
  · rintro ⟨a, b, ha, hb, e⟩
    exact ⟨tab a, (h _).2 (by rwa [fn_tab]), tab b, (h' _).2 (by rwa [fn_tab]),
      fn_inj (by rw [fn_comp, fn_tab, fn_tab, e])⟩

theorem phis_spec : (∀ v, v ≠ [] → ∃ l, l ∈ phis op ∧ Lists op l v) ∧
    (∀ l, l ∈ phis op → ∃ v, v ≠ [] ∧ Lists op l v) := by
  obtain ⟨h1, h2, h3⟩ := search_spec sameL (fun l => (letters p).map fun γ => prodL (letterL op γ) l) (n ^ n + 1)
    (fun l m => decide (m ∈ l)) ((bdd_map n).fun .bool (by omega)) (Nat.pow_lt_pow_right (by omega) (by omega))
    sameL_iff ((letters p).map (letterL op))
  have conv : ∀ {l l' : List (Map n)} {v}, (fun m => decide (m ∈ l')) = (fun m => decide (m ∈ l)) →
      Lists op l v → Lists op l' v := fun e h m => (decide_eq_decide.1 (congrFun e m)).trans (h m)
  constructor
  · intro v
    induction v with
    | nil => intro h; exact absurd rfl h
    | cons γ v ih =>
      intro _
      by_cases hv : v = []
      · subst hv
        obtain ⟨l, hl, e⟩ := h1 _ (List.mem_map.2 ⟨γ, mem_letters γ, rfl⟩)
        exact ⟨l, hl, conv e (lists_letter op γ)⟩
      · obtain ⟨l, hl, k⟩ := ih hv
        obtain ⟨l', hl', e⟩ := h2 l hl _ (List.mem_map.2 ⟨γ, mem_letters γ, rfl⟩)
        exact ⟨l', hl', conv e (lists_prod op (lists_letter op γ) k)⟩
  · refine h3 (fun l => ∃ v, v ≠ [] ∧ Lists op l v) ?_ ?_
    · intro l hl
      obtain ⟨γ, _, rfl⟩ := List.mem_map.1 hl
      exact ⟨[γ], by simp, lists_letter op γ⟩
    · rintro l ⟨v, _, k⟩ l' hl'
      obtain ⟨γ, _, rfl⟩ := List.mem_map.1 hl'
      exact ⟨[γ] ++ v, by simp, lists_prod op (lists_letter op γ) k⟩

theorem decS_iff : decS op = true ↔ CondS op := by
  have one : ∀ l v, Lists op l v → (okS l = true ↔ ((∀ m, Phi op (v ++ v) m ↔ Phi op v m) →
      ∀ e k k', Phi op v e → Phi op v k → Phi op v k' → e ∘ k ∘ k = e ∘ k ∧ e ∘ k ∘ k' = e ∘ k' ∘ k)) := by
    intro l v h
    have h2 := lists_prod op h h
    have idem : sameL (prodL l l) l = true ↔ ∀ m, Phi op (v ++ v) m ↔ Phi op v m := by
      rw [sameL_iff]
      constructor
      · intro e m
        have := decide_eq_decide.1 (congrFun e (tab m))
        rwa [h2, h, fn_tab] at this
      · intro e; funext m; exact decide_eq_decide.2 ((h2 m).trans ((e _).trans (h m).symm))
    have fnEq : ∀ a b : Map n, a = b ↔ a.fn = b.fn := fun a b => ⟨fun e => e ▸ rfl, fn_inj⟩
    simp only [okS, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, idem, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, fnEq, fn_comp]
    constructor
    · intro k i e a b he ha hb
      have k := k.resolve_left (fun q => q i)
      have he := (h (tab e)).2 (by rwa [fn_tab])
      have ha := (h (tab a)).2 (by rwa [fn_tab])
      have hb := (h (tab b)).2 (by rwa [fn_tab])
      have := k _ he _ ha
      have t := this.2 _ hb
      simp only [fn_tab] at this t
      exact ⟨this.1, t⟩
    · intro k
      by_cases i : ∀ m, Phi op (v ++ v) m ↔ Phi op v m
      · right
        intro e he a ha
        exact ⟨(k i _ _ _ ((h e).1 he) ((h a).1 ha) ((h a).1 ha)).1,
          fun b hb => (k i _ _ _ ((h e).1 he) ((h a).1 ha) ((h b).1 hb)).2⟩
      · exact .inl i
  obtain ⟨h1, h2⟩ := phis_spec op
  simp only [decS, List.all_eq_true]
  constructor
  · intro h v hv
    obtain ⟨l, hl, k⟩ := h1 v hv
    exact (one l v k).1 (h l hl)
  · intro h l hl
    obtain ⟨v, hv, k⟩ := h2 l hl
    exact (one l v k).2 (h v hv)

/-! ### Condition (N) -/

/-- All maps of path words, the identity included. -/
def mons : List (Map n) :=
  search (fun a b => decide (a = b))
    (fun m => (letters p).flatMap fun γ => (List.finRange n).map fun b => comp (sideV op γ b) m) (n * n + 1) [] [tab id]

theorem pow_self_lt (n : Nat) : n ^ n < 2 ^ (n * n + 1) := by
  have h : n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n
  rw [← Nat.pow_mul] at h
  exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by omega) (by omega))

theorem mons_spec (m : Map n) : m ∈ mons op ↔ ∃ v, Phi op v m.fn := by
  obtain ⟨h1, h2, h3⟩ := search_spec (fun a b : Map n => decide (a = b))
    (fun m => (letters p).flatMap fun γ => (List.finRange n).map fun b => comp (sideV op γ b) m) (n * n + 1)
    id (bdd_map n) (pow_self_lt n) (by simp) [tab id]
  simp only [id_eq] at h1 h2
  constructor
  · refine h3 (fun m => ∃ v, Phi op v m.fn) ?_ ?_ m
    · intro x hx; cases List.mem_singleton.1 hx; exact ⟨[], fn_tab _⟩
    · rintro x ⟨v, hv⟩ y hy
      obtain ⟨γ, _, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
      exact ⟨γ :: v, b, _, hv, by rw [fn_comp, fn_sideV]⟩
  · rintro ⟨v, hv⟩
    have : ∀ v f, Phi op v f → tab f ∈ mons op := by
      intro v
      induction v with
      | nil =>
        intro f hf
        cases (show f = id from hf)
        obtain ⟨y, hy, e⟩ := h1 _ (List.mem_singleton.2 rfl)
        exact e ▸ hy
      | cons γ v ih =>
        rintro f ⟨b, m', h, rfl⟩
        obtain ⟨z, hz, e⟩ := h2 _ (ih m' h) (comp (sideV op γ b) (tab m'))
          (List.mem_flatMap.2 ⟨γ, mem_letters γ, List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩⟩)
        have : tab (side op γ b ∘ m') = z := by
          rw [e]; apply fn_inj; rw [fn_comp, fn_tab, fn_tab, fn_sideV]
        exact this ▸ hz
    exact tab_fn m ▸ this v _ hv

/-- `G ↦ { x : θ_{γ,b}(x) ∈ G for some b }`. -/
def deriv (γ : Fin p × Bool) (G : Sub n) : Sub n :=
  Vector.ofFn fun x => (List.finRange n).any fun b => G[side op γ b x]

/-- The set `{ b : M θ_{γ,b} R = M }`. -/
def absorbed (γ : Fin p × Bool) (M R : Map n) : Sub n := Vector.ofFn fun b => decide (comp M (comp (sideV op γ b) R) = M)

def nonempty (G : Sub n) : Bool := (List.finRange n).any fun b => G[b]

/-- The sets `B` of (N), and everything obtained from them by `deriv`. -/
def derivs : List (Sub n) :=
  let ms := mons op
  let bs := (letters p).flatMap fun γ => ms.flatMap fun M => ms.map fun R => absorbed op γ M R
  search (fun a b => decide (a = b)) (fun G => (letters p).map fun γ => deriv op γ G) (n + 1) [] (bs.filter nonempty)

/-- `f(G_(f,L), G_(f,R)) ⊆ G` for all `f`. -/
def okN (G : Sub n) : Bool := (List.finRange p).all fun f =>
  let l := deriv op (f, false) G
  let r := deriv op (f, true) G
  (List.finRange n).all fun x => !l[x] || (List.finRange n).all fun y => !r[y] || G[op f x y]

def decN : Bool := (derivs op).all (okN op)

def Sub.set (G : Sub n) : Fin n → Prop := fun x => G[x] = true

theorem deriv_iff (γ : Fin p × Bool) (G : Sub n) (x : Fin n) : (deriv op γ G).set x ↔ ∃ b, G.set (side op γ b x) := by
  simp [deriv, Sub.set]

theorem reach_deriv (γ : Fin p × Bool) (G : Sub n) (u : List (Fin p × Bool)) (a : Fin n) :
    Reach op G.set (γ :: u) a ↔ Reach op (deriv op γ G).set u a := by
  constructor
  · rintro ⟨_, ⟨b, m', h, rfl⟩, k⟩; exact ⟨m', h, (deriv_iff op γ G _).2 ⟨b, k⟩⟩
  · rintro ⟨m', h, k⟩
    obtain ⟨b, k⟩ := (deriv_iff op γ G _).1 k
    exact ⟨_, ⟨b, m', h, rfl⟩, k⟩

theorem okN_iff (G : Sub n) : okN op G = true ↔
    ∀ f x y, (deriv op (f, false) G).set x → (deriv op (f, true) G).set y → G.set (op f x y) := by
  simp only [okN, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', Sub.set]
  constructor
  · intro h f x y a b
    have := (h f x).resolve_left (by simp [a]) y
    exact this.resolve_left (by simp [b])
  · intro h f x
    by_cases a : (deriv op (f, false) G)[x] = true
    · right; intro y
      by_cases b : (deriv op (f, true) G)[y] = true
      · exact .inr (h f x y a b)
      · exact .inl (by simpa using b)
    · exact .inl (by simpa using a)

/-- If all sets in a family closed under `deriv` pass the test, they are path-closed. -/
theorem closed_of_ok (T : Sub n → Prop) (hT : ∀ G, T G → ∀ γ, T (deriv op γ G)) (ok : ∀ G, T G → okN op G = true)
    (t : Tree (Fin p) (Fin n)) : ∀ G, T G → (∀ e, e ∈ entries t → Reach op G.set e.1 e.2) → G.set (val op t) := by
  induction t with
  | leaf a =>
    intro G _ h
    obtain ⟨m, hm, k⟩ := h ([], a) (by simp [entries])
    cases (show m = id from hm); exact k
  | node f l r ihl ihr =>
    intro G hG h
    refine (okN_iff op G).1 (ok G hG) f _ _ (ihl _ (hT G hG _) ?_) (ihr _ (hT G hG _) ?_)
    · intro e he
      exact (reach_deriv op _ G _ _).1 (h ((f, false) :: e.1, e.2)
        (by simp only [entries, List.mem_append, List.mem_map]; exact .inl ⟨e, he, rfl⟩))
    · intro e he
      exact (reach_deriv op _ G _ _).1 (h ((f, true) :: e.1, e.2)
        (by simp only [entries, List.mem_append, List.mem_map]; exact .inr ⟨e, he, rfl⟩))

/-- `deriv` keeps path-closed sets path-closed. -/
theorem closed_deriv (G : Sub n) (h : PathClosed op G.set) (γ : Fin p × Bool) : PathClosed op (deriv op γ G).set := by
  intro t ht
  obtain ⟨u, a, hu⟩ := exists_entry t
  obtain ⟨m, hm, k⟩ := ht _ hu
  obtain ⟨b, k⟩ := (deriv_iff op γ G _).1 k
  refine (deriv_iff op γ G _).2 ⟨b, ?_⟩
  obtain ⟨f, d⟩ := γ
  cases d with
  | false =>
    refine h (.node f t (.leaf b)) fun e he => ?_
    simp only [entries, List.mem_append, List.mem_map] at he
    rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (reach_deriv op _ G _ _).2 (ht e he)
    · cases List.mem_singleton.1 he
      exact (reach_deriv op _ G _ _).2 ⟨id, rfl, (deriv_iff op _ G _).2 ⟨m a, k⟩⟩
  | true =>
    refine h (.node f (.leaf b) t) fun e he => ?_
    simp only [entries, List.mem_append, List.mem_map] at he
    rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · cases List.mem_singleton.1 he
      exact (reach_deriv op _ G _ _).2 ⟨id, rfl, (deriv_iff op _ G _).2 ⟨m a, k⟩⟩
    · exact (reach_deriv op _ G _ _).2 (ht e he)

theorem ok_of_closed (G : Sub n) (h : PathClosed op G.set) : okN op G = true := by
  rw [okN_iff]
  intro f x y hx hy
  refine h (.node f (.leaf x) (.leaf y)) fun e he => ?_
  simp only [entries, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact (reach_deriv op _ G _ _).2 ⟨id, rfl, hx⟩
  · exact (reach_deriv op _ G _ _).2 ⟨id, rfl, hy⟩

theorem absorbed_set (γ : Fin p × Bool) (M R : Map n) :
    (absorbed op γ M R).set = fun b => M.fn ∘ side op γ b ∘ R.fn = M.fn := by
  funext b
  have : ∀ a b : Map n, a = b ↔ a.fn = b.fn := fun a b => ⟨fun e => e ▸ rfl, fn_inj⟩
  simp [absorbed, Sub.set, this, fn_comp, fn_sideV]

theorem decN_iff : decN op = true ↔ CondN op := by
  let bs := (letters p).flatMap fun γ => (mons op).flatMap fun M => (mons op).map fun R => absorbed op γ M R
  obtain ⟨h1, h2, h3⟩ := search_spec (fun a b : Sub n => decide (a = b)) (fun G => (letters p).map fun γ => deriv op γ G)
    (n + 1) id (bdd_sub n) (Nat.pow_lt_pow_right (by omega) (by omega)) (by simp) (bs.filter nonempty)
  simp only [id_eq] at h1 h2
  have hbs : ∀ G, G ∈ bs.filter nonempty ↔ (∃ b, G.set b) ∧
      ∃ γ M R, M ∈ mons op ∧ R ∈ mons op ∧ absorbed op γ M R = G := by
    intro G
    simp only [List.mem_filter, bs, List.mem_flatMap, List.mem_map, nonempty, List.any_eq_true, List.mem_finRange, true_and, Sub.set]
    constructor
    · rintro ⟨⟨γ, _, M, hM, R, hR, e⟩, h⟩; exact ⟨h, γ, M, R, hM, hR, e⟩
    · rintro ⟨h, γ, M, R, hM, hR, e⟩; exact ⟨⟨γ, mem_letters γ, M, hM, R, hR, e⟩, h⟩
  simp only [decN, List.all_eq_true]
  constructor
  · intro ok v w γ M R hM hR hb t ht
    have hG : absorbed op γ (tab M) (tab R) ∈ derivs op := by
      obtain ⟨y, hy, e⟩ := h1 _ ((hbs _).2 ⟨by rw [absorbed_set]; simpa only [fn_tab] using hb, γ, tab M, tab R,
        (mons_spec op _).2 ⟨v, by rwa [fn_tab]⟩, (mons_spec op _).2 ⟨w, by rwa [fn_tab]⟩, rfl⟩)
      exact e ▸ hy
    have := closed_of_ok op (fun G => G ∈ derivs op) (fun G hG γ => by
      obtain ⟨y, hy, e⟩ := h2 G hG _ (List.mem_map.2 ⟨γ, mem_letters γ, rfl⟩)
      exact e ▸ hy) ok t _ hG
    rw [absorbed_set] at this
    simp only [fn_tab] at this
    exact this ht
  · intro h G hG
    refine ok_of_closed op G (h3 (fun G => PathClosed op G.set) ?_ ?_ G hG)
    · intro G hG
      obtain ⟨hb, γ, M, R, hM, hR, rfl⟩ := (hbs G).1 hG
      obtain ⟨v, hv⟩ := (mons_spec op M).1 hM
      obtain ⟨w, hw⟩ := (mons_spec op R).1 hR
      rw [absorbed_set] at hb ⊢
      exact h v w γ _ _ hv hw hb
    · intro G k G' hG'
      obtain ⟨γ, _, rfl⟩ := List.mem_map.1 hG'
      exact closed_deriv op G k γ

/-- (S) and (N) together, with the table of `op` computed once. -/
def decCond : Bool :=
  let T : Vector (Vector (Vector (Fin n) n) n) p := Vector.ofFn fun f => Vector.ofFn fun x => Vector.ofFn fun y => op f x y
  let op' : Fin p → Fin n → Fin n → Fin n := fun f x y => T[f][x][y]
  decS op' && decN op'

theorem decCond_iff : decCond op = true ↔ CondS op ∧ CondN op := by
  have : (fun (f : Fin p) (x y : Fin n) => (Vector.ofFn fun f => Vector.ofFn fun x => Vector.ofFn fun y => op f x y)[f][x][y]) = op := by
    funext f x y; simp
  simp only [decCond, Bool.and_eq_true]
  rw [this, decS_iff, decN_iff]

end DTD
