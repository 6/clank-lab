import Main

/-!
# The numbered statements of the paper

Lemma 3, Proposition 4 and Lemma 5, stated for lists of vertices, digraphs and the
definitions of `Challenge.lean`. The auxiliary types of the other files occur only in the
proofs. A directed path is given by the list of its vertices.
-/

namespace UpwardBooks

variable {V : Type}

/-! ## Lemma 5 -/

/-- Lemma 5 of the paper. The first two arcs form the path `P → M → Q`, the next two the
path `P' → M' → Q'`. -/
theorem paths_of_length_two {G : Digraph V} {p : ℕ} (B : UpwardBook G p) {P M Q P' M' Q' : V}
    (distinct : [P, M, Q, P', M', Q'].Nodup)
    (PM : G.Adj P M) (MQ : G.Adj M Q) (PM' : G.Adj P' M') (MQ' : G.Adj M' Q')
    (left : B.position P < B.position P') (right : B.position Q' < B.position Q)
    (first : B.page P M PM = B.page P' M' PM') (second : B.page M Q MQ = B.page M' Q' MQ') :
    B.position M < B.position P' ∨ B.position Q' < B.position M := by
  have ne : ∀ {u v : V}, u ≠ v → B.position u ≠ B.position v :=
    fun h e => h (B.position_injective e)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at distinct
  have h1 := ne distinct.2.1.2.1
  have h2 := ne distinct.2.1.2.2.1
  have h3 := ne distinct.2.1.2.2.2.1
  by_contra h
  push Not at h
  rcases Nat.lt_or_gt_of_ne h2 with lt | lt
  · exact B.noncrossing P M PM P' M' PM' left (by omega) lt first
  · exact B.noncrossing M' Q' MQ' M Q MQ lt (by omega) right second.symm

/-! ## Definition 2 and Lemma 3 -/

/-- Definition 2 of the paper: `P 0, …, P r` is a sweep. Each `P (i + 1)` arises from `P i`
by replacing the subpath with ends `c`, `d` and interior `I` by a path with the same ends
whose interior `J` consists of vertices that do not occur in `P 0, …, P i`. -/
def IsSweep (r : ℕ) (P : ℕ → List V) : Prop :=
  (P 0).Nodup ∧ ∀ i < r, ∃ (A I J B : List V) (c d : V),
    P i = A ++ c :: (I ++ d :: B) ∧ P (i + 1) = A ++ c :: (J ++ d :: B) ∧
      J.Nodup ∧ ∀ v ∈ J, ∀ j ≤ i, v ∉ P j

/-- The digraph of a sweep: all vertices and arcs of the paths `P 0, …, P r`. -/
def sweepDigraph (r : ℕ) (P : ℕ → List V) : Digraph {v : V // ∃ i ≤ r, v ∈ P i} where
  Adj u v := ∃ i ≤ r, ∃ A B : List V, P i = A ++ u.1 :: v.1 :: B

/-- A digraph that maps injectively into an upward planar digraph is upward planar. -/
theorem UpwardPlanar.comap {W : Type} {G : Digraph V} {H : Digraph W} (h : UpwardPlanar G)
    (f : W → V) (inj : Function.Injective f) (adj : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) :
    UpwardPlanar H := by
  obtain ⟨D⟩ := h
  exact ⟨{
    point := fun w => D.point (f w)
    point_injective := D.point_injective.comp inj
    curve := fun u v h => D.curve _ _ (adj u v h)
    rising := fun u v h => D.rising _ _ (adj u v h)
    avoids := fun u v h t w e => (D.avoids _ _ (adj u v h) t (f w) e).imp (@inj _ _) (@inj _ _)
    planar := by
      intro u v h u' v' h' s t ne e
      obtain ⟨w, hw⟩ := D.planar _ _ (adj u v h) _ _ (adj u' v' h') s t
        (fun e => ne (Prod.ext (inj (Prod.mk.inj e).1) (inj (Prod.mk.inj e).2))) e
      rcases D.avoids _ _ (adj u v h) s w hw with rfl | rfl
      · exact ⟨u, hw⟩
      · exact ⟨v, hw⟩ }⟩

/-- Consecutive elements of a chain are related. -/
theorem chain_at {R : V → V → Prop} {A B : List V} {u v : V}
    (h : (A ++ u :: v :: B).IsChain R) : R u v := by
  have := h.right_of_append
  rw [List.isChain_cons_cons] at this
  exact this.1

/-- Lemma 3 of the paper: the digraph of a sweep is upward planar. -/
theorem sweepDigraph_upwardPlanar {r : ℕ} {P : ℕ → List V} (h : IsSweep r P) :
    UpwardPlanar (sweepDigraph r P) := by
  classical
  rcases isEmpty_or_nonempty V with empty | ⟨⟨v₀⟩⟩
  · exact ⟨{
      point := fun v => (empty.false v.1).elim
      point_injective := fun v => (empty.false v.1).elim
      curve := fun v => (empty.false v.1).elim
      rising := fun v => (empty.false v.1).elim
      avoids := fun v => (empty.false v.1).elim
      planar := fun v => (empty.false v.1).elim }⟩
  -- draw the paths one after another
  have draw : ∀ i ≤ r, ∃ (D : Picture) (σ : ℕ → V), Good D ∧ Set.InjOn σ {a | a < D.N} ∧
      D.l.map σ = P i ∧ (∀ a < D.N, ∃ j ≤ i, σ a ∈ P j) ∧
      (∀ j ≤ i, ∀ v ∈ P j, ∃ a < D.N, σ a = v) ∧
      ∀ j ≤ i, ∀ A B u v, P j = A ++ u :: v :: B → ∃ a b, D.Arc a b ∧ σ a = u ∧ σ b = v := by
    -- arcs of a frontier
    have front : ∀ {D : Picture} {σ : ℕ → V}, Good D → ∀ {A B u v},
        D.l.map σ = A ++ u :: v :: B → ∃ a b, D.Arc a b ∧ σ a = u ∧ σ b = v := by
      intro D σ G A B u v e
      obtain ⟨A', L, hl, -, e⟩ := List.map_eq_append_iff.mp e
      obtain ⟨a, L, rfl, ha, e⟩ := List.map_eq_cons_iff.mp e
      obtain ⟨b, L, rfl, hb, -⟩ := List.map_eq_cons_iff.mp e
      exact ⟨a, b, chain_at (hl ▸ G.front_arc), ha, hb⟩
    intro i
    induction i with
    | zero =>
      intro _
      have get : ∀ a (ha : a < (P 0).length), (P 0).getD a v₀ = (P 0)[a] := fun a ha => by
        simp [List.getD_eq_getElem?_getD, ha]
      have e : (line (P 0).length).l.map (fun a => (P 0).getD a v₀) = P 0 := by
        apply List.ext_getElem (by simp [line])
        intro a h1 h2
        simp only [line, List.getElem_map, List.getElem_range]
        exact get a h2
      refine ⟨line (P 0).length, fun a => (P 0).getD a v₀, line_good _, ?_, e, ?_, ?_, ?_⟩
      · intro a ha b hb e
        simp only [line, Set.mem_ofPred_eq] at ha hb
        simp only [get a ha, get b hb] at e
        exact (List.Nodup.getElem_inj_iff h.1).mp e
      · intro a ha
        simp only [line] at ha
        exact ⟨0, le_rfl, by simp only [get a ha]; exact List.getElem_mem ha⟩
      · intro j hj v hv
        obtain rfl : j = 0 := by omega
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
        exact ⟨a, ha, get a ha⟩
      · intro j hj A B u v hP
        obtain rfl : j = 0 := by omega
        exact front (line_good _) (e.trans hP)
    | succ i ih =>
      intro hi
      obtain ⟨D, σ, G, inj, hl, used, all, arcs⟩ := ih (by omega)
      obtain ⟨A, I, J, B, c, d, h1, h2, nd, fresh⟩ := h.2 i (by omega)
      rw [h1] at hl
      obtain ⟨A', L, hD, eA, e⟩ := List.map_eq_append_iff.mp hl
      obtain ⟨a, L, rfl, ha, e⟩ := List.map_eq_cons_iff.mp e
      obtain ⟨I', L, rfl, -, e⟩ := List.map_eq_append_iff.mp e
      obtain ⟨b, B', rfl, hb, eB⟩ := List.map_eq_cons_iff.mp e
      obtain ⟨D', G', hl', hN, sub⟩ := G.bulge (pre := A') (I := I') (post := B') (a := a)
        (b := b) J.length (by simp [hD])
      let τ : ℕ → V := fun x => if x < D.N then σ x else J.getD (x - D.N) v₀
      have old : ∀ x < D.N, τ x = σ x := fun x hx => ite_eq_left hx
      have new : ∀ x (h : x < J.length), τ (D.N + x) = J[x] := fun x hx => by
        simp [τ, List.getD_eq_getElem?_getD, hx]
      have oldl : ∀ x ∈ D.l, τ x = σ x := fun x hx => old x (G.front_mem x hx).1
      have e' : D'.l.map τ = P (i + 1) := by
        have m1 : A'.map τ = A := by
          rw [← eA]; exact List.map_congr_left fun x hx => oldl x (by simp [hD, hx])
        have m2 : B'.map τ = B := by
          rw [← eB]; exact List.map_congr_left fun x hx => oldl x (by simp [hD, hx])
        have m3 : (List.range' D.N J.length).map τ = J := by
          apply List.ext_getElem (by simp)
          intro x h1 h2
          simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
          exact new x h2
        rw [hl', h2]
        simp [m1, m2, m3, oldl a (by simp [hD]), oldl b (by simp [hD]), ha, hb]
      have cases' : ∀ x < D'.N, x < D.N ∨ ∃ y, ∃ hy : y < J.length, x = D.N + y := fun x hx =>
        (lt_or_ge x D.N).imp id fun h => ⟨x - D.N, by omega, by omega⟩
      have apart : ∀ x < D.N, ∀ y (hy : y < J.length), σ x ≠ J[y] := by
        intro x hx y hy e
        obtain ⟨j, hj, m⟩ := used x hx
        exact fresh _ (List.getElem_mem hy) j hj (e ▸ m)
      refine ⟨D', τ, G', ?_, e', ?_, ?_, ?_⟩
      · intro x hx y hy e
        rcases cases' x hx with h3 | ⟨x, h3, rfl⟩ <;> rcases cases' y hy with h4 | ⟨y, h4, rfl⟩
        · rw [old x h3, old y h4] at e; exact inj h3 h4 e
        · rw [old x h3, new y h4] at e; exact (apart x h3 y h4 e).elim
        · rw [new x h3, old y h4] at e; exact (apart y h4 x h3 e.symm).elim
        · rw [new x h3, new y h4] at e
          rw [(List.Nodup.getElem_inj_iff nd).mp e]
      · intro x hx
        rcases cases' x hx with h3 | ⟨x, h3, rfl⟩
        · obtain ⟨j, hj, m⟩ := used x h3
          exact ⟨j, by omega, by rwa [old x h3]⟩
        · exact ⟨i + 1, le_rfl, by rw [new x h3, h2]; simp⟩
      · intro j hj v hv
        rcases Nat.lt_or_ge j (i + 1) with lt | ge
        · obtain ⟨x, hx, rfl⟩ := all j (by omega) v hv
          exact ⟨x, by omega, old x hx⟩
        · obtain rfl : j = i + 1 := by omega
          rw [← e'] at hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact ⟨x, (G'.front_mem x hx).1, rfl⟩
      · intro j hj A B u v hP
        rcases Nat.lt_or_ge j (i + 1) with lt | ge
        · obtain ⟨x, y, ⟨e, he, rfl, rfl⟩, rfl, rfl⟩ := arcs j (by omega) A B u v hP
          exact ⟨e.u, e.v, ⟨e, sub he, rfl, rfl⟩, old _ (G.mem e he).1, old _ (G.mem e he).2⟩
        · obtain rfl : j = i + 1 := by omega
          exact front G' (e'.trans hP)
  obtain ⟨D, σ, G, inj, -, -, all, arcs⟩ := draw r le_rfl
  choose f hf eq using fun v : {v : V // ∃ i ≤ r, v ∈ P i} =>
    all v.2.choose v.2.choose_spec.1 v.1 v.2.choose_spec.2
  refine G.upwardPlanar.comap (fun v => ⟨f v, hf v⟩) ?_ ?_
  · intro u v e
    exact Subtype.ext ((eq u).symm.trans ((congrArg σ (Fin.val_eq_of_eq e)).trans (eq v)))
  · rintro u v ⟨i, hi, A, B, hP⟩
    obtain ⟨a, b, ⟨e, he, rfl, rfl⟩, h1, h2⟩ := arcs i hi A B _ _ hP
    have e1 : f u = e.u := inj (hf u) (G.mem e he).1 ((eq u).trans h1.symm)
    have e2 : f v = e.v := inj (hf v) (G.mem e he).2 ((eq v).trans h2.symm)
    exact ⟨e, he, e1.symm, e2.symm⟩

/-! ## The digraphs `D k` of Section 3

A move `(c, i, j)` replaces a subpath: the first `c + 1` vertices of the path stay, the next
`i` vertices are removed and `j` new vertices take their place. Vertices are natural numbers,
and the new ones are the smallest numbers not used before. -/

abbrev Move := ℕ × ℕ × ℕ

/-- One move. The first component of a state is the number of vertices used so far, the
second is the current path. -/
def replace (s : ℕ × List ℕ) (e : Move) : ℕ × List ℕ :=
  (s.1 + e.2.2, s.2.take (e.1 + 1) ++ List.range' s.1 e.2.2 ++ s.2.drop (e.1 + 1 + e.2.1))

/-- The same moves on a path with `a` more vertices in front. -/
def shift (a : ℕ) (M : List Move) : List Move := M.map fun e => (a + e.1, e.2)

/-- The moves of the reversed sweep. -/
def reversed (M : List Move) : List Move := M.reverse.map fun e => (e.1, e.2.2, e.2.1)

/-- The gadget, a sweep from `A → a → b → B` to `A → B`. Here `l` is half the number of
vertices of the long path of the previous digraph and `M` are the moves of its sweep. The
four groups are the four steps in the paper. -/
def gadget (l : ℕ) (M : List Move) : List Move :=
  ((1, 0, 2) :: shift 2 (reversed M) ++ [(l + 1, 0, 3)]) ++
  [(0, 0, l), (2 * l + 2, 0, l), (3 * l + 3, 0, l), (5 * l + 5, 0, l)] ++
  [(l, l + 1, 0), (l, 1, 0), (3 * l + 2, l + 1, 0), (3 * l + 1, 1, 0)] ++
  (shift 1 M ++ shift 4 M ++ [(0, 2, 0), (1, 2, 0), (0, 1, 0)])

/-- The number `m` of gadgets. -/
def gadgets (p : ℕ) : ℕ := 3 * p ^ 6 + 1

/-- Half the number of vertices of the long path of `D k`. -/
def half (p : ℕ) : ℕ → ℕ
  | 0 => 2
  | _ + 1 => 2 * gadgets p + 2

/-- The moves of the sweep of `D k`. For `D (k + 1)`, first `C → S → H → D` is replaced by
the arc `C → D`. Then, from the innermost gadget to the outermost, the path of length three
from `a` to `b` is replaced by an arc and the gadget is applied to `A → a → b → B`. Here `A`
has `2 * i` vertices before it. -/
def moves (p : ℕ) : ℕ → List Move
  | 0 => [(0, 2, 0)]
  | k + 1 => (2 * gadgets p, 2, 0) :: (List.range (gadgets p)).reverse.flatMap fun i =>
      (2 * i + 1, 2, 0) :: shift (2 * i) (gadget (half p k) (moves p k))

/-- The paths of the sweep of `D k`. The first one is the long path. -/
def path (p k i : ℕ) : List ℕ :=
  (((moves p k).take i).foldl replace (2 * half p k, List.range (2 * half p k))).2

/-- The digraph `D k`, for a given number `p` of pages. -/
def D (p k : ℕ) : Digraph {v : ℕ // ∃ i ≤ (moves p k).length, v ∈ path p k i} :=
  sweepDigraph (moves p k).length (path p k)

theorem two_le_half (p k : ℕ) : 2 ≤ half p k := by
  cases k <;> simp [half]

/-- The vertices of the long path of `D k`, in order. -/
def longPath (p k : ℕ) (i : ℕ) (h : i < 2 * half p k) :
    {v : ℕ // ∃ i ≤ (moves p k).length, v ∈ path p k i} :=
  ⟨i, 0, Nat.zero_le _, by simpa [path] using h⟩

/-- `A`, the first vertex of the lower half of the long path of `D k`. -/
def lowerFirst (p k : ℕ) := longPath p k 0 (by have := two_le_half p k; omega)

/-- `S`, the last vertex of the lower half. -/
def lowerLast (p k : ℕ) := longPath p k (half p k - 1) (by have := two_le_half p k; omega)

/-- `H`, the first vertex of the upper half. -/
def upperFirst (p k : ℕ) := longPath p k (half p k) (by have := two_le_half p k; omega)

/-- `B`, the last vertex of the upper half. -/
def upperLast (p k : ℕ) := longPath p k (2 * half p k - 1) (by have := two_le_half p k; omega)

/-! ### The moves of a disk -/

open Upward (Disk Layout Fits Side Chain Rich Bundle Sector SetV splice)

/-- The moves of a disk, read from its first path to its second. -/
def mv : {m n : ℕ} → Disk m n → List Move
  | _, _, .face i j => [(0, i, j)]
  | _, _, .pad a d _ => shift a (mv d)
  | _, _, .glue d e => mv d ++ mv e
  | _, _, .flip d => reversed (mv d)
  | _, _, .surround d e => shift 1 (mv d) ++ mv e

theorem shift_append (a : ℕ) (M M' : List Move) : shift a (M ++ M') = shift a M ++ shift a M' :=
  List.map_append

theorem shift_shift (a b : ℕ) (M : List Move) : shift a (shift b M) = shift (a + b) M := by
  simp [shift, Nat.add_assoc]

theorem shift_zero (M : List Move) : shift 0 M = M := by simp [shift]

theorem reversed_append (M M' : List Move) :
    reversed (M ++ M') = reversed M' ++ reversed M := by simp [reversed]

theorem reversed_shift (a : ℕ) (M : List Move) : reversed (shift a M) = shift a (reversed M) := by
  simp [reversed, shift, List.map_reverse]

theorem reversed_reversed (M : List Move) : reversed (reversed M) = M := by
  simp [reversed, List.map_reverse, Function.comp_def]

/-- Every move of the list is within the path to which it is applied. -/
def Legal : List Move → ℕ × List ℕ → Prop
  | [], _ => True
  | e :: M, s => e.1 + 1 + e.2.1 < s.2.length ∧ Legal M (replace s e)

/-- Every path on the way satisfies `Q`. -/
def Along (Q : List ℕ → Prop) : List Move → ℕ × List ℕ → Prop
  | [], s => Q s.2
  | e :: M, s => Q s.2 ∧ Along Q M (replace s e)

theorem Legal.append {M M' : List Move} {s : ℕ × List ℕ} (h : Legal M s)
    (h' : Legal M' (M.foldl replace s)) : Legal (M ++ M') s := by
  induction M generalizing s with
  | nil => exact h'
  | cons e M ih => exact ⟨h.1, ih h.2 h'⟩

theorem Along.first {Q : List ℕ → Prop} {M : List Move} {s : ℕ × List ℕ} (h : Along Q M s) :
    Q s.2 := by
  cases M with
  | nil => exact h
  | cons e M => exact h.1

theorem Along.last {Q : List ℕ → Prop} {M : List Move} {s : ℕ × List ℕ} (h : Along Q M s) :
    Q (M.foldl replace s).2 := by
  induction M generalizing s with
  | nil => exact h
  | cons e M ih => exact ih h.2

theorem Along.split {Q : List ℕ → Prop} {M M' : List Move} {s : ℕ × List ℕ}
    (h : Along Q (M ++ M') s) : Along Q M s ∧ Along Q M' (M.foldl replace s) := by
  induction M generalizing s with
  | nil => exact ⟨h.first, h⟩
  | cons e M ih => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

theorem along_of {Q : List ℕ → Prop} {M : List Move} {s : ℕ × List ℕ}
    (h : ∀ i ≤ M.length, Q ((M.take i).foldl replace s).2) : Along Q M s := by
  induction M generalizing s with
  | nil => exact h 0 le_rfl
  | cons e M ih =>
    exact ⟨h 0 (Nat.zero_le _), ih fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩

/-- The positions of the vertices that a list of moves uses. -/
def Used (σ : ℕ → ℕ) (l : List ℕ) (N N' : ℕ) : SetV :=
  fun s => ∃ a, σ a = s ∧ (a ∈ l ∨ (N ≤ a ∧ a < N'))

/-- The list `M` turns every subpath `l` with `m` vertices into one with `n` vertices, and
for every layout in which all paths on the way are paths, `T` holds. -/
def Does (M : List Move) (m n : ℕ)
    (T : ∀ {p : ℕ}, Layout p → List ℕ → List ℕ → SetV → Prop) : Prop :=
  ∀ (N : ℕ) (pre l post : List ℕ), l.length = m → (pre ++ l ++ post).Nodup →
    (∀ x ∈ pre ++ l ++ post, x < N) →
    ∃ (N' : ℕ) (r : List ℕ),
      (shift pre.length M).foldl replace (N, pre ++ l ++ post) = (N', pre ++ r ++ post) ∧
      r.length = n ∧ N ≤ N' ∧ (∀ a ∈ r, a ∈ l ∨ N ≤ a) ∧ (pre ++ r ++ post).Nodup ∧
      (∀ x ∈ pre ++ r ++ post, x < N') ∧ Legal (shift pre.length M) (N, pre ++ l ++ post) ∧
      ∀ (p : ℕ) (g : Layout p) (σ : ℕ → ℕ), Set.InjOn σ {a | a < N'} →
        Along (fun l => Chain g (l.map σ)) (shift pre.length M) (N, pre ++ l ++ post) →
        T g (l.map σ) (r.map σ) (Used σ l N N')

theorem chain_mid {p : ℕ} {g : Layout p} : ∀ {pre l post : List ℕ},
    Chain g (pre ++ l ++ post) → Chain g l := by
  have right : ∀ {pre l : List ℕ}, Chain g (pre ++ l) → Chain g l := by
    intro pre l h
    induction pre with
    | nil => exact h
    | cons a pre ih =>
      refine ih ?_
      cases e : pre ++ l with
      | nil => trivial
      | cons b t => rw [List.cons_append, e] at h; exact h.2
  have left : ∀ {l post : List ℕ}, Chain g (l ++ post) → Chain g l := by
    intro l post h
    induction l with
    | nil => trivial
    | cons a l ih =>
      cases l with
      | nil => trivial
      | cons b l => exact ⟨h.1, ih h.2⟩
  intro pre l post h
  exact right (left h)

theorem side_of {p : ℕ} {g : Layout p} {σ : ℕ → ℕ} {pre l post l₀ : List ℕ} {n N N' : ℕ}
    (len : l.length = n) (c : Chain g ((pre ++ l ++ post).map σ))
    (mem : ∀ a ∈ l, a ∈ l₀ ∨ (N ≤ a ∧ a < N')) : Side g (Used σ l₀ N N') n (l.map σ) := by
  refine ⟨by simp [len], chain_mid (pre := pre.map σ) (post := post.map σ) (by simpa using c), ?_⟩
  intro s hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  exact ⟨a, rfl, mem a ha⟩

theorem does_face (i j : ℕ) : Does [(0, i, j)] (i + 2) (j + 2) fun g l r U =>
    Side g U (i + 2) l ∧ Side g U (j + 2) r ∧
      ∃ a b I J, l = a :: I ++ [b] ∧ r = a :: J ++ [b] := by
  intro N pre l post len nd low
  obtain ⟨a, b, I, rfl, hI⟩ := Upward.split2 len
  have run : replace (N, pre ++ (a :: I ++ [b]) ++ post) (pre.length + 0, i, j) =
      (N + j, pre ++ (a :: List.range' N j ++ [b]) ++ post) := by
    have e : pre ++ (a :: I ++ [b]) ++ post = (pre ++ [a]) ++ (I ++ (b :: post)) := by simp
    have h1 : pre.length + 0 + 1 = (pre ++ [a]).length := by simp
    have h2 : pre.length + 0 + 1 + i = (pre ++ [a]).length + I.length := by simp [hI]
    simp only [replace, e, h2]
    rw [List.take_left' h1.symm, ← List.drop_drop, List.drop_left, List.drop_left]
    simp
  have new : ∀ x ∈ List.range' N j, N ≤ x ∧ x < N + j := fun x hx => by
    simpa [List.mem_range'_1] using hx
  have fresh : ∀ x ∈ a :: List.range' N j ++ [b], x ∈ a :: I ++ [b] ∨ N ≤ x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inr (new x h).1
    · exact .inl (.inr h)
  have high : ∀ x ∈ pre ++ (a :: List.range' N j ++ [b]) ++ post, x < N + j := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have lo := low x
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at lo
    have := new x
    grind
  refine ⟨N + j, a :: List.range' N j ++ [b], by simpa [shift] using run, by simp, by omega,
    fresh, ?_, high, ?_, ?_⟩
  · have notnew : ∀ x ∈ pre ++ (a :: I ++ [b]) ++ post, x ∉ List.range' N j := fun x hx h => by
      have := low x hx; have := new x h; omega
    have nr : (List.range' N j).Nodup := List.nodup_range'
    have p1 : (pre ++ (a :: List.range' N j ++ [b]) ++ post).Perm
        (List.range' N j ++ (pre ++ (a :: [b]) ++ post)) := by
      rw [List.perm_iff_count]; intro x; simp [List.count_append, List.count_cons]; omega
    have p2 : (pre ++ (a :: I ++ [b]) ++ post).Perm (I ++ (pre ++ (a :: [b]) ++ post)) := by
      rw [List.perm_iff_count]; intro x; simp [List.count_append, List.count_cons]; omega
    rw [p1.nodup_iff, List.nodup_append]
    refine ⟨nr, (List.nodup_append.mp (p2.nodup_iff.mp nd)).2.1, ?_⟩
    rintro x hx y hy rfl
    refine notnew x ?_ hx
    exact p2.mem_iff.mpr (List.mem_append_right _ hy)
  · refine ⟨?_, trivial⟩
    simp [hI]; omega
  · intro p g σ inj al
    have c1 := al.first
    have c2 := al.last
    have e2 : ((shift pre.length [(0, i, j)]).foldl replace
        (N, pre ++ (a :: I ++ [b]) ++ post)).2 =
          pre ++ (a :: List.range' N j ++ [b]) ++ post := by
      simpa [shift] using congrArg Prod.snd run
    rw [e2] at c2
    refine ⟨side_of (by simp [hI]) c1 fun x hx => .inl hx, side_of (by simp) c2 ?_,
      σ a, σ b, I.map σ, (List.range' N j).map σ, by simp, by simp⟩
    intro x hx
    exact (fresh x hx).imp id fun h => ⟨h, high x (by simp [List.mem_append] at hx ⊢; tauto)⟩

theorem Does.pad {M : List Move} {m n : ℕ} {T} (h : Does M m n T) (a b : ℕ) :
    Does (shift a M) (a + m + b) (a + n + b) fun g l r U =>
      Side g U (a + m + b) l ∧ Side g U (a + n + b) r ∧
      ∃ (i j v w : List ℕ) (W : SetV), i.length = a ∧ j.length = b ∧ l = i ++ v ++ j ∧
        r = i ++ w ++ j ∧ T g v w W ∧ (∀ x, W x → U x) ∧ ∀ x, W x → x ∉ i ∧ x ∉ j := by
  intro N pre l post len nd low
  obtain ⟨i, v, j, rfl, hi, hv, hj⟩ : ∃ i v j : List ℕ, l = i ++ v ++ j ∧ i.length = a ∧
      v.length = m ∧ j.length = b := by
    refine ⟨l.take a, (l.drop a).take m, (l.drop a).drop m, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    all_goals simp only [List.length_take, List.length_drop]; omega
  have as : ∀ z : List ℕ, pre ++ (i ++ z ++ j) ++ post = (pre ++ i) ++ z ++ (j ++ post) :=
    fun z => by simp
  rw [as] at nd low
  obtain ⟨N', w, run, hw, hN, fresh, nd', low', legal, tr⟩ :=
    h N (pre ++ i) v (j ++ post) hv nd low
  have sh : shift pre.length (shift a M) = shift (pre ++ i).length M := by
    rw [shift_shift, List.length_append, hi]
  refine ⟨N', i ++ w ++ j, ?_⟩
  rw [sh, as, as]
  have fresh' : ∀ x ∈ i ++ w ++ j, x ∈ i ++ v ++ j ∨ N ≤ x := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    have := fresh x
    tauto
  refine ⟨run, by simp [hi, hw, hj, Nat.add_assoc], hN, fresh', nd', low', legal, ?_⟩
  intro p g σ inj al
  have c1 := al.first
  have c2 := al.last
  rw [run] at c2
  simp only at c1 c2
  rw [← as] at c1 c2
  refine ⟨side_of len c1 fun x hx => .inl hx,
    side_of (by simp [hi, hw, hj, Nat.add_assoc]) c2 ?_, i.map σ, j.map σ, v.map σ, w.map σ,
    Used σ v N N', by simp [hi], by simp [hj], by simp, by simp, tr p g σ inj al, ?_, ?_⟩
  · intro x hx
    refine (fresh' x hx).imp id fun h => ⟨h, low' x ?_⟩
    rw [← as]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  · rintro _ ⟨x, rfl, hx⟩
    exact ⟨x, rfl, hx.imp (fun h => by simp [h]) id⟩
  · -- the vertices used are not in the unchanged parts
    have sep : ∀ x, (x ∈ v ∨ (N ≤ x ∧ x < N')) → ∀ y, y ∈ i ∨ y ∈ j → σ x ≠ σ y := by
      intro x hx y hy e
      have ylow : y < N := low y (by simp only [List.mem_append]; tauto)
      have xlow : x < N' := hx.elim (fun h => lt_of_lt_of_le
        (low x (by simp only [List.mem_append]; tauto)) hN) And.right
      have := inj xlow (lt_of_lt_of_le ylow hN) e
      subst this
      rcases hx with hx | hx
      · simp only [List.nodup_append, List.mem_append] at nd
        grind
      · omega
    rintro _ ⟨x, rfl, hx⟩
    constructor <;> intro h <;> obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    · exact sep x hx y (.inl hy) e.symm
    · exact sep x hx y (.inr hy) e.symm

theorem Does.append {M M' : List Move} {m n k : ℕ} {T T'} (h : Does M m n T)
    (h' : Does M' n k T') : Does (M ++ M') m k fun g l r U =>
      Side g U m l ∧ Side g U k r ∧ ∃ (v : List ℕ) (W W' : SetV), T g l v W ∧ T' g v r W' ∧
        (∀ x, W x → U x) ∧ (∀ x, W' x → U x) ∧ ∀ x, W x → W' x → x ∈ v := by
  intro N pre l post len nd low
  obtain ⟨N₁, v, run₁, hv, hN₁, fresh₁, nd₁, low₁, legal₁, tr₁⟩ := h N pre l post len nd low
  obtain ⟨N₂, r, run₂, hr, hN₂, fresh₂, nd₂, low₂, legal₂, tr₂⟩ := h' N₁ pre v post hv nd₁ low₁
  have fresh : ∀ x ∈ r, x ∈ l ∨ N ≤ x := fun x hx =>
    (fresh₂ x hx).elim (fresh₁ x) fun h => .inr (hN₁.trans h)
  refine ⟨N₂, r, ?_, hr, hN₁.trans hN₂, fresh, nd₂, low₂, ?_, ?_⟩
  · rw [shift_append, List.foldl_append, run₁, run₂]
  · rw [shift_append]; exact legal₁.append (by rw [run₁]; exact legal₂)
  intro p g σ inj al
  have c1 := al.first
  have c2 := al.last
  rw [shift_append, List.foldl_append, run₁, run₂] at c2
  rw [shift_append] at al
  obtain ⟨al₁, al₂⟩ := al.split
  rw [run₁] at al₂
  have vlow : ∀ x ∈ v, x < N₁ := fun x hx => low₁ x (by simp [hx])
  have llow : ∀ x ∈ l, x < N := fun x hx => low x (by simp [hx])
  refine ⟨side_of len c1 fun x hx => .inl hx, side_of hr c2 fun x hx =>
      (fresh x hx).imp id fun h => ⟨h, low₂ x (by simp [hx])⟩, v.map σ, _, _,
    tr₁ p g σ (inj.mono fun a (ha : a < N₁) => lt_of_lt_of_le ha hN₂) al₁,
    tr₂ p g σ inj al₂, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl, hx⟩
    exact ⟨x, rfl, hx.imp id fun h => ⟨h.1, lt_of_lt_of_le h.2 hN₂⟩⟩
  · rintro _ ⟨x, rfl, hx⟩
    rcases hx with hx | hx
    · exact ⟨x, rfl, (fresh₁ x hx).imp id fun h => ⟨h, lt_of_lt_of_le (vlow x hx) hN₂⟩⟩
    · exact ⟨x, rfl, .inr ⟨hN₁.trans hx.1, hx.2⟩⟩
  · rintro _ ⟨x, rfl, hx⟩ ⟨y, e, hy⟩
    have x1 : x < N₁ := hx.elim (fun h => lt_of_lt_of_le (llow x h) hN₁) And.right
    have y2 : y < N₂ := hy.elim (fun h => lt_of_lt_of_le (vlow y h) hN₂) And.right
    have := inj y2 (lt_of_lt_of_le x1 hN₂) e
    subst this
    rcases hy with hy | hy
    · exact List.mem_map_of_mem hy
    · omega

theorem Does.mono {M : List Move} {m n m' n' : ℕ} {T T'} (h : Does M m n T) (hm : m = m')
    (hn : n = n') (imp : ∀ {p} (g : Layout p) l r U, T g l r U → T' g l r U) :
    Does M m' n' T' := by
  subst hm hn
  intro N pre l post len nd low
  obtain ⟨N', r, h1, h2, h3, h4, h5, h6, h7, tr⟩ := h N pre l post len nd low
  exact ⟨N', r, h1, h2, h3, h4, h5, h6, h7, fun p g σ inj al => imp _ _ _ _ (tr p g σ inj al)⟩

/-- The moves of a disk, forwards and backwards, give a layout of the disk. -/
theorem disk_does {m n : ℕ} (d : Disk m n) :
    Does (mv d) m n (fun g l r U => Fits g d l r U) ∧
      Does (reversed (mv d)) n m (fun g l r U => Fits g d r l U) := by
  -- the two pieces of a surrounding disk
  have around : ∀ {p m : ℕ} {g : Layout p} {d : Disk m 2} {e : Disk 4 2} {i j v w : List ℕ}
      {W W' U : SetV} {r : List ℕ}, i.length = 1 → j.length = 1 → Fits g d v w W →
      Fits g e (i ++ w ++ j) r W' → (∀ x, W x → x ∉ i ∧ x ∉ j) →
      (∀ x, W x → W' x → x ∈ i ++ w ++ j) → (∀ x, W x → U x) → (∀ x, W' x → U x) →
      Side g U (1 + m + 1) (i ++ v ++ j) → Side g U 2 r →
      Fits g (.surround d e) (i ++ v ++ j) r U := by
    intro p m g d e i j v w W W' U r hi hj f1 f2 sep meet s1 s2 hl hr
    obtain ⟨A, rfl⟩ := List.length_eq_one_iff.mp hi
    obtain ⟨B, rfl⟩ := List.length_eq_one_iff.mp hj
    obtain ⟨a, b, rfl⟩ := Upward.two f1.sides.2.len
    rw [Fits]
    refine ⟨⟨hl.len.trans (by omega), hl.path, hl.mem⟩, hr, A, a, b, B, v, W, W', by simp,
      Upward.diskEnds f2, f1, f2, s1, s2, ?_⟩
    intro x h1 h2
    have := meet x h1 h2
    have := sep x h1
    simp at *
    tauto
  induction d with
  | face i j =>
    refine ⟨(does_face i j).mono rfl rfl fun g l r U h => ?_,
      (does_face j i).mono rfl rfl fun g l r U h => ?_⟩
    · rw [Fits]; exact h
    · rw [Fits]
      obtain ⟨h1, h2, a, b, I, J, h3, h4⟩ := h
      exact ⟨h2, h1, a, b, J, I, h4, h3⟩
  | pad a d b ih =>
    refine ⟨(ih.1.pad a b).mono rfl rfl fun g l r U h => ?_, ?_⟩
    · rw [Fits]
      obtain ⟨h1, h2, i, j, v, w, W, h3, h4, h5, h6, t, s, -⟩ := h
      exact ⟨h1, h2, i, j, v, w, h3, h4, h5, h6, t.more s⟩
    · rw [mv, reversed_shift]
      refine (ih.2.pad a b).mono rfl rfl fun g l r U h => ?_
      rw [Fits]
      obtain ⟨h1, h2, i, j, v, w, W, h3, h4, h5, h6, t, s, -⟩ := h
      exact ⟨h2, h1, i, j, w, v, h3, h4, h6, h5, t.more s⟩
  | glue d e ih jh =>
    refine ⟨(ih.1.append jh.1).mono rfl rfl fun g l r U h => ?_, ?_⟩
    · rw [Fits]
      obtain ⟨h1, h2, v, W, W', t1, t2, s1, s2, -⟩ := h
      exact ⟨h1, h2, v, t1.more s1, t2.more s2⟩
    · rw [mv, reversed_append]
      refine (jh.2.append ih.2).mono rfl rfl fun g l r U h => ?_
      rw [Fits]
      obtain ⟨h1, h2, v, W, W', t1, t2, s1, s2, -⟩ := h
      exact ⟨h2, h1, v, t2.more s2, t1.more s1⟩
  | flip d ih =>
    refine ⟨ih.2.mono rfl rfl fun g l r U h => ?_, ?_⟩
    · rw [Fits]; exact ⟨h.sides.2, h.sides.1, h⟩
    · rw [mv, reversed_reversed]
      refine ih.1.mono rfl rfl fun g l r U h => ?_
      rw [Fits]; exact ⟨h.sides.2, h.sides.1, h⟩
  | @surround m d e ih jh =>
    refine ⟨((ih.1.pad 1 1).append jh.1).mono (by omega) rfl fun g l r U h => ?_, ?_⟩
    · obtain ⟨h1, h2, v, W, W', ⟨-, -, i, j, v', w, W'', hi, hj, rfl, rfl, t1, s, sep⟩, t2,
        s1, s2, meet⟩ := h
      exact around hi hj t1 t2 sep (fun x h => meet x (s x h)) (fun x h => s1 x (s x h)) s2 h1 h2
    · rw [mv, reversed_append, reversed_shift]
      refine (jh.2.append (ih.2.pad 1 1)).mono rfl (by omega) fun g l r U h => ?_
      obtain ⟨h1, h2, v, W', W, t2, ⟨-, -, i, j, w, v', W'', hi, hj, rfl, rfl, t1, s, sep⟩,
        s2, s1, meet⟩ := h
      exact around hi hj t1 t2 sep (fun x h h' => meet x h' (s x h)) (fun x h => s1 x (s x h))
        s2 h2 h1

/-! ### The gadget and the nesting -/

variable {p k n : ℕ} {g : Layout p}

/-- The gadget as a disk, step by step as in `gadget (n + 2)`. -/
def gadgetDisk (d : Disk (n + n + 4) 2) : Disk 4 2 :=
  splice (.pad 1 (.face 0 2) 1)
  (splice (.pad 2 (.flip d) 2)
  (splice (.pad (n + 3) (.face 0 3) (n + 3))
  (splice (.pad 0 (.face 0 (n + 2)) (2 * n + 9))
  (splice (.pad (2 * n + 6) (.face 0 (n + 2)) (n + 5))
  (splice (.pad (3 * n + 9) (.face 0 (n + 2)) (n + 4))
  (splice (.pad (5 * n + 15) (.face 0 (n + 2)) 0)
  (splice (.pad (n + 2) (.face (n + 3) 0) (4 * n + 12))
  (splice (.pad (n + 2) (.face 1 0) (4 * n + 11))
  (splice (.pad (3 * n + 8) (.face (n + 3) 0) (n + 2))
  (splice (.pad (3 * n + 7) (.face 1 0) (n + 2))
  (splice (.pad 1 d (2 * n + 6))
  (splice (.pad 4 d 1)
  (splice (.pad 0 (.face 2 0) 3)
  (splice (.pad 1 (.face 2 0) 0) (.face 1 0)))))))))))))))

theorem mv_splice {m n k h : ℕ} (d : Disk m n) (e : Disk k h) (he : n = k) :
    mv (splice d e he) = mv d ++ mv e := by
  subst he; rfl

theorem mv_gadgetDisk (d : Disk (n + n + 4) 2) :
    mv (gadgetDisk d) = gadget (n + 2) (mv d) := by
  simp only [gadgetDisk, mv_splice, mv, gadget, shift, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
  simp only [List.cons.injEq, Prod.mk.injEq, List.append_cancel_left_eq, and_true, true_and]
  omega

/-- What a layout of the gadget contains. The proof goes through the steps in the paper. -/
theorem gadgetSpec {d : Disk (n + n + 4) 2} (h : Bundle p k n d) {A a b B : ℕ} {r : List ℕ}
    {U : SetV} (f : Fits g (gadgetDisk d) [A, a, b, B] r U) :
    ∃ q : Sector g k, q.A = A ∧ q.a = a ∧ q.b = b ∧ q.B = B ∧ Upward.InU U q := by
  unfold gadgetDisk at f
  obtain ⟨_, f1, f⟩ := f.cut
  obtain ⟨_, f2, f⟩ := f.cut
  obtain ⟨_, f3, f⟩ := f.cut
  obtain ⟨_, f4, f⟩ := f.cut
  obtain ⟨_, f5, f⟩ := f.cut
  obtain ⟨_, f6, f⟩ := f.cut
  obtain ⟨_, f7, f⟩ := f.cut
  obtain ⟨_, f8, f⟩ := f.cut
  obtain ⟨_, f9, f⟩ := f.cut
  obtain ⟨_, f10, f⟩ := f.cut
  obtain ⟨_, f11, f⟩ := f.cut
  obtain ⟨_, f12, f⟩ := f.cut
  obtain ⟨_, f13, f⟩ := f.cut
  obtain ⟨_, f14, f⟩ := f.cut
  obtain ⟨_, f15, _⟩ := f.cut
  -- step 1
  obtain ⟨pair, hlen, rfl⟩ := f1.insert [A] a b [B] rfl rfl rfl
  obtain ⟨L, Y, rfl⟩ := Upward.two hlen
  obtain ⟨l, rfl, hf⟩ := f2.unpad [A, a] [L, Y] [b, B] rfl rfl rfl
  rw [Fits] at hf
  obtain ⟨L', Y', s, y, ls, ys, rfl, hl, hy, he, middle⟩ := h g _ _ _ hf.2.2
  simp at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨xs, hxs, rfl⟩ := f3.insert (A :: a :: L :: ls) s y (ys ++ [Y, b, B])
    (by simp) (by simp [hl]) (by simp [hy])
  obtain ⟨u, x, v, rfl⟩ : ∃ u x v, xs = [u, x, v] := by
    match xs with
    | [u, x, v] => exact ⟨u, x, v, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hxs
  -- step 2
  obtain ⟨ds, eds, rfl⟩ := f4.insert [] A a (L :: ls ++ [s, u, x, v, y] ++ ys ++ [Y, b, B])
    (by simp) rfl (by simp [hl, hy]; omega)
  obtain ⟨D, t, ds, rfl, hds⟩ := Upward.split2 eds
  obtain ⟨ws, ews, rfl⟩ := f5.insert (A :: D :: ds ++ [t, a, L] ++ ls ++ [s]) u x
    (v :: y :: ys ++ [Y, b, B]) (by simp) (by simp [hl, hds]; omega) (by simp [hy])
  obtain ⟨W, w, ws, rfl, hws⟩ := Upward.split2 ews
  obtain ⟨zs, ezs, rfl⟩ := f6.insert (A :: D :: ds ++ [t, a, L] ++ ls ++ [s, u, W] ++ ws ++ [w])
    x v (y :: ys ++ [Y, b, B]) (by simp) (by simp [hl, hds, hws]; omega) (by simp [hy])
  obtain ⟨Z, z, zs, rfl, hzs⟩ := Upward.split2 ezs
  obtain ⟨hs, ehs, rfl⟩ := f7.insert (A :: D :: ds ++ [t, a, L] ++ ls ++ [s, u, W] ++ ws ++
      [w, x, Z] ++ zs ++ [z, v, y] ++ ys ++ [Y]) b B [] (by simp)
    (by simp [hl, hds, hws, hzs, hy]; omega) rfl
  obtain ⟨h₁, H, hs, rfl, hhs⟩ := Upward.split2 ehs
  -- step 3
  obtain ⟨rfl, tu⟩ := f8.reduce (A :: D :: ds) t (a :: L :: ls ++ [s]) u
    (W :: ws ++ [w, x, Z] ++ zs ++ [z, v, y] ++ ys ++ [Y, b, h₁] ++ hs ++ [H, B])
    (by simp) (by simp [hds]) (by simp [hws, hzs, hy, hhs]; omega)
  obtain ⟨rfl, -⟩ := f9.reduce (A :: D :: ds) t [u] W
    (ws ++ [w, x, Z] ++ zs ++ [z, v, y] ++ ys ++ [Y, b, h₁] ++ hs ++ [H, B])
    (by simp) (by simp [hds]) (by simp [hws, hzs, hy, hhs]; omega)
  obtain ⟨rfl, vh⟩ := f10.reduce (A :: D :: ds ++ [t, W] ++ ws ++ [w, x, Z] ++ zs ++ [z]) v
    (y :: ys ++ [Y, b]) h₁ (hs ++ [H, B])
    (by simp) (by simp [hds, hws, hzs]; omega) (by simp [hhs])
  obtain ⟨rfl, -⟩ := f11.reduce (A :: D :: ds ++ [t, W] ++ ws ++ [w, x, Z] ++ zs) z [v] h₁
    (hs ++ [H, B]) (by simp) (by simp [hds, hws, hzs]; omega) (by simp [hhs])
  -- step 4
  obtain ⟨e₁, rfl, i12⟩ := f12.unpad [A] (D :: ds ++ [t, W] ++ ws ++ [w])
    (x :: Z :: zs ++ [z, h₁] ++ hs ++ [H, B]) (by simp) rfl (by simp [hzs, hhs]; omega)
  obtain ⟨rfl, left⟩ := h.use i12 D t W w ds ws rfl hds
  obtain ⟨e₂, rfl, i13⟩ := f13.unpad [A, D, w, x] (Z :: zs ++ [z, h₁] ++ hs ++ [H]) [B]
    (by simp) rfl rfl
  obtain ⟨rfl, right⟩ := h.use i13 Z z h₁ H zs hs rfl hzs
  obtain ⟨rfl, ax⟩ := f14.reduce [] A [D, w] x [Z, H, B] rfl rfl rfl
  obtain ⟨rfl, xb⟩ := f15.reduce [A] x [Z, H] B [] rfl rfl rfl
  -- the order of the path (1)
  have c := f7.sides.2.path
  simp only [List.cons_append, List.append_assoc, List.nil_append] at c
  have g1 := g.up c.1
  have g2 := Upward.pathGap (xs := ds) c.2
  have g3 := g.up g2.2.1
  have g4 := g.up g2.2.2.1
  have g5 := Upward.pathGap (xs := ls) g2.2.2.2
  have g6 := g.up g5.2.1
  have g7 := g.up g5.2.2.1
  have g8 := Upward.pathGap (xs := ws) g5.2.2.2
  have g9 := g.up g8.2.1
  have g10 := g.up g8.2.2.1
  have g11 := Upward.pathGap (xs := zs) g8.2.2.2
  have g12 := g.up g11.2.1
  have g13 := g.up g11.2.2.1
  have g14 := Upward.pathGap (xs := ys) g11.2.2.2
  have g15 := g.up g14.2.1
  have g16 := g.up g14.2.2.1
  have g17 := Upward.pathGap (xs := hs) g14.2.2.2
  have g18 := g.up g17.2.1
  -- the arcs `u → x → v`
  have c3 := f3.sides.2.path
  simp only [List.cons_append, List.append_assoc, List.nil_append] at c3
  have c3 := (Upward.pathGap (xs := ls) c3.2.2).2.2
  exact ⟨⟨A, D, t, a, L, s, u, W, w, x, Z, z, v, y, Y, b, h₁, H, B,
    ⟨g1, g2.1, g3, g4, g5.1, g6, g7, g8.1, g9, g10, g11.1, g12, g13, g14.1, g15, g16, g17.1,
      g18⟩, ax, xb, tu, c3.1, c3.2.1, vh, f1.sides.1.path.2.1, left, middle, right⟩,
    rfl, rfl, rfl, rfl, f3.sides.2.mem u (by simp), f3.sides.2.mem x (by simp),
    f3.sides.2.mem v (by simp)⟩

/-- `m` nested copies of the disk `e`, the innermost first. -/
def nestDisk (e : Disk 4 2) : (m : ℕ) → Disk (m * 2 + m * 2 + 4) 2
  | 0 => .face 2 0
  | m + 1 => cast (congrArg (Disk · 2) (by omega))
      (Disk.surround (.surround (nestDisk e m) (.face 2 0)) e)

theorem mv_cast {m m' : ℕ} (d : Disk m 2) (h : m = m') :
    mv (cast (congrArg (Disk · 2) h) d) = mv d := by
  subst h; rfl

theorem fits_cast {m m' : ℕ} {d : Disk m 2} (h : m = m') {l r : List ℕ} {U : SetV}
    (f : Fits g (cast (congrArg (Disk · 2) h) d) l r U) : Fits g d l r U := by
  subst h; exact f

theorem mv_nestDisk (e : Disk 4 2) (m : ℕ) :
    mv (nestDisk e m) = (2 * m, 2, 0) ::
      (List.range m).reverse.flatMap fun i => (2 * i + 1, 2, 0) :: shift (2 * i) (mv e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [nestDisk, mv_cast _ (by omega), mv, mv, ih, shift_append, shift_shift,
      List.range_succ_eq_map]
    simp only [mv, shift, List.map_cons, List.map_nil, List.map_flatMap, List.reverse_cons,
      List.flatMap_append, List.map_reverse.symm, List.flatMap_map, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.append_assoc, List.map_map]
    simp [Function.comp_def, Nat.mul_add, Nat.add_comm, Nat.add_left_comm]

/-- The nested gadgets in a layout, the outermost first. -/
theorem nestSpec {e : Disk 4 2} (spec : ∀ {A a b B : ℕ} {r : List ℕ} {U : SetV},
      Fits g e [A, a, b, B] r U →
        ∃ q : Sector g k, q.A = A ∧ q.a = a ∧ q.b = b ∧ q.B = B ∧ Upward.InU U q)
    {m : ℕ} {l r : List ℕ} {U : SetV} (f : Fits g (nestDisk e m) l r U) :
    ∃ A B S H, ∃ ts hs : List ℕ, l = A :: ts ++ [S, H] ++ hs ++ [B] ∧
      ts.length = m * 2 ∧ hs.length = m * 2 ∧ r = [A, B] ∧ S < H ∧
      ∃ qs : List (Sector g k), qs.length = m ∧ qs.Pairwise Upward.Outer ∧
        ∀ q ∈ qs, Upward.Inside A S H B q ∧ Upward.InU U q := by
  induction m generalizing l r U with
  | zero =>
    rw [nestDisk, Fits] at f
    obtain ⟨hl, hr, A, B, i, j, rfl, rfl⟩ := f
    obtain ⟨S, H, rfl⟩ := Upward.two (xs := i) (by have := hl.len; simp at this; omega)
    have : j = [] := by have := hr.len; simp at this; simpa using this
    subst j
    exact ⟨A, B, S, H, [], [], rfl, rfl, rfl, rfl, g.up hl.path.2.1, [], rfl, .nil, by simp⟩
  | succ m ih =>
    have fo := fits_cast (by omega) f
    rw [Fits] at fo
    obtain ⟨_, _, A, a, b, B, mid, V, W, rfl, rfl, fi, fs, hv, hw, sep⟩ := fo
    obtain ⟨q, rfl, rfl, rfl, rfl, mem⟩ := spec fs
    rw [Fits] at fi
    obtain ⟨_, _, A, C, D, B, inner, V', W', rfl, he, fn, fb, hv', _, _⟩ := fi
    simp at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨C', D', S, H, ts, hs, rfl, ht, hh, he, sh, qs, hq, pair, inside⟩ := ih fn
    simp at he
    obtain ⟨rfl, rfl⟩ := he
    have aa := g.up fb.sides.1.path.1
    have bb := g.up fb.sides.1.path.2.2.1
    have cc := fn.sides.1.path
    simp only [List.cons_append, List.append_assoc, List.nil_append] at cc
    have cs := Upward.pathGap (xs := ts) cc
    have hd := Upward.pathGap (xs := hs) cs.2.2
    obtain ⟨_, _, _, _, _, _, _, _⟩ := q.basic
    refine ⟨q.A, q.B, S, H, q.a :: C :: ts, hs ++ [D, q.b], by simp, by simp [ht]; omega,
      by simp [hh]; omega, rfl, sh, q :: qs, by simp [hq],
      List.pairwise_cons.mpr ⟨?_, pair⟩, ?_⟩
    · intro t mt
      obtain ⟨⟨_, _, _, _⟩, tu, tx, tv⟩ := inside t mt
      obtain ⟨qu, qx, qv⟩ := mem
      have dis : ∀ x y, W x → V' y → q.a < x → x < q.b → x ≠ y := by
        rintro x _ wx vy _ _ rfl
        have := sep x (hv' x vy) wx
        omega
      exact ⟨by omega, by omega, dis _ _ qu tu (by omega) (by omega),
        dis _ _ qx tx (by omega) (by omega), dis _ _ qv tv (by omega) (by omega)⟩
    · intro t mt
      rcases List.mem_cons.mp mt with rfl | mt
      · obtain ⟨mu, mx, mv⟩ := mem
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, hw _ mu, hw _ mx, hw _ mv⟩
      · obtain ⟨⟨_, _, _, _⟩, tu, tx, tv⟩ := inside t mt
        exact ⟨⟨by omega, by omega, by omega, by omega⟩,
          hv _ (hv' _ tu), hv _ (hv' _ tx), hv _ (hv' _ tv)⟩

theorem palette_length (p : ℕ) : (Upward.palette p).length = p ^ 6 := by
  have prod : ∀ {α β : Type} (s : List α) (t : List β),
      (Upward.crossProd s t).length = s.length * t.length := by
    intro α β s t
    induction s with
    | nil => simp [Upward.crossProd]
    | cons a s ih =>
      simp only [Upward.crossProd, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons] at ih ⊢
      rw [ih]; ring
  simp only [Upward.palette, prod, List.length_finRange]
  ring

/-- The sweep of `D k` comes from a disk whose layouts use more than `k` pages. -/
theorem level (p k : ℕ) : ∃ (n : ℕ) (d : Disk (n + n + 4) 2),
    half p k = n + 2 ∧ mv d = moves p k ∧ Bundle p k n d := by
  induction k with
  | zero =>
    refine ⟨0, .face 2 0, rfl, rfl, ?_⟩
    intro g l r U f
    rw [Fits] at f
    obtain ⟨hl, hr, a, b, i, j, rfl, rfl⟩ := f
    obtain ⟨s, t, rfl⟩ := Upward.two (xs := i) (by have := hl.len; simp at this; omega)
    have : j = [] := by have := hr.len; simp at this; simpa using this
    subst j
    have c := hl.path
    refine ⟨a, b, s, t, [], [], rfl, rfl, rfl, rfl, [g.page a b], by simp, by simp, ?_⟩
    intro c' hc
    simp only [List.mem_singleton] at hc
    exact ⟨a, b, le_rfl, (g.up c.1).le, (g.up c.2.2.1).le, le_rfl, hr.path.1, hc.symm⟩
  | succ k ih =>
    obtain ⟨n, d, hn, hd, bundle⟩ := ih
    refine ⟨gadgets p * 2, nestDisk (gadgetDisk d) (gadgets p), by simp [half]; omega, ?_, ?_⟩
    · rw [mv_nestDisk, mv_gadgetDisk, moves, hn, hd]
    · intro g l r U f
      obtain ⟨A, B, S, H, ts, hs, hl, ht, hh, hr, sh, qs, hq, pair, inside⟩ :=
        nestSpec (fun f => gadgetSpec bundle f) f
      refine ⟨A, B, S, H, ts, hs, hl, ht, hh, hr, ?_⟩
      obtain ⟨ys, sub, len, c, all⟩ := Upward.monoSub Upward.record 3 (Upward.palette p) qs
        (fun q _ => Upward.covers q) (by rw [hq, palette_length, gadgets]; omega)
      match ys with
      | q₁ :: q₂ :: q₃ :: q₄ :: qs' =>
        exact Upward.four sh (pair.sublist sub) (fun q hq => (inside q (sub.subset hq)).1)
          (fun q hq => (all q hq).trans (all q₄ (by simp)).symm)
      | [] | [_] | [_, _] | [_, _, _] => simp at len

/-! ### From book embeddings to layouts -/

/-- A book embedding gives a layout of the positions on the spine. -/
theorem layout_of_book {G : Digraph V} (B : UpwardBook G p) (p0 : Nonempty (Fin p)) :
    ∃ g : Layout p, (∀ u v, G.Adj u v → g.E (B.position u) (B.position v)) ∧
      ∀ s t, g.E s t → ∃ u v, ∃ h : G.Adj u v,
        B.position u = s ∧ B.position v = t ∧ g.page s t = B.page u v h := by
  classical
  refine ⟨{
    E := fun s t => ∃ u v, ∃ _ : G.Adj u v, B.position u = s ∧ B.position v = t
    page := fun s t =>
      if h : ∃ u v, ∃ _ : G.Adj u v, B.position u = s ∧ B.position v = t then
        B.page h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
      else p0.some
    up := by rintro _ _ ⟨u, v, h, rfl, rfl⟩; exact B.forward u v h
    legal := ?_ }, fun u v h => ⟨u, v, h, rfl, rfl⟩, ?_⟩
  · intro a b c d h1 h2 ab bc cd
    rw [dite_eq_left h1, dite_eq_left h2]
    obtain ⟨e1, e2⟩ := h1.choose_spec.choose_spec.choose_spec
    obtain ⟨e3, e4⟩ := h2.choose_spec.choose_spec.choose_spec
    apply B.noncrossing
    · rw [e1, e3]; exact ab
    · rw [e3, e2]; exact bc
    · rw [e2, e4]; exact cd
  · intro s t h
    obtain ⟨e1, e2⟩ := h.choose_spec.choose_spec.choose_spec
    exact ⟨_, _, h.choose_spec.choose_spec.choose, e1, e2, dite_eq_left h⟩

theorem chain_of {l : List ℕ} {σ : ℕ → ℕ}
    (h : ∀ A B u v, l = A ++ u :: v :: B → g.E (σ u) (σ v)) : Chain g (l.map σ) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      exact ⟨h [] l a b rfl, ih fun A B u v e => h (a :: A) B u v (by simp [e])⟩

/-- Every vertex used so far occurs in one of the paths. -/
theorem occurs (M : List Move) (s : ℕ × List ℕ) (h : ∀ a < s.1, a ∈ s.2) :
    ∀ a < (M.foldl replace s).1, ∃ i ≤ M.length, a ∈ ((M.take i).foldl replace s).2 := by
  suffices ∀ s : ℕ × List ℕ, ∀ a < (M.foldl replace s).1, a < s.1 ∨
      ∃ i ≤ M.length, a ∈ ((M.take i).foldl replace s).2 from fun a ha =>
    (this s a ha).elim (fun h' => ⟨0, Nat.zero_le _, by simpa using h a h'⟩) id
  clear h s
  induction M with
  | nil => intro s a ha; exact .inl ha
  | cons e M ih =>
    intro s a ha
    rcases ih (replace s e) a ha with h | ⟨i, hi, h⟩
    · rcases lt_or_ge a s.1 with lt | ge
      · exact .inl lt
      · refine .inr ⟨1, by simp, ?_⟩
        simp only [replace] at h
        simp [replace, List.mem_range'_1]
        exact .inr (.inl ⟨ge, h⟩)
    · exact .inr ⟨i + 1, by simpa using hi, by simpa using h⟩

/-- Legal moves with new vertices form a sweep. -/
theorem sweep_of_legal (M : List Move) (s : ℕ × List ℕ) (nd : s.2.Nodup) (low : ∀ x ∈ s.2, x < s.1)
    (legal : Legal M s) : IsSweep M.length fun i => ((M.take i).foldl replace s).2 := by
  refine ⟨nd, ?_⟩
  -- all vertices up to a given path are smaller than the counter
  have low' : ∀ i, (∀ x ∈ ((M.take i).foldl replace s).2, x < ((M.take i).foldl replace s).1) ∧
      ∀ j ≤ i, ((M.take j).foldl replace s).1 ≤ ((M.take i).foldl replace s).1 := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using low, fun j hj => by rw [Nat.le_zero.mp hj]⟩
    | succ i ih =>
      rcases lt_or_ge i M.length with hi | hi
      · have e : (M.take (i + 1)).foldl replace s =
            replace ((M.take i).foldl replace s) M[i] := by
          rw [List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl
        have grow : ((M.take i).foldl replace s).1 ≤ ((M.take (i + 1)).foldl replace s).1 := by
          rw [e]; simp [replace]
        refine ⟨?_, fun j hj => ?_⟩
        · intro x hx
          rw [e] at hx ⊢
          simp only [replace, List.mem_append, List.mem_range'_1] at hx ⊢
          rcases hx with (hx | hx) | hx
          · have := ih.1 x (List.mem_of_mem_take hx); omega
          · omega
          · have := ih.1 x (List.mem_of_mem_drop hx); omega
        · rcases Nat.lt_or_ge j (i + 1) with h | h
          · exact (ih.2 j (by omega)).trans grow
          · rw [show j = i + 1 by omega]
      · have e : M.take (i + 1) = M.take i := by
          rw [List.take_of_length_le hi, List.take_of_length_le (by omega)]
        rw [e]
        refine ⟨ih.1, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j (i + 1) with h | h
        · exact ih.2 j (by omega)
        · rw [show j = i + 1 by omega, e]
  have at' : ∀ (M : List Move) (s : ℕ × List ℕ), Legal M s → ∀ i (hi : i < M.length),
      M[i].1 + 1 + M[i].2.1 < ((M.take i).foldl replace s).2.length := by
    intro M
    induction M with
    | nil => intro s _ i hi; simp at hi
    | cons e M ih =>
      intro s l i hi
      cases i with
      | zero => exact l.1
      | succ i => simpa using ih _ l.2 i (by simpa using hi)
  intro i hi
  have hlen := at' M s legal i hi
  have e : (M.take (i + 1)).foldl replace s =
      replace ((M.take i).foldl replace s) M[i] := by
    rw [List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl
  simp only [e]
  generalize hs : (M.take i).foldl replace s = t at hlen
  obtain ⟨N, l⟩ := t
  obtain ⟨⟨c, a, b⟩, hm⟩ : ∃ m, M[i] = m := ⟨_, rfl⟩
  rw [hm] at hlen ⊢
  simp only [replace] at hlen ⊢
  have h1 : l[c] :: l.drop (c + 1) = l.drop c := List.getElem_cons_drop (by omega)
  have h2 : (l.drop (c + 1)).take a ++ l.drop (c + 1 + a) = l.drop (c + 1) := by
    rw [show l.drop (c + 1 + a) = (l.drop (c + 1)).drop a from List.drop_drop.symm,
      List.take_append_drop]
  have h3 : l[c + 1 + a] :: l.drop (c + 1 + a + 1) = l.drop (c + 1 + a) :=
    List.getElem_cons_drop hlen
  refine ⟨l.take c, (l.drop (c + 1)).take a, List.range' N b, l.drop (c + 1 + a + 1), l[c],
    l[c + 1 + a], ?_, ?_, List.nodup_range', ?_⟩
  · rw [h3, h2, h1, List.take_append_drop]
  · rw [h3, List.take_succ_eq_append_getElem (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · intro v hv j hj hv'
    have h1 := (low' j).1 v hv'
    have h2 := (low' i).2 j hj
    rw [hs] at h2
    rw [List.mem_range'_1] at hv
    simp only at h2
    omega

/-! ## Proposition 4 -/

/-- The paths of the construction form a sweep. -/
theorem isSweep_path (p k : ℕ) : IsSweep (moves p k).length (path p k) := by
  obtain ⟨n, d, hn, hd, -⟩ := level p k
  obtain ⟨N', r, -, -, -, -, -, -, legal, -⟩ := (disk_does d).1 (2 * half p k) []
    (List.range (2 * half p k)) [] (by simp [hn]; omega) (by simpa using List.nodup_range)
    (by simp)
  refine sweep_of_legal (moves p k) (2 * half p k, List.range (2 * half p k)) List.nodup_range
    (by simp) ?_
  simpa [hd, shift_zero] using legal

/-- Every `D k` is upward planar. -/
theorem D_upwardPlanar (p k : ℕ) : UpwardPlanar (D p k) :=
  sweepDigraph_upwardPlanar (isSweep_path p k)

/-- Proposition 4 of the paper. In every book embedding of `D k` with `p` pages, the arcs with
tail between the first and the last vertex of the lower half of the long path and head
between the first and the last vertex of the upper half occupy at least `k + 1` pages. -/
theorem D_pages (p k : ℕ) (B : UpwardBook (D p k) p) :
    k + 1 ≤ {c : Fin p | ∃ u v, ∃ h : (D p k).Adj u v, B.page u v h = c ∧
      B.position (lowerFirst p k) ≤ B.position u ∧
      B.position u ≤ B.position (lowerLast p k) ∧
      B.position (upperFirst p k) ≤ B.position v ∧
      B.position v ≤ B.position (upperLast p k)}.ncard := by
  simp only [lowerFirst, lowerLast, upperFirst, upperLast]
  classical
  have two := two_le_half p k
  obtain ⟨n, d, hn, hd, bundle⟩ := level p k
  have arc : (D p k).Adj (longPath p k 0 (by omega)) (longPath p k 1 (by omega)) := by
    refine ⟨0, Nat.zero_le _, [], (List.range (2 * half p k)).drop 2, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, 2 * half p k = m + 2 := ⟨2 * half p k - 2, by omega⟩
    simp [path, longPath, hm, List.range_succ_eq_map]
  obtain ⟨g, fwd, back⟩ := layout_of_book B ⟨B.page _ _ arc⟩
  obtain ⟨N', r, run, -, -, -, -, low, -, tr⟩ := (disk_does d).1 (2 * half p k) []
    (List.range (2 * half p k)) [] (by simp [hn]; omega) (by simpa using List.nodup_range)
    (by simp)
  simp only [List.length_nil, shift_zero, List.nil_append, List.append_nil, hd] at run tr
  have occ := occurs (moves p k) (2 * half p k, List.range (2 * half p k)) (by simp)
  rw [run] at occ
  let σ : ℕ → ℕ := fun a =>
    if h : ∃ i ≤ (moves p k).length, a ∈ path p k i then B.position ⟨a, h⟩ else 0
  have hσ : ∀ v : {v : ℕ // ∃ i ≤ (moves p k).length, v ∈ path p k i},
      σ v.1 = B.position v := fun v => dite_eq_left v.2
  have inj : Set.InjOn σ {a | a < N'} := by
    intro a ha b hb e
    have e' := (hσ ⟨a, occ a ha⟩).symm.trans (e.trans (hσ ⟨b, occ b hb⟩))
    exact congrArg Subtype.val (B.position_injective e')
  obtain ⟨A, T, S, H, ts, hs, hl, ht, hh, -, colors, nodup, many, real⟩ :=
    bundle g _ _ _ (tr p g σ inj (along_of fun i hi => chain_of fun A B' u v e => by
      have hu : u ∈ path p k i := by rw [show path p k i = _ from e]; simp
      have hv : v ∈ path p k i := by rw [show path p k i = _ from e]; simp
      have := fwd ⟨u, i, hi, hu⟩ ⟨v, i, hi, hv⟩ ⟨i, hi, A, B', e⟩
      rwa [← hσ, ← hσ] at this))
  have at' : ∀ a (h : a < 2 * half p k),
      (A :: ts ++ [S, H] ++ hs ++ [T])[a]? = some (B.position (longPath p k a h)) := by
    intro a h
    rw [← hl, ← hσ]
    simp [h, longPath]
  have eA : A = B.position (longPath p k 0 (by omega)) := by simpa using at' 0 (by omega)
  have eS : S = B.position (longPath p k (half p k - 1) (by omega)) := by
    have := at' (half p k - 1) (by omega)
    simpa [List.getElem?_append, ht, hh, hn] using this
  have eH : H = B.position (longPath p k (half p k) (by omega)) := by
    have := at' (half p k) (by omega)
    simpa [List.getElem?_append, ht, hh, hn] using this
  have eT : T = B.position (longPath p k (2 * half p k - 1) (by omega)) := by
    have := at' (2 * half p k - 1) (by omega)
    simpa [List.getElem?_append, ht, hh, hn, show 2 * (n + 2) - 1 = n + n + 3 by omega,
      show ¬ n + n + 2 < n by omega, show n + n + 2 - n = n + 2 by omega] using this
  have sub : (colors.toFinset : Set (Fin p)) ⊆ {c : Fin p | ∃ u v, ∃ h : (D p k).Adj u v,
      B.page u v h = c ∧ B.position (longPath p k 0 (by omega)) ≤ B.position u ∧
      B.position u ≤ B.position (longPath p k (half p k - 1) (by omega)) ∧
      B.position (longPath p k (half p k) (by omega)) ≤ B.position v ∧
      B.position v ≤ B.position (longPath p k (2 * half p k - 1) (by omega))} := by
    intro c hc
    obtain ⟨a, b, h1, h2, h3, h4, e, pg⟩ := real c (by simpa using hc)
    obtain ⟨u, v, h, rfl, rfl, eq⟩ := back a b e
    exact ⟨u, v, h, eq.symm.trans pg, eA ▸ h1, eS ▸ h2, eH ▸ h3, eT ▸ h4⟩
  have := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nodup] at this
  omega

/-- The case `k = p`: the digraph `D p` has no book embedding with `p` pages. -/
theorem D_no_book (p : ℕ) : IsEmpty (UpwardBook (D p p) p) := by
  refine ⟨fun B => ?_⟩
  have h := D_pages p p B
  have h' := h.trans (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _))
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h'
  omega

end UpwardBooks
