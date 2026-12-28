import Speed

/-!
The statements of the paper. Each `example` spells out a definition used in them.
Vertices and hyperedges are natural numbers.
-/

namespace Challenge
open Forest Forest.Graph

/-! ## The game

A `Board` is a hypergraph: `live i` says that `i` is a hyperedge and `row i x` that it
contains `x`. When Maker takes `x`, it leaves every hyperedge. When Breaker takes `y`,
every hyperedge containing `y` is discarded. -/

example (b : Board) (x i y : Nat) : (b.take x).row i y ↔ b.row i y ∧ y ≠ x := Iff.rfl
example (b : Board) (y i : Nat) : (b.block y).live i ↔ b.live i ∧ ¬b.row i y := Iff.rfl

/-- Some hyperedge has been completed. -/
example (b : Board) : Done b ↔ ∃ i, b.live i ∧ ∀ x, ¬b.row i x := Iff.rfl

/-- Maker, to move, can complete a hyperedge with at most `k` moves. Both players take
free vertices. -/
example (b : Board) (free : Nat → Prop) (k : Nat) :
    Legal b free (k+1) ↔ Done b ∨ ∃ x, free x ∧
      (Done (b.take x) ∨ ((∃ y, free y ∧ y ≠ x) ∧ ∀ y, free y → y ≠ x →
        Legal ((b.take x).block y) (fun z => free z ∧ z ≠ x ∧ z ≠ y) k)) := Iff.rfl
example (b : Board) (free : Nat → Prop) : Legal b free 0 ↔ Done b := Iff.rfl

/-! ## Theorem 3 -/

/-- The incidence graph joins hyperedge `i` to vertex `x` when `x` is in `i`. -/
example (b : Board) (i x : Nat) : b.inc (.inl i) (.inr x) ↔ b.live i ∧ b.row i x := Iff.rfl

/-- `c` is a set of hyperedges of `b`, each with all its vertices. -/
example (c b : Board) :
    Incl c b ↔ ∀ i, c.live i → b.live i ∧ ∀ y, c.row i y ↔ b.row i y := Iff.rfl

/-- `Witness c k` says that `c` is in the union of the families `F₁, …, F_{k+1}`. One
hyperedge with one vertex is in the first. -/
example (b : Board) (k i x : Nat) (one : ∀ j, b.live j ↔ j = i)
    (single : ∀ y, b.row i y ↔ y = x) : Witness b k := .leaf i x one single

/-- Two vertex-disjoint members, with the new vertex `x` put in one hyperedge of each. -/
example (b c d : Board) (x k : Nat)
    (cover : ∀ i, b.live i ↔ c.live i ∨ d.live i)
    (disjoint : ∀ i, c.live i → d.live i → False)
    (left : Incl c (b.take x)) (right : Incl d (b.take x))
    (apart : ∀ i j y, c.live i → d.live j → c.row i y → d.row j y → False)
    (lt : ∃ i, c.live i ∧ b.row i x ∧ ∀ j, c.live j → b.row j x → j = i)
    (rt : ∃ i, d.live i ∧ b.row i x ∧ ∀ j, d.live j → b.row j x → j = i)
    (hc : Witness c k) (hd : Witness d k) : Witness b (k+1) :=
  .join ⟨cover, disjoint, left, right, apart, lt, rt⟩ hc hd

/-- Theorem 3. -/
theorem speed {b : Board} {free : Nat → Prop}
    (forest : ∀ ⦃x a c path⦄, b.inc x a → b.inc x c → a ≠ c →
      Walk b.inc a path c → (a :: path).Nodup → x ∉ a :: path → False)
    (nonempty : ∀ i, b.live i → ∃ x, b.row i x)
    (available : ∀ i, b.live i → ∀ x, b.row i x → free x) (k : Nat) :
    Legal b free (k+1) ↔ ∃ c, Incl c b ∧ Witness c k :=
  Forest.speed forest nonempty available k

/-! ## Proposition 5

`Piece c i true t` says that `c` is a tight hypergraph whose tree, rooted at hyperedge `i`,
is `t`, and `Built k t` that `t` has edge ranking number at most `k`. -/

example (k : Nat) (t : T) : Built (k+1) t ↔ Built k t ∨
    ∃ x y, Cut t x y ∧ Built k x ∧ Built k y := by
  constructor
  · intro h
    cases h with
    | idle h => exact .inl h
    | join c a b => exact .inr ⟨_, _, c, a, b⟩
  · rintro (h | ⟨_, _, c, a, b⟩)
    · exact .idle h
    · exact .join c a b

/-- Proposition 5. -/
theorem ranking {b : Board} {free : Nat → Prop}
    (forest : ∀ ⦃x a c path⦄, b.inc x a → b.inc x c → a ≠ c →
      Walk b.inc a path c → (a :: path).Nodup → x ∉ a :: path → False)
    (nonempty : ∀ i, b.live i → ∃ x, b.row i x)
    (available : ∀ i, b.live i → ∀ x, b.row i x → free x) (k : Nat) :
    Legal b free (k+1) ↔ ∃ c i t, Incl c b ∧ Piece c i true t ∧ Built k t := by
  rw [speed forest nonempty available]
  constructor
  · rintro ⟨c, l, w⟩
    obtain ⟨i, t, p, h⟩ := orientOK c k w
    exact ⟨c, i, t, l, p, h⟩
  · rintro ⟨c, i, t, l, p, h⟩
    exact ⟨c, l, assembleOK c i t k p h⟩

/-! ## Theorem 4 -/

/-- Staller, moving first, owns the closed neighbourhood of an allowed centre after at most
`moves` of her moves. -/
example (g : Graph) (centres : Nat → Bool) (moves : Nat) :
    g.StallerWins centres moves ↔
      Legal ⟨fun i => i < g.order ∧ centres i = true,
        fun i j => i < g.order ∧ j < g.order ∧ (i = j ∨ g.edge i j = true)⟩
        (· < g.order) moves := Iff.rfl

/-- Theorem 4. In a forest, the centres of one colour suffice. -/
theorem oneColour {g : Graph} (forest : g.Acyclic) {col : Nat → Bool}
    (proper : ∀ ⦃a b⦄, g.Adj a b → col a ≠ col b) (centres : Nat → Bool) (moves : Nat) :
    g.StallerWins centres moves ↔
      ∃ t, g.StallerWins (fun i => centres i && col i == t) moves :=
  Graph.oneColour forest proper centres moves

/-! ## Theorem 1 and the algorithms -/

/-- The algorithm for hypergraphs decides the game. -/
theorem hypergraphAlgorithm {a : Data} {free : Nat → Prop} (simple : a.simple)
    (forest : NoCycle a.board.inc) (nonempty : Positive a.board)
    (available : Available a.board free) (moves : Nat) :
    solve a moves = true ↔ Legal a.board free moves :=
  (checked (col := fun _ => true) available moves).1 simple nonempty
    (acyclic_of_noCycle forest)

/-- The algorithm for closed neighbourhoods in a forest decides the game. -/
theorem forestAlgorithm {g : Graph} (forest : g.Acyclic) :
    ∃ col, g.Proper col ∧ ∀ centres moves,
      treeSolve (g.closedNbhdData centres) col moves = true ↔ g.StallerWins centres moves :=
  graphDecision forest

/-- The graph of a tree `t : T`. A tree is a root `tip`, or `add a b`, which joins the root
of `b` to the root of `a` and keeps the root of `a`. The vertices of `add a b` are those of
`a`, then those of `b`, and the root of each part comes first. -/
example : (TreeGame.graph .tip).order = 1 := rfl
example (a b : T) : (TreeGame.graph (.add a b)).order =
    (TreeGame.graph a).order + (TreeGame.graph b).order := rfl
example (i j : Nat) : (TreeGame.graph .tip).edge i j = false := rfl
example (a b : T) (i j m : Nat) (h : m = (TreeGame.graph a).order) :
    (TreeGame.graph (.add a b)).edge i j =
      ((decide (i < m) && decide (j < m) && (TreeGame.graph a).edge i j) ||
      (decide (m ≤ i) && decide (m ≤ j) && (TreeGame.graph b).edge (i - m) (j - m)) ||
      (i == 0 && j == m) || (i == m && j == 0)) := by
  subst h
  rfl
example (t : T) (k : Nat) :
    TreeGame.wins t k ↔ (TreeGame.graph t).StallerWins (fun _ => true) k := Iff.rfl

/-- Staller, moving first, needs exactly `k` moves. -/
example (t : T) (k : Nat) : TreeGame.speedIs t k ↔
    (TreeGame.graph t).StallerWins (fun _ => true) k ∧
    ∀ i, i < k → ¬(TreeGame.graph t).StallerWins (fun _ => true) i := Iff.rfl

/-- `Kept r u` says that the rooted tree `r` has a set of chosen vertices, containing its root,
for which each child of a chosen vertex has exactly one chosen child. Joining each chosen
vertex to the ones chosen two levels below it gives `u`. -/
example (a b u : T) : Kept (.add a b) u ↔ ∃ x y, u = .add x y ∧ Kept a x ∧ Chosen b y := by
  constructor
  · intro h
    cases h with
    | add p q => exact ⟨_, _, rfl, p, q⟩
  · rintro ⟨_, _, rfl, p, q⟩
    exact .add p q
example (a b y : T) : Chosen (.add a b) y ↔ Kept b y ∨ Chosen a y := by
  constructor
  · intro h
    cases h with
    | here p => exact .inl p
    | later p => exact .inr p
  · rintro (p | p)
    · exact .here p
    · exact .later p

/-- `occurs t j` says that `t`, rooted at some vertex `v`, has a substructure `u` of edge
ranking number exactly `j`. -/
example (t : T) (j : Nat) : occurs t j ↔ ∃ v : Vertex t, ∃ u, Kept (focus id v) u ∧
    Built j u ∧ ∀ i, i < j → ¬Built i u := Iff.rfl

/-- The cited theorem, a hypothesis of the results about trees below. -/
example : BDK35 ↔ ∀ t j, TreeGame.speedIs t (j+1) ↔
    occurs t j ∧ ∀ i, i < j → ¬occurs t i := Iff.rfl

/-- Theorem 1 (i). The faster algorithm for trees. -/
theorem treeAlgorithm (bdk : BDK35) (t : T) (k : Nat) :
    decision t k = true ↔ (TreeGame.graph t).StallerWins (fun _ => true) (k+1) :=
  (treeThreshold bdk t k).trans (valueIff t k)

/-- Theorem 1 (ii). A tree with `n = edges t + 1` vertices costs at most `n²(K+1)²` scanned list
entries, where `K = min k (n-1)`. -/
theorem treeCost (t : T) (k : Nat) :
    scans t k ≤ (edges t+1)*(((min k (edges t)+1)*(min k (edges t)+1))*(edges t+1)) :=
  polynomial t k

/-- A counted program returns its value, the number of its operations and the largest integer
it used. Running one program after another adds the operations. -/
example (α β : Type) (x : Cost α) (f : α → Cost β) :
    (x >>= f) = ⟨(f x.val).val, x.ops + (f x.val).ops, max x.big (f x.val).big⟩ := rfl
/-- An addition, a subtraction and a comparison are one operation each. -/
example (a b : Nat) : Cost.plus a b = ⟨a + b, 1, a + b⟩ := rfl
example (a b : Nat) : Cost.minus a b = ⟨a - b, 1, max a b⟩ := rfl
example (a b : Nat) : Cost.atMost a b = ⟨decide (a ≤ b), 1, max a b⟩ := rfl
/-- Entering a clause of a program is one operation. It covers the bounded number of cells
inspected and built there. -/
example : Cost.step = ⟨(), 1, 0⟩ := rfl

/-- Theorem 1 (iii). On a tree with `n = edges t + 1` vertices, with `K = min k (n-1)`, the
counted program decides whether Staller wins within `k+1` moves. It uses at most
`70 n²(K+1)²` operations on integers up to `2^K * n`, which have `O(K + 1 + log n)` bits. The
second program finds the number of moves she needs, or `none`, with at most `80 n⁵`
operations on integers up to `2^(n-1) * n`, which have `O(n)` bits. -/
theorem treeOperations (bdk : BDK35) (t : T) :
    (∀ k, ((Cost.decide t k).val = true ↔
        (TreeGame.graph t).StallerWins (fun _ => true) (k+1)) ∧
      (Cost.decide t k).ops ≤
        70 * ((edges t+1)*(edges t+1)*((min k (edges t)+1)*(min k (edges t)+1))) ∧
      (Cost.decide t k).big ≤ 2^(min k (edges t)) * (edges t+1)) ∧
    (∀ v, (Cost.speed t).val = some v ↔ TreeGame.speedIs t v) ∧
    (Cost.speed t).ops ≤ 80 * (edges t+1)^5 ∧
    (Cost.speed t).big ≤ 2^(edges t) * (edges t+1) :=
  ⟨fun k => ⟨by rw [Cost.decide_val]; exact treeAlgorithm bdk t k, Cost.decide_ops t k,
    Cost.decide_big t k⟩, Cost.speed_val bdk t, Cost.speed_ops t, Cost.speed_big t⟩

/-- `edges t + 1` is the number of vertices. -/
example (a b : T) : edges .tip = 0 ∧ edges (.add a b) = edges a + edges b + 1 := ⟨rfl, rfl⟩

/-! ## Lemmas 6 and 7 -/

/-- Lemma 6. `Fits k t m` says that `t` has an edge ranking with ranks at most `k` whose
ranks visible from the root are among the binary digits of `m`. -/
theorem attach (k : Nat) (a b : T) (m : Nat) :
    Fits k (.add a b) m ↔ ∃ x y z, Split k m x y ∧ Fits k a x ∧ Fits k b z ∧ z < y :=
  branchOK k a b m

/-- Lemma 7. `Pack k m ds` says that the binary digits of `m`, with fewer than `k` places,
split into disjoint sets whose sums are at least the entries of `ds`. The greedy procedure
decides whether some `m` does this, and `low k ds` is then the least. -/
theorem packing (k : Nat) (ds : List Nat) :
    ((∃ m, Pack k m ds) ↔ greedy k ds = true) ∧
    (greedy k ds = true → Pack k (low k ds) ds ∧ ∀ m, Pack k m ds → low k ds ≤ m) := by
  refine ⟨(completeGreedy k ds).symm, fun h => ?_⟩
  obtain ⟨least, fits⟩ := allocationOK k ds
  have e : price k ds = some (low k ds) := by simp [price, h]
  refine ⟨fits _ e, fun m p => ?_⟩
  obtain ⟨n, q, l⟩ := least m p
  rw [e] at q
  cases q
  exact l

/-! ## Corollary 8 and Theorem 2 -/

/-- Corollary 8. `sd t` subdivides every edge of `t` once. -/
theorem subdivision (bdk : BDK35) (t : T) (k : Nat) :
    (TreeGame.graph (sd t)).StallerWins (fun _ => true) (k+1) ↔ Built k t :=
  (valueIff (sd t) k).symm.trans (subdivisionGame bdk t k)

/-!
`Star.spider ns` is the star whose legs have `n+1` edges for `n` in `ns`, and `sd`
subdivides every edge once, so the legs of `sd (spider ns)` have `2(n+1)` vertices. -/

/-- Theorem 2, with `ds` the list of the half lengths `n+1`. For the least `k` for which
disjoint sets of powers of two below `2^k` meet the demands `ds`, Staller wins within `k+1`
moves and not within `k`. The greedy procedure decides whether such sets exist. -/
theorem star (bdk : BDK35) (ns : List Nat) :
    (∃ k, ((∃ m, Pack k m (ns.map Nat.succ)) ∧ ∀ j, j < k → ¬∃ m, Pack j m (ns.map Nat.succ)) ∧
      (TreeGame.graph (sd (Star.spider ns))).StallerWins (fun _ => true) (k+1) ∧
      ¬(TreeGame.graph (sd (Star.spider ns))).StallerWins (fun _ => true) k) ∧
    ∀ k, (∃ m, Pack k m (ns.map Nat.succ)) ↔ greedy k (ns.map Nat.succ) = true := by
  have wins (k : Nat) : TreeGame.wins (sd (Star.spider ns)) (k+1) ↔
      ∃ m, Pack k m (ns.map Nat.succ) := by
    rw [← completeGreedy, ← Star.exactValue bdk]
    exact (valueIff _ k).symm
  obtain ⟨k, _, p, least⟩ := leastBelow (P := fun k => ∃ m, Pack k m (ns.map Nat.succ))
    (Star.room _ _ (Nat.le_of_lt Nat.lt_log2_self))
  refine ⟨⟨k, ⟨p, least⟩, (wins k).mpr p, fun h => ?_⟩, fun k => (completeGreedy k _).symm⟩
  cases k with
  | zero => exact TreeGame.zero _ h
  | succ k => exact least k (Nat.lt_succ_self k) ((wins k).mp h)

/-- Equation (1). The value as a finite sum over the failed greedy tests. -/
theorem starSum (bdk : BDK35) (ns : List Nat) :
    (TreeGame.graph (sd (Star.spider ns))).StallerWins (fun _ => true)
      (Star.value (ns.map Nat.succ)) ∧
    ∀ i, i < Star.value (ns.map Nat.succ) →
      ¬(TreeGame.graph (sd (Star.spider ns))).StallerWins (fun _ => true) i := by
  have h := (firstIff ..).mp (Star.formula bdk ns)
  rwa [Nat.sub_add_cancel (by unfold Star.value; omega)] at h

/-- The star with legs 34, 4, 4, 2 has value 6. -/
example : Star.value [17,2,2,1] = 6 := by decide
/-- Four legs of length 2 give value 5. -/
example : Star.value [1,1,1,1] = 5 := by decide

/-- Staller never wins without a move. -/
example (t : T) : ¬(TreeGame.graph t).StallerWins (fun _ => true) 0 := TreeGame.zero t

/-! ## Axioms

Every result uses Lean's standard axioms only. -/

/-- info: 'Challenge.speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms speed
/-- info: 'Challenge.oneColour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oneColour
/-- info: 'Challenge.hypergraphAlgorithm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hypergraphAlgorithm
/-- info: 'Challenge.forestAlgorithm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forestAlgorithm
/-- info: 'Challenge.treeCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms treeCost
/-- info: 'Challenge.treeOperations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms treeOperations
/-- info: 'Challenge.attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attach
/-- info: 'Challenge.packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packing
/-- info: 'Challenge.treeAlgorithm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms treeAlgorithm
/-- info: 'Challenge.ranking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ranking
/-- info: 'Challenge.subdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subdivision
/-- info: 'Challenge.star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms star
/-- info: 'Challenge.starSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms starSum

end Challenge
