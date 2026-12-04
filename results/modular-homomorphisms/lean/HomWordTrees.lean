import HomQueryWords

open HomTransfer HomRelDigits HomExplicitSAT HomHardness HomCost
open scoped BigOperators

namespace HomRelCode

noncomputable section
open Classical

variable {σ : Signature.{0}} {m : ℕ}

/-- Replacing the label of each leaf preserves the full branching and every node. -/
private theorem rename_nodes {A B : Type*} (f : A → B) (t : HomCost.Tree A) :
    (t.bind (fun q => .query (f q))).nodes = t.nodes := by
  induction t with
  | pure => rfl
  | query => rfl
  | node children combine ih => simp [HomCost.Tree.bind, HomCost.Tree.nodes, ih]

/-- One fixed polynomial for the nodes and one fixed quadratic for the number of
bits in any legitimate query. Both use the encoded length of the original input. -/
def EncodedTreeBound {I T : Type*} (inputBits : I → ℕ) (queryBits : T → ℕ)
    (build : I → HomCost.Tree T) : Prop :=
  ∃ c d k : ℕ, ∀ x, (build x).nodes ≤ c * (inputBits x + 1)^d ∧
    (build x).fits queryBits (k * (inputBits x + 1)^2)

private theorem encode_tree_bound {A B I O : Type*} {aSize : A → ℕ} {bSize : B → ℕ}
    {build : A → HomCost.Tree B} (ht : TotalPolyBound aSize bSize build)
    (input : I → A) (output : B → O) (iBits : I → ℕ) (oBits : O → ℕ) (s w : ℕ)
    (hi : ∀ x, aSize (input x) ≤ s*iBits x)
    (ho : ∀ y, oBits (output y) ≤ w*(bSize y+1)^2) :
    EncodedTreeBound iBits oBits (fun x => (build (input x)).bind (fun y => .query (output y))) := by
  obtain ⟨c,d,k,ht⟩ := ht
  refine ⟨c*(s+1)^d, d, w*(k*(s+1)+1)^2, fun x => ?_⟩
  obtain ⟨hc,hk⟩ := ht (input x)
  have hinput : aSize (input x)+1 ≤ (s+1)*(iBits x+1) := by nlinarith [hi x]
  constructor
  · rw [rename_nodes]
    calc
      _ ≤ _ := hc
      _ ≤ c*((s+1)*(iBits x+1))^d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hinput d)
      _ = _ := by rw [Nat.mul_pow]; ring
  · apply HomCost.Tree.bind_fits bSize oBits _ _ hk
    intro y hy
    change oBits (output y) ≤ _
    have hky : bSize y ≤ k*((s+1)*(iBits x+1)) := hy.trans (Nat.mul_le_mul_left _ hinput)
    have hleaf : bSize y+1 ≤ (k*(s+1)+1)*(iBits x+1) := by nlinarith
    calc
      _ ≤ _ := ho y
      _ ≤ w*((k*(s+1)+1)*(iBits x+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hleaf 2)
      _ = _ := by ring

def numberedPlain (Q : Query σ) : Input σ := numbered Q (vertexLabels Q.Vertex)

def numberedForward {L : List (WeightedHost σ)} (Q : ForwardQuery L) :
    Σ i : Fin L.length, Pins σ (Nat.card L[i].Vertex) :=
  ⟨Q.1, numberedPins (numberTarget Q.2 (vertexLabels L[Q.1].Vertex))
    (vertexLabels Q.2.source.Vertex)⟩

def numberedInverseInput {A : Type} [Finite A] (g : Pins σ (Nat.card A)) :
    PinnedQuery σ A :=
  PinnedQuery.of (source g.query.rows) ((vertexLabels A) ∘ pinValue g.fixAt)

theorem numberedInverseInput_size [Fintype σ.Symbol] {A : Type} [Finite A]
    (g : Pins σ (Nat.card A)) :
    (numberedInverseInput g : PinnedQuery σ A).size = g.toPinnedQuery.size := by
  rw [PinnedQuery.size, PinnedQuery.size, PinnedQuery.pinList_length, PinnedQuery.pinList_length]
  rfl

/-- A legal plain-input query is issued for every leaf of the descending recovery tree. -/
def inverseWords [Fintype σ.Symbol] (bad : ∀ r, List (Row σ r m)) {p a : ℕ} (hp : p.Prime)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) : HomCost.Tree (Input σ) :=
  (recoverTree _ (actualDiagonals (target bad) hp) i (numberedInverseInput g)).bind
    (fun Q => .query (numberedPlain Q))

def survivorBad (T : WeightedHost σ) : ∀ r, List (Row σ r (Nat.card T.Vertex)) :=
  forbiddenRows T.relations (vertexLabels T.Vertex)

/-- Every survivor query is an input to its pinned word oracle. -/
def forwardWords [Fintype σ.Symbol] (p a : ℕ) (L : List (WeightedHost σ)) (g : Input σ) :
    HomCost.Tree (Σ i : Fin L.length, Pins σ (Nat.card L[i].Vertex)) :=
  (forwardTree p a L g.toQuery).bind (fun Q => .query (numberedForward Q))

theorem forward_leaf_word {L : List (WeightedHost σ)} [Fintype σ.Symbol]
    (Q : ForwardQuery L) (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) (p : ℕ) :
    standardOracle (pinnedProblem symbols (survivorBad L[Q.1]) p)
      ((numberedForward Q).2.encode symbols) = some (Q.2.ask (pinResidue L[Q.1].relations p)) :=
  fixed_target_pinned_answer Q.2 (vertexLabels Q.2.source.Vertex) (vertexLabels L[Q.1].Vertex)
    L[Q.1].relations symbols hs p

theorem forwardWords_eval [Fintype σ.Symbol] (L : List (WeightedHost σ))
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) (p a : ℕ) (g : Input σ) :
    (forwardWords p a L g).eval (fun Q => ((standardOracle
      (pinnedProblem symbols (survivorBad L[Q.1]) p)) (Q.2.encode symbols)).getD 0) =
      (forwardTree p a L g.toQuery).eval (fun Q => Q.2.ask (pinResidue L[Q.1].relations p)) := by
  unfold forwardWords
  rw [HomCost.Tree.eval_bind]
  apply congrArg (forwardTree p a L g.toQuery).eval
  funext Q
  exact congrArg (fun v : Option ℕ => v.getD 0) (forward_leaf_word Q symbols hs p)

/-- One word-based forward evaluation, on every encoded input. -/
theorem forwardWords_correct [Fintype σ.Symbol] (bad : ∀ r, List (Row σ r m))
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) {p a : ℕ} (hp : p.Prime)
    (g : Input σ) :
    let L := actualSurvivors (target bad) p a
    (forwardWords p a L g).eval (fun Q => ((standardOracle
      (pinnedProblem symbols (survivorBad L[Q.1]) p)) (Q.2.encode symbols)).getD 0) =
      (plainProblem symbols bad (p^a)).value g :=
  (forwardWords_eval _ symbols hs p a g).trans
    ((finite_host_residue_transfer (target bad) (a := a) hp).1 g.toQuery)

theorem inverseWords_correct [Fintype σ.Symbol] (bad : ∀ r, List (Row σ r m))
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) {p a : ℕ} (hp : p.Prime)
    (i : Fin (actualSurvivors (target bad) p a).length)
    (g : Pins σ (Nat.card (actualSurvivors (target bad) p a)[i].Vertex)) :
    (inverseWords bad hp i g).eval (fun Q => ((standardOracle
      (plainProblem symbols bad (p^a))) (Q.encode symbols)).getD 0) =
      (pinnedProblem symbols (survivorBad (actualSurvivors (target bad) p a)[i]) p).value g := by
  let L := actualSurvivors (target bad) p a
  let S : PinnedQuery σ L[i].Vertex := numberedInverseInput g
  rw [inverseWords, HomCost.Tree.eval_bind]
  have leaf (Q : Query σ) : ((standardOracle (plainProblem symbols bad (p^a)))
      ((numberedPlain Q).encode symbols)).getD 0 = Q.ask (hostResidue (target bad) (p^a)) := by
    simp only [numberedPlain, numbered_plain_answer _ _ _ hs, Option.getD_some]
  change (recoverTree L _ i S).eval _ = _
  calc
    _ = (recoverTree L _ i S).eval (Query.ask (hostResidue (target bad) (p^a))) :=
      congrArg (recoverTree L _ i S).eval (funext leaf)
    _ = _ := inverse_residue (target bad) hp i S
    _ = _ := by
      change Nat.card (PinnedHom (source g.query.rows) L[i].relations
        ((vertexLabels L[i].Vertex) ∘ pinValue g.fixAt)) % p =
        Nat.card (PinnedHom (source g.query.rows) (target (survivorBad L[i])) (pinValue g.fixAt)) % p
      rw [survivorBad, target_forbiddenRows]
      have e := targetPinEquiv (source g.query.rows) L[i].relations (vertexLabels L[i].Vertex)
        ((vertexLabels L[i].Vertex) ∘ pinValue g.fixAt)
      simpa [Function.comp_def] using congrArg (fun c => c % p) (Nat.card_congr e)

/-- Full tagged length: the unary family index is part of each forward query. -/
def forwardBits (L : List (WeightedHost σ)) (symbols : List σ.Symbol)
    (Q : Σ i : Fin L.length, Pins σ (Nat.card L[i].Vertex)) : ℕ :=
  (unary Q.1.val ++ Q.2.encode symbols).length

private theorem forwardBits_numbered [Fintype σ.Symbol] (L : List (WeightedHost σ))
    (symbols : List σ.Symbol) (a : ℕ) (ha : ∀ r, σ.arity r ≤ a) (Q : ForwardQuery L) :
    forwardBits L symbols (numberedForward Q) ≤ (L.length + 1 + symbols.length*(a+2) +
      ((∑ i : Fin L.length, Nat.card L[i].Vertex)+1)) * (forwardSize Q+1)^2 := by
  have hsize := numbered_pins_length (numberTarget Q.2 (vertexLabels L[Q.1].Vertex))
    (vertexLabels Q.2.source.Vertex) symbols a ha
  rw [numberTarget_size] at hsize
  have hcard : Nat.card L[Q.1].Vertex ≤ ∑ i : Fin L.length, Nat.card L[i].Vertex :=
    Finset.single_le_sum (f := fun i : Fin L.length => Nat.card L[i].Vertex)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q.1)
  change (unary Q.1.val ++ _).length ≤ _ * (Q.2.size + 1)^2
  simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
  have htag : Q.1.val+1 ≤ L.length := Q.1.isLt
  have hpos : 1 ≤ (Q.2.size+1)^2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) 2)
  calc
    _ ≤ L.length + (1 + symbols.length*(a+2)+(Nat.card L[Q.1].Vertex+1)) * (Q.2.size+1)^2 :=
      Nat.add_le_add htag hsize
    _ ≤ L.length*(Q.2.size+1)^2 +
        (1 + symbols.length*(a+2)+((∑ i : Fin L.length, Nat.card L[i].Vertex)+1)) * (Q.2.size+1)^2 := by
      apply Nat.add_le_add
      · simpa using Nat.mul_le_mul_left L.length hpos
      · gcongr
    _ = _ := by ring

private theorem arity_max [Fintype σ.Symbol] (r : σ.Symbol) : σ.arity r ≤ ∑ s, σ.arity s :=
  Finset.single_le_sum (f := σ.arity) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

theorem forwardWords_bound [Fintype σ.Symbol] (L : List (WeightedHost σ))
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) {p : ℕ} (hp : 0 < p) (a : ℕ) :
    EncodedTreeBound (fun g : Input σ => (g.encode symbols).length) (forwardBits L symbols)
      (forwardWords p a L) := by
  let ar := ∑ r, σ.arity r
  exact encode_tree_bound (forwardTree_total p a hp L) Input.toQuery numberedForward _ _
    (Fintype.card σ.Symbol+1)
    (L.length+1+symbols.length*(ar+2)+((∑ i : Fin L.length, Nat.card L[i].Vertex)+1))
    (plain_size_le_word symbols hs) (forwardBits_numbered L symbols ar arity_max)

theorem inverseWords_bound [Fintype σ.Symbol] (bad : ∀ r, List (Row σ r m))
    (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols) {p a : ℕ} (hp : p.Prime)
    (i : Fin (actualSurvivors (target bad) p a).length) :
    EncodedTreeBound (fun g => (g.encode symbols).length)
      (fun Q : Input σ => (Q.encode symbols).length) (inverseWords bad hp i) := by
  let L := actualSurvivors (target bad) p a
  let ar := ∑ r, σ.arity r
  apply encode_tree_bound (recoverTree_total hp.pos L (actualDiagonals (target bad) hp) i)
    numberedInverseInput numberedPlain _ _ (2*(Fintype.card σ.Symbol+1)) (1+symbols.length*(ar+2))
  · intro g
    rw [numberedInverseInput_size]
    exact pinned_size_le_word symbols hs g
  · exact fun Q => numbered_length Q (vertexLabels Q.Vertex) symbols ar arity_max


end

end HomRelCode

#print axioms HomRelCode.forward_leaf_word
#print axioms HomRelCode.forwardWords_correct
#print axioms HomRelCode.inverseWords_correct
#print axioms HomRelCode.forwardWords_bound
#print axioms HomRelCode.inverseWords_bound
