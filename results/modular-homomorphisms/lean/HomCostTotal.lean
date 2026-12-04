import HomCostForward

open HomTransfer HomRelDigits HomDigits
open scoped BigOperators

namespace HomCost

noncomputable section
open Classical

namespace Tree

variable {Q R : Type*}

/-- Count every node, including a constant-zero branch and every combining node. -/
def nodes : Tree Q → ℕ
  | .pure _ => 1
  | .query _ => 1
  | @node _ I _ children _ => 1 + ∑ i : I, nodes (children i)

/-- One slot for each child reference traversed at each combining node. -/
def slots : Tree Q → ℕ
  | .pure _ => 0
  | .query _ => 0
  | @node _ I _ children _ => Fintype.card I + ∑ i : I, slots (children i)

theorem nodes_eq_slots_add_one (t : Tree Q) : nodes t = slots t + 1 := by
  induction t with
  | pure => rfl
  | query => rfl
  | node children combine ih =>
    simp only [nodes,slots,ih,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,smul_eq_mul,Nat.mul_one]
    omega

theorem calls_le_nodes (t : Tree Q) : calls t ≤ nodes t := by
  induction t with
  | pure => simp [calls, nodes]
  | query => simp [calls, nodes]
  | node children combine ih =>
    simp only [calls,nodes]
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ih i
    omega

theorem node_nodes_le {I : Type} [Fintype I] (children : I → Tree Q)
    (f : (I → ℕ) → ℕ) (L : ℕ) (h : ∀ i, nodes (children i) ≤ L) :
    nodes (.node children f) ≤ 1 + Fintype.card I * L := by
  simpa [nodes] using Nat.add_le_add_left
    (show ∑ i : I, nodes (children i) ≤ Fintype.card I * L from by
      calc
        _ ≤ ∑ _i : I, L := Finset.sum_le_sum fun i _ => h i
        _ = _ := by simp) 1

theorem one_le_nodes (t : Tree Q) : 1 ≤ nodes t := by
  cases t <;> simp [nodes]

/-- Expansion cannot conceal a larger intermediate tree by deleting its nodes. -/
theorem nodes_le_bind_nodes (substitute : Q → Tree R) (t : Tree Q) :
    nodes t ≤ nodes (bind substitute t) := by
  induction t with
  | pure => rfl
  | query q => exact one_le_nodes (substitute q)
  | node children combine ih =>
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) 1

/-- Replacing a query by a whole expression charges all its new nodes. -/
theorem bind_nodes_le (size : Q → ℕ) (substitute : Q → Tree R) (t : Tree Q)
    {m L : ℕ} (fit : fits size m t) (h : ∀ q, size q ≤ m → nodes (substitute q) ≤ L) :
    nodes (bind substitute t) ≤ nodes t * (L + 1) := by
  induction t with
  | pure answer => simp [bind, nodes]
  | query q =>
    exact (h q fit).trans (by simp [bind, nodes])
  | @node I inst children combine ih =>
    simp only [bind, nodes]
    have hs : (∑ i : I, nodes (bind substitute (children i))) ≤
        (∑ i : I, nodes (children i)) * (L + 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => ih i (fit i)
    nlinarith

end Tree

/-- Polynomially many total expression nodes and linearly sized oracle queries.
This does not assign an execution cost to an arbitrary Lean combining function. -/
def TotalPolyBound {Q R : Type*} (inputSize : Q → ℕ) (outputSize : R → ℕ)
    (build : Q → Tree R) : Prop :=
  ∃ C D K : ℕ, ∀ q, (build q).nodes ≤ C * (inputSize q + 1) ^ D ∧
    (build q).fits outputSize (K * (inputSize q + 1))

theorem TotalPolyBound.toPolyBound {Q R : Type*} {sizeQ : Q → ℕ} {sizeR : R → ℕ}
    {build : Q → Tree R} (h : TotalPolyBound sizeQ sizeR build) :
    PolyBound sizeQ sizeR build := by
  obtain ⟨C,D,K,h⟩ := h
  exact ⟨C,D,K,fun q => ⟨(Tree.calls_le_nodes _).trans (h q).1,(h q).2⟩⟩

theorem TotalPolyBound.bind {Q R S : Type*} {sizeQ : Q → ℕ} {sizeR : R → ℕ} {sizeS : S → ℕ}
    {build : Q → Tree R} {expand : R → Tree S}
    (hbuild : TotalPolyBound sizeQ sizeR build) (hexpand : TotalPolyBound sizeR sizeS expand) :
    TotalPolyBound sizeQ sizeS (fun q => (build q).bind expand) := by
  obtain ⟨C,D,K,h⟩ := hbuild
  obtain ⟨C',D',K',h'⟩ := hexpand
  have pad (q : Q) (r : R) (hr : sizeR r ≤ K * (sizeQ q + 1)) :
      sizeR r + 1 ≤ (K + 1) * (sizeQ q + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨C * (C' * (K+1)^D' + 1), D+D', K'*(K+1),fun q => ⟨?_,?_⟩⟩
  · have he : ∀ r, sizeR r ≤ K*(sizeQ q+1) →
        (expand r).nodes ≤ C' * ((K+1)*(sizeQ q+1))^D' := fun r hr =>
      (h' r).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pad q r hr) _))
    have hb := Tree.bind_nodes_le sizeR expand (build q) (h q).2 he
    have hpow : 1 ≤ (sizeQ q+1)^D' := Nat.one_le_pow D' _ (Nat.succ_pos _)
    calc
      _ ≤ (C*(sizeQ q+1)^D)*(C'*((K+1)*(sizeQ q+1))^D'+1) :=
        hb.trans (Nat.mul_le_mul_right _ (h q).1)
      _ ≤ (C*(sizeQ q+1)^D)*((C'*(K+1)^D'+1)*(sizeQ q+1)^D') := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_pow, Nat.add_mul, Nat.one_mul]
        nlinarith
      _ = _ := by
        rw [Nat.pow_add]
        simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · rw [Nat.mul_assoc]
    exact Tree.bind_fits sizeR sizeS expand _ (h q).2 (fun r hr =>
      Tree.fits_mono sizeS _ (h' r).2 (Nat.mul_le_mul_left _ (pad q r hr)))

theorem TotalPolyBound.node {Q R : Type*} {I : Type} [Fintype I]
    (sizeQ : Q → ℕ) (sizeR : R → ℕ) (build : I → Q → Tree R)
    (combine : (I → ℕ) → ℕ) (hbuild : ∀ i, TotalPolyBound sizeQ sizeR (build i)) :
    TotalPolyBound sizeQ sizeR (fun q => .node (fun i => build i q) combine) := by
  choose C D K h using hbuild
  let maxC := Finset.univ.sup C
  let maxD := Finset.univ.sup D
  let maxK := Finset.univ.sup K
  refine ⟨Fintype.card I*maxC+1,maxD,maxK,fun q => ⟨?_,?_⟩⟩
  · have hn := Tree.node_nodes_le (fun i => build i q) combine
      (maxC*(sizeQ q+1)^maxD) (fun i =>
        (h i q).1.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ i))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.le_sup (Finset.mem_univ i)))))
    have hp : 1 ≤ (sizeQ q+1)^maxD := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc
      _ ≤ 1+Fintype.card I*(maxC*(sizeQ q+1)^maxD) := hn
      _ ≤ _ := by rw [Nat.add_mul,Nat.one_mul]; nlinarith
  · intro i
    exact Tree.fits_mono sizeR _ (h i q).2
      (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))

universe u
variable {σ : Signature.{u}} {A : Type}

theorem anchorTree_total [Fintype σ.Symbol] (q : ℕ) (T : Relations σ A) [Finite A] :
    TotalPolyBound PinnedQuery.size Query.size (anchorTree q T) := by
  letI := Fintype.ofFinite A
  obtain ⟨_,_,K,h⟩ := anchorTree_poly (σ := σ) q T
  refine ⟨1+Fintype.card (AnchorChoices A),0,K,fun S => ⟨?_,(h S).2⟩⟩
  simp [anchorTree,Tree.nodes]

variable [Fintype A] [LinearOrder A]

theorem digitTree_nodes {n : ℕ} (S : Relations σ (Fin n)) {P : Set (Fin n)}
    (pin : P → A) (p j : ℕ) :
    (digitTree S pin p j).nodes ≤ 1+(n*Fintype.card A^2)^(p^j-1) := by
  apply (Tree.node_nodes_le _ _ 1 ?_).trans
  · simpa only [Nat.mul_one] using Nat.add_le_add_left
      (guesses_card_le (α := A) (n := n) (b := p^j-1)) 1
  · intro guess
    dsimp only
    split <;> simp [Tree.nodes]

theorem liftTree_total [Fintype σ.Symbol] (p a : ℕ) (hp : 0 < p) :
    TotalPolyBound (Query.size (σ := σ)) (PinnedQuery.size (σ := σ) (A := A))
      (liftTree p a) := by
  let B := p^a
  let C := Fintype.card A^2+1
  refine ⟨2*a*C^B+1,B,2*B,fun S => ?_⟩
  letI := Fintype.ofFinite S.Vertex
  let e := (Fintype.equivFin S.Vertex).symm
  let pin : (∅ : Set S.Vertex) → A := fun x => False.elim x.property
  have hpow (j : Digits a) : p^j.val ≤ B :=
    Nat.pow_le_pow_right hp (Nat.le_of_lt (Finset.mem_range.mp j.property))
  have hn : Fintype.card S.Vertex ≤ S.size := by
    simpa only [Query.size,Nat.card_eq_fintype_card] using
      Nat.le_add_right (Nat.card S.Vertex) (totalTuples S.rows)
  have hc : 1 ≤ C^B*(S.size+1)^B :=
    Nat.mul_le_mul (Nat.one_le_pow _ _ (Nat.succ_pos _))
      (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hbranch (j : Digits a) :
      (digitTree (labelRelations S.rows e) (labelPin e pin) p j.val).nodes ≤
        2*(C^B*(S.size+1)^B) := by
    apply (digitTree_nodes _ _ _ _).trans
    have hb : Fintype.card S.Vertex * Fintype.card A^2 ≤ C*(S.size+1) := by
      rw [Nat.mul_comm (Fintype.card S.Vertex)]
      exact Nat.mul_le_mul (Nat.le_succ _) (hn.trans (Nat.le_succ _))
    have hx : (Fintype.card S.Vertex * Fintype.card A^2)^(p^j.val-1) ≤
        C^B*(S.size+1)^B := by
      rw [← Nat.mul_pow]
      exact (Nat.pow_le_pow_left hb _).trans
        (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          ((Nat.sub_le _ _).trans (hpow j)))
    omega
  refine ⟨?_,?_⟩
  · have ht := Tree.node_nodes_le
      (fun j : Digits a => digitTree (labelRelations S.rows e) (labelPin e pin) p j.val)
      (fun f => ∑ j : Digits a,p^j.val*f j) (2*(C^B*(S.size+1)^B)) hbranch
    change (Tree.node _ _).nodes ≤ _
    have hcard : Fintype.card (Digits a) = a := by simp [Digits]
    rw [hcard] at ht
    have hs : 1 ≤ (S.size+1)^B := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc
      _ ≤ 1+a*(2*(C^B*(S.size+1)^B)) := ht
      _ ≤ _ := by rw [Nat.add_mul,Nat.one_mul]; nlinarith
  · intro j
    apply Tree.fits_mono _ _ (digitTree_fits (labelRelations S.rows e) (labelPin e pin) p j hp)
    rw [label_size S e]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hpow j)) (Nat.le_succ _)

theorem targetLiftTree_total [Fintype σ.Symbol] (p a : ℕ) (hp : 0 < p)
    (host : WeightedHost.{u,0} σ) :
    TotalPolyBound Query.size PinnedQuery.size (targetLiftTree p a host) := by
  letI := Fintype.ofFinite host.Vertex
  let enumeration := Fintype.equivFin host.Vertex
  letI := LinearOrder.lift' enumeration enumeration.injective
  exact liftTree_total p a hp

private theorem total_remaining {n : ℕ} {i j : Fin n} (h : i < j) :
    n-j.val < n-i.val := by
  have hlt : i.val < j.val := h
  have := j.isLt
  omega

theorem recoverTree_total [Fintype σ.Symbol] {p a : ℕ} (hp : 0 < p)
    (L : List (WeightedHost.{u,0} σ))
    (diagonal : ∀ i : Fin L.length,SurvivorDiagonal p a L[i]) (i : Fin L.length) :
    TotalPolyBound PinnedQuery.size Query.size (recoverTree L diagonal i) := by
  have h : ∀ j : Later L i, TotalPolyBound PinnedQuery.size Query.size
      (recoverTree L diagonal j.val) := fun j => recoverTree_total hp L diagonal j.val
  let child (o : Option (Later L i)) : PinnedQuery σ L[i].Vertex → Tree (Query σ) :=
    fun S => match o with
      | none => anchorTree (p^a) L[i].relations S
      | some j => (anchorTree (p^a) L[i].relations S).bind (fun Q =>
        (targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val))
  have hb (o : Option (Later L i)) : TotalPolyBound PinnedQuery.size Query.size (child o) := by
    cases o with
    | none => exact anchorTree_total (p^a) L[i].relations
    | some j =>
      exact (anchorTree_total (p^a) L[i].relations).bind
        ((targetLiftTree_total p a hp L[j.val]).bind (h j))
  have heq : recoverTree L diagonal i = fun S => .node (fun o => child o S) (fun f =>
      let larger := ∑ j : Later L i,(L[j.val].coefficient : ZMod (p^a))*f (some j)
      let residue := correctedResidue (p^a) (f none) larger.val
      (((residue/p^(diagonal i).valuation : ℕ) : ZMod p)*((diagonal i).unit : ZMod p)⁻¹).val) := by
    funext S
    rw [recoverTree]
    rfl
  rw [heq]
  exact TotalPolyBound.node _ _ child _ hb
termination_by L.length-i.val
decreasing_by exact total_remaining (later_index j)

theorem forwardTree_total [Fintype σ.Symbol] (p a : ℕ) (hp : 0 < p)
    (L : List (WeightedHost.{u,0} σ)) :
    TotalPolyBound Query.size forwardSize (forwardTree p a L) := by
  apply TotalPolyBound.node
  intro i
  apply (targetLiftTree_total p a hp L[i]).bind
  refine ⟨1,0,1,fun Q => ⟨by simp [Tree.nodes],?_⟩⟩
  simp [Tree.fits,forwardSize]

end
end HomCost

#print axioms HomCost.Tree.nodes_eq_slots_add_one

#print axioms HomCost.recoverTree_total

#print axioms HomCost.forwardTree_total
