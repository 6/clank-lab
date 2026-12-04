import HomTemplateMachine
import HomRelCode

namespace HomHardness.TemplateMachine

abbrev FinTemplate (m : ℕ) := List (List (Fin m × Bool))
def natTemplate {m : ℕ} (xs : FinTemplate m) : Template :=
  xs.map (fun a => a.map (fun z => (z.1.val,z.2)))
def blockCNF (n m : ℕ) (xs : FinTemplate m) : CNF :=
  ⟨n*m,(List.finRange n).flatMap fun x => xs.map fun a =>
    a.map fun z => (finProdFinEquiv (x,z.1),z.2)⟩

private theorem rows_ofFn (m k n : ℕ) (xs : Template) :
    rowsWord m xs k n = (List.ofFn fun x : Fin n => templateWord (k+x.val*m) xs).flatten := by
  induction n generalizing k with
  | zero => simp [rowsWord]
  | succ n ih =>
    simp only [rowsWord,List.ofFn_succ,List.flatten_cons]
    rw [ih]
    simp [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem flatMap_ofFn {α β : Type} (n : ℕ) (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.flatMap_cons,List.flatten_cons]; rw [ih]

@[simp] theorem natTemplate_length {m : ℕ} (xs : FinTemplate m) : (natTemplate xs).length=xs.length := by
  simp [natTemplate]

theorem blockCNF_encode (n m : ℕ) (xs : FinTemplate m) :
    (blockCNF n m xs).encode=resultWord m (natTemplate xs) n := by
  simp only [blockCNF,CNF.encode,List.length_flatMap,List.length_map,List.length_finRange]
  have hl : ((List.finRange n).map (fun _ : Fin n => xs.length)).sum=n*xs.length := by simp
  rw [hl]
  unfold resultWord
  rw [natTemplate_length,rows_ofFn]
  congr 1
  rw [List.flatMap_assoc]
  rw [← List.ofFn_id,flatMap_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext x
  simp [natTemplate,templateWord,clauseWord,litsWord,litWord,List.flatMap_map,
    List.map_map,Function.comp_def,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem machine_blockCNF (n m : ℕ) (xs : FinTemplate m) (tail : Word) (o : Word → Option ℕ) :
    (machine m (natTemplate xs)).execute o (generatorCost m (natTemplate xs) n+1)
      (unary n++tail)=some (blockCNF n m xs).encode := by
  rw [blockCNF_encode]
  exact machine_execute m (natTemplate xs) n tail o

/-- One positive clause and every ordered distinct negative pair, exactly the
positive and uniqueness constraints in the standard one-hot construction. -/
def oneHot (m : ℕ) : FinTemplate m :=
  [(List.finRange m).map fun c => (c,true)] ++
  (List.finRange m).flatMap fun c =>
    ((List.finRange m).filter (· != c)).map fun d => [(c,false),(d,false)]

theorem oneHot_accepts (n m : ℕ) (v : Fin (n*m) → Bool) :
    (blockCNF n m (oneHot m)).accepts v=true ↔
      ∀ x : Fin n, (∃ c : Fin m, v (finProdFinEquiv (x,c))=true) ∧
        (∀ c d : Fin m, c≠d → v (finProdFinEquiv (x,c))=true →
          v (finProdFinEquiv (x,d))=false) := by
  simp only [blockCNF,CNF.accepts,oneHot,List.all_flatMap,List.any_map,
    List.all_map,Bool.or_eq_true,Bool.and_eq_true]
  simp
  constructor
  · intro hh x
    obtain ⟨ha,hb⟩ := hh x
    refine ⟨ha,?_⟩
    intro c d hcd hc
    rcases hb c d with hd | hf | hg
    · exact (hcd hd.symm).elim
    · simp_all
    · exact hg
  · intro hh x
    obtain ⟨ha,hb⟩ := hh x
    refine ⟨ha,?_⟩
    intro c d
    by_cases hdc : d=c
    · exact Or.inl hdc
    · right
      cases hc : v (finProdFinEquiv (x,c))
      · exact Or.inl rfl
      · exact Or.inr (hb c d (Ne.symm hdc) hc)



theorem machine_poly (m : ℕ) (xs : Template) (n : ℕ) (tail : Word) (o : Word → Option ℕ) :
    (machine m xs).execute o (quadraticConstant m xs*(1+(unary n++tail).length)^2)
      (unary n++tail)=some (resultWord m xs n) := by
  have h := machine_execute m xs n tail o
  have hb := generatorCost_bound m xs n
  have hn : n+1 ≤ 1+(unary n++tail).length := by simp [unary]; omega
  have hp := Nat.mul_le_mul_left (quadraticConstant m xs) (Nat.pow_le_pow_left hn 2)
  have hle := hb.trans hp
  have hh := (machine m xs).execute_mono o (generatorCost m xs n+1)
    (quadraticConstant m xs*(1+(unary n++tail).length)^2-(generatorCost m xs n+1)) _ _ h
  rw [Nat.add_sub_of_le hle] at hh
  exact hh

theorem polyWordMap_prefix {I : Type} (m : ℕ) (xs : FinTemplate m)
    (enc : I → Word) (vertices : I → ℕ) (suffix : I → Word)
    (h : ∀ x,enc x=unary (vertices x)++suffix x) :
    PolyWordMap enc CNF.encode (fun x => blockCNF (vertices x) m xs) := by
  refine ⟨machine m (natTemplate xs),quadraticConstant m (natTemplate xs),2,?_⟩
  intro x
  rw [h x,blockCNF_encode]
  exact machine_poly m (natTemplate xs) (vertices x) (suffix x) (fun _ => none)


/-- This physical stage accepts exactly the same valuations as the positive and
uniqueness part of HomExplicitSAT.compile, although its clauses are interleaved. -/
theorem oneHot_compile_accepts {σ : HomTransfer.Signature} {n m : ℕ}
    (rows : ∀ r, List (HomExplicitSAT.Row σ r n))
    (bad : ∀ r, List (HomExplicitSAT.Row σ r m)) (v : Fin (n*m) → Bool) :
    (blockCNF n m (oneHot m)).accepts v =
      (HomExplicitSAT.compile [] rows bad []).accepts v := by
  apply Bool.eq_iff_iff.mpr
  simp [blockCNF,oneHot,HomExplicitSAT.compile,CNF.accepts,List.all_flatMap]
  constructor
  · intro hh
    exact ⟨fun x => (hh x).1,fun x => (hh x).2⟩
  · rintro ⟨hp,hn⟩ x
    exact ⟨hp x,hn x⟩

theorem oneHot_compile_count {σ : HomTransfer.Signature} {n m : ℕ}
    (rows : ∀ r, List (HomExplicitSAT.Row σ r n))
    (bad : ∀ r, List (HomExplicitSAT.Row σ r m)) (q : ℕ) :
    countSAT q (blockCNF n m (oneHot m)) = countSAT q (HomExplicitSAT.compile [] rows bad []) := by
  unfold countSAT
  congr 2
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,oneHot_compile_accepts rows bad]

/-- The complete one-hot stage reads the actual standard pinned row-list encoding.
It intentionally leaves relation and pin constraints for later stages. -/
theorem pinned_oneHot_poly {σ : HomTransfer.Signature.{0}} (symbols : List σ.Symbol) (m : ℕ) :
    PolyWordMap (HomRelCode.Pins.encode (m := m) symbols) CNF.encode
      (fun g => blockCNF g.query.vertices m (oneHot m)) := by
  refine polyWordMap_prefix (I := HomRelCode.Pins σ m) m (oneHot m)
    (HomRelCode.Pins.encode symbols) (fun g => g.query.vertices)
    (fun g => HomRelCode.codeRows symbols g.query.rows ++
      (List.ofFn g.fixAt).flatMap HomRelCode.optCode) ?_
  intro g
  simp only [HomRelCode.Pins.encode,HomRelCode.Input.encode,List.append_assoc]

end HomHardness.TemplateMachine

#print axioms HomHardness.TemplateMachine.machine_poly
#print axioms HomHardness.TemplateMachine.oneHot_accepts
#print axioms HomHardness.TemplateMachine.oneHot_compile_count
#print axioms HomHardness.TemplateMachine.pinned_oneHot_poly
