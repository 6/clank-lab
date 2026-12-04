import HomSAT
import Mathlib.Tactic.Ring

/-! Explicit row-list compiler for pinned counting, including empty inputs. -/
namespace HomExplicitSAT

open HomHardness HomTransfer

variable {σ : Signature} {n m : ℕ}

abbrev Row (σ : Signature) (r : σ.Symbol) (n : ℕ) := Fin (σ.arity r) → Fin n

/-- The target complement is fixed once. Only the source rows and pins vary. -/
def compile (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n))
    (bad : ∀ r, List (Row σ r m)) (pins : List (Fin n × Fin m)) : CNF :=
  let positive := (List.finRange n).map fun x =>
    List.ofFn fun c : Fin m => (finProdFinEquiv (x,c), true)
  let unique := (List.finRange n).flatMap fun x => (List.finRange m).flatMap fun c =>
    ((List.finRange m).filter (· != c)).map fun d =>
      [(finProdFinEquiv (x,c),false),(finProdFinEquiv (x,d),false)]
  let relations := symbols.flatMap fun r => (rows r).flatMap fun x =>
    (bad r).map fun c => List.ofFn fun i => (finProdFinEquiv (x i,c i), false)
  let fixed := pins.map fun xc => [(finProdFinEquiv xc,true)]
  ⟨n*m, positive ++ unique ++ relations ++ fixed⟩

def source (rows : ∀ r, List (Row σ r n)) : Relations σ (Fin n) := fun r x => x ∈ rows r

def target (bad : ∀ r, List (Row σ r m)) : Relations σ (Fin m) := fun r c => c ∉ bad r

def pinDomain (prescription : Fin n → Option (Fin m)) : Set (Fin n) :=
  {x | (prescription x).isSome}

def pinValue (prescription : Fin n → Option (Fin m)) (x : pinDomain prescription) : Fin m :=
  (prescription x.1).get x.2

def explicitPins (prescription : Fin n → Option (Fin m)) : List (Fin n × Fin m) :=
  (List.finRange n).filterMap fun x => (prescription x).map (fun c => (x,c))

theorem explicitPins_iff (prescription : Fin n → Option (Fin m)) (x : Fin n) (c : Fin m) :
    (x,c) ∈ explicitPins prescription ↔ prescription x = some c := by
  simp [explicitPins, List.mem_filterMap, Option.map_eq_some_iff]

private theorem singleton_iff (v : Fin (n*m) → Bool) (xc : Fin n × Fin m) :
    [(finProdFinEquiv xc,true)].any (fun lit => v lit.1 == lit.2) = true ↔
    HomSAT.Bit v xc.1 xc.2 = true := by simp [HomSAT.Bit]

private theorem pair_iff (v : Fin (n*m) → Bool) (x : Fin n) (c d : Fin m) :
    [(finProdFinEquiv (x,c),false),(finProdFinEquiv (x,d),false)].any
      (fun lit => v lit.1 == lit.2) = true ↔
    (HomSAT.Bit v x c = true → HomSAT.Bit v x d = false) := by
  cases h : HomSAT.Bit v x c <;> unfold HomSAT.Bit at h ⊢ <;> simp [h]

theorem compile_correct (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
    (rows : ∀ r, List (Row σ r n)) (bad : ∀ r, List (Row σ r m))
    (pr : Fin n → Option (Fin m)) (v : Fin (n*m) → Bool) :
    (compile symbols rows bad (explicitPins pr)).accepts v = true ↔
      HomSAT.Good (source rows) (target bad) (pinValue pr) v := by
  classical
  simp only [compile, CNF.accepts, List.all_append, Bool.and_eq_true,
    List.all_eq_true, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, Bool.not_eq_true, bne_iff_ne, exists_prop,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    refine ⟨fun x => ?_, fun x c d hcd => ?_, fun r x c hx hc => ?_, fun x => ?_⟩
    · simpa [List.any_eq_true, List.mem_ofFn, HomSAT.Bit] using h₁ _ x rfl
    · exact (pair_iff _ _ _ _).1 (h₂ _ x c d (Ne.symm hcd) rfl)
    · have hb : c ∈ bad r := by simpa [target] using hc
      simpa [List.any_eq_true, List.mem_ofFn, HomSAT.Bit] using h₃ _ r (hs r) x hx c hb rfl
    · apply (singleton_iff v (x.1,pinValue pr x)).1
      exact h₄ _ ((explicitPins_iff _ _ _).2 (Option.eq_some_of_isSome x.2))
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rintro _ x rfl
      simpa [List.any_eq_true, List.mem_ofFn, HomSAT.Bit] using h₁ x
    · rintro _ x c d hdc rfl
      exact (pair_iff _ _ _ _).2 (h₂ x c d (Ne.symm hdc))
    · rintro _ r _ x hx c hc rfl
      simpa [List.any_eq_true, List.mem_ofFn, HomSAT.Bit] using
        h₃ r x c hx (by simpa [target] using hc)
    · rintro ⟨x,c⟩ h
      have he := (explicitPins_iff _ _ _).1 h
      have hx : x ∈ pinDomain pr := by simp [pinDomain,he]
      apply (singleton_iff _ _).2
      simpa [pinValue,he] using h₄ ⟨x,hx⟩

theorem count_compiled [Finite σ.Symbol] (p : ℕ) (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (rows : ∀ r, List (Row σ r n))
    (bad : ∀ r, List (Row σ r m)) (pr : Fin n → Option (Fin m)) :
    Nat.card (PinnedHom (source rows) (target bad) (pinValue pr)) % p =
      countSAT p (compile symbols rows bad (explicitPins pr)) := by
  classical
  rw [HomSAT.pinned_countSAT]
  unfold countSAT
  congr 2
  apply Finset.filter_congr
  intro v _
  exact (HomSAT.formula_correct _ _ _ _).trans (compile_correct _ hs _ _ _ _).symm


/-- Number of rows in the explicit source, counting duplicate entries as input. -/
def rowCount (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n)) : ℕ :=
  (symbols.map fun r => (rows r).length).sum

private theorem flat_length_le {α β : Type*} (xs : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    simpa [Nat.add_comm] using Nat.add_le_add (hf x (by simp))
      (ih (fun y hy => hf y (by simp [hy])))

private theorem rel_length_le (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n))
    (bad : ∀ r, List (Row σ r m)) (b : ℕ) (hb : ∀ r, (bad r).length ≤ b) :
    (symbols.flatMap fun r => (rows r).flatMap fun x => (bad r).map fun c =>
      List.ofFn fun i => (finProdFinEquiv (x i,c i),false)).length ≤ rowCount symbols rows * b := by
  induction symbols with
  | nil => simp [rowCount]
  | cons r symbols ih =>
    simp only [List.flatMap_cons, List.length_append, rowCount, List.map_cons,
      List.sum_cons, Nat.add_mul] at *
    apply Nat.add_le_add _ ih
    exact flat_length_le _ _ b (by intro _ _; simpa using hb r)

theorem clause_count (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n))
    (bad : ∀ r, List (Row σ r m)) (pr : Fin n → Option (Fin m))
    (b : ℕ) (hb : ∀ r, (bad r).length ≤ b) :
    (compile symbols rows bad (explicitPins pr)).clauses.length ≤
      n * (m*m+2) + rowCount symbols rows * b := by
  have hP : (explicitPins pr).length ≤ n := by
    unfold explicitPins
    simpa using (List.length_filterMap_le (l := List.finRange n)
      (f := fun x => (pr x).map (fun c => (x,c))))
  have hU : ((List.finRange n).flatMap fun x => (List.finRange m).flatMap fun c =>
      ((List.finRange m).filter (· != c)).map fun d =>
        [(finProdFinEquiv (x,c),false),(finProdFinEquiv (x,d),false)]).length ≤ n*(m*m) := by
    have hb' (x : Fin n) : ((List.finRange m).flatMap fun c =>
        ((List.finRange m).filter (· != c)).map fun d =>
          [(finProdFinEquiv (x,c),false),(finProdFinEquiv (x,d),false)]).length ≤ m*m := by
      apply le_trans (flat_length_le _ _ m ?_) (by simp)
      intro c _
      simpa using (List.length_filter_le (p := (· != c)) (l := List.finRange m))
    exact le_trans (flat_length_le _ _ (m*m) (fun x _ => hb' x)) (by simp)
  have hR := rel_length_le symbols rows bad b hb
  simp only [compile, List.length_append, List.length_map, List.length_finRange]
  rw [Nat.mul_add, Nat.mul_two]
  omega

theorem clause_width (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n))
    (bad : ∀ r, List (Row σ r m)) (pins : List (Fin n × Fin m)) (a : ℕ)
    (ha : ∀ r, σ.arity r ≤ a) :
    ∀ c ∈ (compile symbols rows bad pins).clauses, c.length ≤ m+2+a := by
  intro c hc
  simp only [compile, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with ((⟨x,_,rfl⟩ | ⟨x,_,y,_,z,_,rfl⟩) | ⟨r,_,x,_,z,_,rfl⟩) | ⟨xc,_,rfl⟩
  · simp; omega
  · simp; omega
  · simpa using le_trans (ha r) (by omega : a ≤ m+2+a)
  · simp; omega

theorem cnf_word_length (f : CNF) (w : ℕ) (hw : ∀ c ∈ f.clauses, c.length ≤ w) :
    f.encode.length ≤ f.varCount + 2 + f.clauses.length * (2 + w * (f.varCount+3)) := by
  let enc := fun c : List (Fin f.varCount × Bool) => unary c.length ++
      c.flatMap (fun lit => unary lit.1.val ++ [lit.2])
  have hC : (f.clauses.flatMap enc).length ≤
      f.clauses.length * (1 + w * (f.varCount+3)) := by
    apply flat_length_le
    intro c hc
    have hL : (c.flatMap (fun lit => unary lit.1.val ++ [lit.2])).length ≤
        c.length * (f.varCount+2) := by
      apply flat_length_le
      rintro ⟨i,b⟩ _
      simp [unary]
    change (unary c.length ++ _).length ≤ _
    have lenUnary (k : ℕ) : (unary k).length = k+1 := by simp [unary]
    simp only [List.length_append, lenUnary]
    have hm := Nat.mul_le_mul_right (f.varCount+3) (hw c hc)
    have hs := Nat.mul_succ c.length (f.varCount+2)
    change c.length*(f.varCount+3) = _ at hs
    omega
  change (unary f.varCount ++ unary f.clauses.length ++ f.clauses.flatMap enc).length ≤ _
  have lenUnary (k : ℕ) : (unary k).length = k+1 := by simp [unary]
  simp only [List.length_append, lenUnary]
  rw [show 2 + w*(f.varCount+3) = (1+w*(f.varCount+3))+1 by omega, Nat.mul_succ]
  omega

/-- A polynomial in the row-list input size. The constant uses the fixed target
color count, maximum forbidden rows per symbol, and maximum arity. -/
theorem encoded_size (symbols : List σ.Symbol) (rows : ∀ r, List (Row σ r n))
    (bad : ∀ r, List (Row σ r m)) (pr : Fin n → Option (Fin m)) (a b : ℕ)
    (ha : ∀ r, σ.arity r ≤ a) (hb : ∀ r, (bad r).length ≤ b) :
    (compile symbols rows bad (explicitPins pr)).encode.length ≤
      (m+2 + (m*m+2+b) * (2+(m+2+a)*(m+3))) *
        (n + rowCount symbols rows + 1)^2 := by
  let I := n + rowCount symbols rows + 1
  let W := m+2+a
  have hn : n ≤ I := by dsimp [I]; omega
  have hr : rowCount symbols rows ≤ I := by dsimp [I]; omega
  have hi : 1 ≤ I := by dsimp [I]; omega
  have hm (k : ℕ) : n*m+k ≤ I*(m+k) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right m hn) (by simpa using Nat.mul_le_mul_right k hi)
  have hC : n*(m*m+2) + rowCount symbols rows * b ≤ I*(m*m+2+b) := by
    rw [Nat.mul_add I]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul_right b hr)
  have hB : 2+W*(n*m+3) ≤ I*(2+W*(m+3)) := by
    rw [Nat.mul_add I]
    have h₂ : 2 ≤ I*2 := by simpa using Nat.mul_le_mul_right 2 hi
    apply Nat.add_le_add h₂
    calc
      W*(n*m+3) ≤ W*(I*(m+3)) := Nat.mul_le_mul_left W (hm 3)
      _ = I*(W*(m+3)) := by ring
  have hI : I ≤ I^2 := by simpa [pow_two] using Nat.mul_le_mul_left I hi
  have hx := cnf_word_length _ W (clause_width symbols rows bad (explicitPins pr) a ha)
  change _ ≤ n*m+2+(compile symbols rows bad (explicitPins pr)).clauses.length*(2+W*(n*m+3)) at hx
  calc
    _ ≤ _ := hx
    _ ≤ I^2*(m+2) + (I*(m*m+2+b))*(I*(2+W*(m+3))) := by
      exact Nat.add_le_add ((hm 2).trans (Nat.mul_le_mul_right _ hI))
        (Nat.mul_le_mul ((clause_count _ _ _ _ _ hb).trans hC) hB)
    _ = _ := by dsimp [I,W]; ring

end HomExplicitSAT

#print axioms HomExplicitSAT.compile_correct
#print axioms HomExplicitSAT.count_compiled

#print axioms HomExplicitSAT.encoded_size
