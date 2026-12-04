import HomDigitForwardBridge

namespace HomDigitLabels.TemplateEndpoint
open HomHardness HomRelCode HomTransfer HomRelDigits HomDigits HomExplicitSAT
open scoped BigOperators
variable {σ : Signature.{0}} {h b n : ℕ}

theorem wordCall_answer_of_gives (symbols : List σ.Symbol)
    (bad : ∀ r,List (Row σ r h)) (p : ℕ)
    (g : Fin b → DifferenceGuess (Fin h) n) (rows : ∀ r,List (Row σ r n))
    (v : Fin n → Option (Fin h)) (oracle : Word → Option ℕ)
    (hg : GivesAnswers (pinnedProblem symbols bad p) oracle) :
    PinArray.wordCall oracle symbols g rows v=
      queryAnswer (queryRelations (source rows) g) (target bad) (queryPins (pinValue v) g) p := by
  cases ho : PinArray.collect (PinArray.candidates g v) with
  | none =>
    have hw := (PinArray.pinWord_none g v).mpr ho
    exact (ForwardBridge.dense_conflict symbols g rows v hw oracle).1.trans
      (ForwardBridge.conflict_summand_zero g rows v bad p hw).symm
  | some out =>
    rw [PinArray.wordCall,PinArray.word_some symbols g rows v out ho]
    change (oracle ((ForwardBridge.denseInput g rows out).encode symbols)).getD 0=_
    have hh : oracle ((ForwardBridge.denseInput g rows out).encode symbols)=
        some (queryAnswer (queryRelations (source rows) g) (target bad) (queryPins (pinValue v) g) p) :=
      (hg _ _).mpr ⟨ForwardBridge.denseInput g rows out,rfl,
        ForwardBridge.dense_value symbols bad p g rows v out ho⟩
    rw [hh,Option.getD_some]

noncomputable section
open Classical

/-- Semantic expression for the physical nested loops. The concrete leaf is
wordCall; realization of its outer loops is a separate explicit obligation. -/
def wordLift (symbols : List σ.Symbol) (p a : ℕ) (oracle : Word → Option ℕ)
    (x : Input σ) : ℕ :=
  ∑ j ∈ Finset.range a, p^j *
    ((∑ g : Fin (p^j-1) → DifferenceGuess (Fin h) x.vertices,
      PinArray.wordCall oracle symbols g x.rows (fun _=>none)) % p)

def nonePinsEquiv (S : Relations σ (Fin n)) (T : Relations σ (Fin h)) :
    PinnedHom S T (pinValue (fun _ : Fin n => (none : Option (Fin h)))) ≃
      {f // Preserves S T f} where
  toFun f := ⟨f.val,f.property.1⟩
  invFun f := ⟨f.val,f.property,fun x=>False.elim (by
    simpa [HomExplicitSAT.pinDomain] using x.property)⟩
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl

theorem wordLift_correct (symbols : List σ.Symbol)
    (bad : ∀ r,List (Row σ r h)) {p a : ℕ} (hp : p.Prime)
    (oracle : Word → Option ℕ) (hg : GivesAnswers (pinnedProblem symbols bad p) oracle)
    (x : Input σ) :
    wordLift (h:=h) symbols p a oracle x=(plainProblem symbols bad (p^a)).value x := by
  have he : wordLift (h:=h) symbols p a oracle x=
      reconstruct (source x.rows) (target bad) (pinValue (fun _=>none)) p a := by
    unfold wordLift reconstruct oracleDigit
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply congrArg (fun c=>c%p)
    exact Finset.sum_congr rfl (fun g _=>
      wordCall_answer_of_gives symbols bad p g x.rows (fun _=>none) oracle hg)
  rw [he,reconstruct_eq _ _ _ _ _ hp,Nat.card_congr (nonePinsEquiv _ _)]
  rfl

theorem wordLift_standard [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (bad : ∀ r,List (Row σ r h))
    {p a : ℕ} (hp : p.Prime) (x : Input σ) :
    wordLift (h:=h) symbols p a (standardOracle (pinnedProblem symbols bad p)) x=
      (plainProblem symbols bad (p^a)).value x :=
  wordLift_correct symbols bad hp _ (pinnedOracle symbols hs bad p) x


theorem wordLift_template [Fintype σ.Symbol] {A : Type}
    (T : Relations σ A) (e : Fin h ≃ A) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) {p a : ℕ} (hp : p.Prime) (x : Input σ) :
    wordLift (h:=h) symbols p a
      (standardOracle (pinnedProblem symbols (forbiddenRows T e) p)) x=
      homCount (source x.rows) T % p^a := by
  rw [wordLift_standard symbols hs (forbiddenRows T e) hp]
  change Nat.card {f // Preserves (source x.rows) (target (forbiddenRows T e)) f} % p^a = _
  rw [target_forbiddenRows]
  have he := targetPinEquiv (source x.rows) T e (emptyPin (Fin x.vertices) A)
  have hpins : e.symm ∘ emptyPin (Fin x.vertices) A=emptyPin (Fin x.vertices) (Fin h) :=
    funext (fun x=>False.elim x.property)
  rw [hpins] at he
  calc
    _ = Nat.card (PinnedHom (source x.rows) (labelRelations T e)
        (emptyPin (Fin x.vertices) (Fin h))) % p^a :=
      congrArg (fun c=>c%p^a) (Nat.card_congr (emptyPinEquiv _ _).symm)
    _ = Nat.card (PinnedHom (source x.rows) T (emptyPin (Fin x.vertices) A)) % p^a :=
      congrArg (fun c=>c%p^a) (Nat.card_congr he.symm)
    _ = _ := congrArg (fun c=>c%p^a) (Nat.card_congr (emptyPinEquiv _ _))

theorem guess_count_bound (p a n h j : ℕ) (hp : 0<p) (hj : j<a) :
    Fintype.card (Fin (p^j-1) → DifferenceGuess (Fin h) n) ≤
      (h^2+1)^(p^a)*(n+1)^(p^a) := by
  calc
    _ ≤ (n*h^2)^(p^j-1) := by simpa using
      (guesses_card_le (α:=Fin h) (n:=n) (b:=p^j-1))
    _ ≤ ((h^2+1)*(n+1))^(p^j-1) := Nat.pow_le_pow_left (by nlinarith) _
    _ ≤ ((h^2+1)*(n+1))^(p^a) := Nat.pow_le_pow_right
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right hp (Nat.le_of_lt hj)))
    _ = _ := Nat.mul_pow _ _ _

/-- The work of visiting every guessed leaf, conflicts included. Fixed p,a,h
give a polynomial in n; no survival fraction is assumed. -/
theorem loop_work_bound (p a n h k d : ℕ) (hp : 0<p)
    (cost : (j : ℕ) → (Fin (p^j-1) → DifferenceGuess (Fin h) n) → ℕ)
    (hc : ∀ j, j<a → ∀ g, cost j g ≤ k*(n+1)^d) :
    (∑ j ∈ Finset.range a, ∑ g, cost j g) ≤
      a*(h^2+1)^(p^a)*k*(n+1)^(p^a+d) := by
  have hj (j : ℕ) (hja : j∈Finset.range a) :
      (∑ g, cost j g) ≤ (h^2+1)^(p^a)*(n+1)^(p^a)*(k*(n+1)^d) := by
    calc
      _ ≤ ∑ _g : Fin (p^j-1) → DifferenceGuess (Fin h) n, k*(n+1)^d :=
        Finset.sum_le_sum (fun g _=>hc j (Finset.mem_range.mp hja) g)
      _ = Fintype.card (Fin (p^j-1) → DifferenceGuess (Fin h) n)*(k*(n+1)^d) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (guess_count_bound p a n h j hp (Finset.mem_range.mp hja))
  calc
    _ ≤ ∑ _j ∈ Finset.range a, (h^2+1)^(p^a)*(n+1)^(p^a)*(k*(n+1)^d) :=
      Finset.sum_le_sum hj
    _ = a*(h^2+1)^(p^a)*k*(n+1)^(p^a+d) := by
      simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
      rw [pow_add]
      ring

/-- This is precisely the still separate physical compilation obligation:
a finite stack machine must realize the concrete semantic expression in a
polynomial number of elementary steps on the actual standard input word. -/
def PhysicalLift (symbols : List σ.Symbol) (bad : ∀ r,List (Row σ r h)) (p a : ℕ) : Prop :=
  ∃ (M : Machine) (c d : ℕ), ∀ x : Input σ,
    M.execute (standardOracle (pinnedProblem symbols bad p))
      (c*(1+(x.encode symbols).length)^d) (x.encode symbols)=
      some (unary (wordLift (h:=h) symbols p a
        (standardOracle (pinnedProblem symbols bad p)) x))

theorem polyTuringLe_of_physical [Fintype σ.Symbol] (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (bad : ∀ r,List (Row σ r h))
    {p a : ℕ} (hp : p.Prime) (physical : PhysicalLift symbols bad p a) :
    PolyTuringLe (plainProblem symbols bad (p^a)) (pinnedProblem symbols bad p) := by
  obtain ⟨M,c,d,hm⟩ := physical
  refine ⟨pinnedOracle symbols hs bad p,M,c,d,fun x=>?_⟩
  simpa only [wordLift_standard symbols hs bad hp x] using hm x

end
end HomDigitLabels.TemplateEndpoint
