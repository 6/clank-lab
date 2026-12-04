import HomOriginalDigitTime
import HomTemplateStartup

/-! Prime-power transfer and its threshold on the standard encoded problems. -/
namespace HomPhysicalTransfer
open HomHardness HomHardness.CommonInput HomHardness.Blocks HomTransfer HomRelCode HomExplicitSAT
open HomDigitLabels HomHardness.Blocks.CounterScan HomHardness.Blocks.CounterScan.QueryLeaf
open HomArithmetic.ExplicitGuesses HomCost HomCRT
noncomputable section
variable {sig : Signature.{0}} [Fintype sig.Symbol] {h : ℕ}

omit [Fintype sig.Symbol] in
theorem one_digit (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r h)) (p b : ℕ) (hp : 0<p) :
    PolyTuringLe (digitProblem symbols bad p b) (pinnedProblem symbols bad p) := by
  classical
  let pairs := (Finset.univ : Finset (Pair (Fin h))).toList
  let K := LeafControl.costConstant b h p symbols
  let P := Startup.program (b:=b) symbols p hp pairs
  let out : Startup.T b := .inl (.inr BankFold.acc)
  let inp : Startup.T b := .inr 0
  let M := P.machine inp out
  have ho := pinnedOracle symbols hs bad p
  refine ⟨ho,M,digitTime pairs K b,b+2,?_⟩
  intro (x : Input sig)
  let o := standardOracle (pinnedProblem symbols bad p)
  let N := (x.encode symbols).length
  obtain ⟨k,hk,he⟩ := Startup.physical (b:=b) symbols bad p hp x o ho pairs
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
  have hrun : M.execute o (k+1) (x.encode symbols) =
      some (unary ((digitProblem symbols bad p b).value x)) := by
    simpa only [M,P,inp,out,Sum.elim_inl,Sum.elim_inr,frame,Function.update_self,digitProblem,
      HomHardness.ScalarTables.scalar] using he.machine (out:=out)
  have hn : x.vertices ≤ N := by
    dsimp [N,Input.encode,unary]
    simp
  have hbudget := digit_time_bound pairs K b x.vertices N hn
  have hle : k+1 ≤ digitTime pairs K b*(1+N)^(b+2) :=
    (Nat.succ_le_succ hk).trans hbudget
  obtain ⟨extra,hextra⟩ := Nat.exists_eq_add_of_le hle
  change M.execute o (digitTime pairs K b*(1+N)^(b+2)) _=_
  rw [hextra]
  exact M.execute_mono o (k+1) extra _ _ hrun

theorem template_lift (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r h)) {p a : ℕ} (hp : p.Prime) :
    PolyTuringLe (plainProblem symbols bad (p^a)) (pinnedProblem symbols bad p) :=
  full_of_digits symbols hs bad hp (fun b => one_digit symbols hs bad p b hp.pos)

theorem prime_power (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r h)) {p a : ℕ} (hp : p.Prime) :
    let A := plainProblem symbols bad (p^a)
    let B := taggedFamily (pinnedFamily symbols (actualSurvivors (target bad) p a) p)
    PolyTuringLe A B ∧ PolyTuringLe B A :=
  both_of_template symbols hs bad hp (fun _ => template_lift symbols hs _ hp)

theorem above_threshold (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r h)) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (target bad) (target bad))) < a) :
    PolyTuringLe (plainProblem symbols bad (p^a)) (pinnedProblem symbols bad p) ∧
    PolyTuringLe (pinnedProblem symbols bad p) (plainProblem symbols bad (p^a)) :=
  ⟨template_lift symbols hs bad hp,above_inverse symbols hs bad hp ha⟩

theorem fixed_modulus (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r h)) (m : ℕ) (hm : 0<m) :
    PolyTuringLe (plainProblem symbols bad m) (taggedFamily (primeSurvivors symbols bad m)) ∧
    PolyTuringLe (taggedFamily (primeSurvivors symbols bad m)) (plainProblem symbols bad m) :=
  composite_of_primePowers symbols hs bad m hm
    (fun i => prime_power symbols hs bad (Nat.prime_of_mem_primeFactors (primeIndex m i).property))

end
end HomPhysicalTransfer
#print axioms HomPhysicalTransfer.one_digit
#print axioms HomPhysicalTransfer.prime_power
#print axioms HomPhysicalTransfer.above_threshold
#print axioms HomPhysicalTransfer.fixed_modulus
