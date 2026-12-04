import HomTemplateLeafCost
import HomConcreteBank

namespace HomDigitLabels.DigitLayer
open HomHardness HomHardness.Blocks HomTransfer HomRelCode HomRelDigits HomDigits HomExplicitSAT
open HomHardness.Blocks.CounterScan
open HomHardness.Blocks.CounterScan.QueryLeaf
open HomArithmetic.ExplicitGuesses
variable {σ : Signature.{0}} {h b : ℕ}

def guess {n : ℕ} (u : Fin b→ℕ) (hu : ∀ i,u i<n)
    (r : Fin b→Pair (Fin h)) : Fin b→DifferenceGuess (Fin h) n :=
  fun i=>⟨⟨u i,hu i⟩,(r i).val.1,(r i).val.2,(r i).property⟩

def weight (symbols : List σ.Symbol) (x : Input σ)
    (oracle : Word→Option ℕ) (t : Fin b→ℕ×Pair (Fin h)) : ℕ :=
  if hu : ∀ i,(t i).1<x.vertices then
    PinArray.wordCall oracle symbols (guess (fun i=>(t i).1) hu (fun i=>(t i).2))
      x.rows (fun _=>none)
  else 0

theorem weight_rawAtom (symbols : List σ.Symbol) (x : Input σ)
    (oracle : Word→Option ℕ) (g : Fin b→DifferenceGuess (Fin h) x.vertices) :
    weight symbols x oracle (fun j=>rawAtom (g j))=
      PinArray.wordCall oracle symbols g x.rows (fun _=>none) := by
  have hu : ∀ i,(rawAtom (g i)).1<x.vertices := fun i=>(g i).coordinate.isLt
  rw [weight,dif_pos hu]
  congr 1

def callback (symbols : List σ.Symbol) (p : ℕ) (hp : 0<p)
    (r : Fin b→Pair (Fin h)) : Block (BankFold.T b) :=
  leaf BankFold.saved BankFold.vertex BankFold.bad BankFold.rem BankFold.acc symbols
    (fun j=>(r j).val) [] p p (LeafControl.addTable p hp)

theorem physical_digit (symbols : List σ.Symbol) (badRows : ∀ r,List (Row σ r h))
    (p : ℕ) (hp : 0<p) (x : Input σ)
    (oracle : Word→Option ℕ) (hg : GivesAnswers (pinnedProblem symbols badRows p) oracle)
    (pairs : List (Pair (Fin h))) (hpair : pairs.Nodup) (complete : ∀ q,q∈pairs)
    (f : Store (BankFold.Outer b))
    (hf : BankFold.Meta (x.encode symbols++
      (List.ofFn (fun _ : Fin x.vertices=>(none : Option (Fin h)))).flatMap optCode) x.vertices f)
    (hacc : f BankFold.acc=unary 0)
    (hpending : ∀ i,f (BankFold.pending i)=[]) (htemp : f BankFold.temp=[]) :
    let C := LeafControl.costConstant b h p symbols*((x.encode symbols).length+1)^2
    ∃ k≤nestedBudget pairs x.vertices C b+b*(2*x.vertices+1)+1,
      Executes oracle (nestedCleared pairs b BankFold.name (callback symbols p hp))
        (frame (CopyTable.σ (fun _=>0) [] [] 0 [] 0) f) k
        (frame (CopyTable.σ (fun _=>0) [] [] 0 [] 0)
          (Function.update f BankFold.acc (unary
            ((∑ g : Fin b→DifferenceGuess (Fin h) x.vertices,
              PinArray.wordCall oracle symbols g x.rows (fun _=>none))%p)))) := by
  let F := fun (u : Fin b→ℕ) (r : Fin b→Pair (Fin h)) a=>
    (a+weight symbols x oracle (fun j=>(u j,r j)))%p
  have heffect : ∀ u r a,a<p→F u r a<p := fun _ _ _ _=>Nat.mod_lt _ hp
  have hleaf : ∀ (u : Fin b→ℕ),(∀ i,u i<x.vertices)→∀ r (f : Store (BankFold.Outer b)) a,
      a<p→BankFold.Meta (x.encode symbols++
        (List.ofFn (fun _ : Fin x.vertices=>(none : Option (Fin h)))).flatMap optCode) x.vertices f→
      f BankFold.acc=unary a→
      ∃ k≤LeafControl.costConstant b h p symbols*((x.encode symbols).length+1)^2,
        Executes oracle (callback symbols p hp r) (frame (CopyTable.σ u [] [] 0 [] 0) f) k
        (frame (CopyTable.σ u [] [] 0 [] 0) (Function.update f BankFold.acc (unary (F u r a)))) := by
    intro u hu r f a ha hf hacc
    obtain ⟨k,hk,he⟩ := LeafControl.leaf_mod_exec symbols badRows p hp x (guess u hu r)
      (fun _=>none) oracle hg f BankFold.saved BankFold.vertex BankFold.bad BankFold.rem BankFold.acc
      (by simp [BankFold.vertex,BankFold.rem]) (by simp [BankFold.bad,BankFold.rem]) hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 a hacc ha
    refine ⟨k,hk.trans (LeafControl.cost_polynomial symbols p x (guess u hu r) (fun _=>none)),?_⟩
    simpa only [callback,guess,F,weight,dif_pos hu] using he
  obtain ⟨k,hk,he⟩ := BankFold.concrete_run pairs x.vertices p
    (LeafControl.costConstant b h p symbols*((x.encode symbols).length+1)^2) _
    (callback symbols p hp) F heffect hleaf f 0 hp hf hacc hpending htemp
  have hs := nestedEffect_mod_sum pairs x.vertices b p hp (weight symbols x oracle) 0 hp
  rw [rawGuesses_sum pairs hpair complete] at hs
  simp only [weight_rawAtom,Nat.zero_add] at hs
  exact ⟨k,hk,by simpa only [F,hs] using he⟩

end HomDigitLabels.DigitLayer
#print axioms HomDigitLabels.DigitLayer.physical_digit
