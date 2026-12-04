import HomTemplateDigitLayer
import HomDigitBootstrap

namespace HomDigitLabels.Startup
open HomHardness HomHardness.Blocks HomRelCode HomTransfer HomRelDigits HomExplicitSAT Function
open HomHardness.Blocks.CounterScan QueryLeaf
variable {σ : Signature.{0}} {b : ℕ} {o : Word→Option ℕ}
abbrev T (b : ℕ) := BankFold.T b ⊕ Fin 5
def embed : Bootstrap.Tape→T b
  | .source => .inr 0
  | .saved => .inl (.inr BankFold.saved)
  | .scratch => .inr 1
  | .wordTmp => .inr 2
  | .master => .inl (.inr BankFold.vertex)
  | .work => .inr 3
  | .flag => .inr 4

theorem embed_injective : Injective (@embed b) := by
  intro x y h; cases x <;> cases y <;> simp_all [embed,BankFold.saved,BankFold.vertex]

theorem extend_update {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A→B) (hf : Injective f) (s : Store A) (old : Store B) (t : A) (w : Word) :
    extend f (update s t w) old=update (extend f s old) (f t) w := by
  funext q
  by_cases hq : ∃ a,f a=q
  · obtain ⟨a,rfl⟩ := hq
    rw [hf.extend_apply]
    by_cases ha : a=t
    · subst a; simp
    · have hn : f a≠f t := fun h=>ha (hf h)
      simp [ha,hn,hf.extend_apply]
  · have hn : q≠f t := fun h=>hq ⟨t,h.symm⟩
    rw [extend_apply' _ _ _ hq]
    simp only [update_of_ne hn]
    exact (extend_apply' _ _ _ hq).symm

def seed (word : Word) (n : ℕ) : Store (BankFold.Outer b) :=
  update (update (fun _=>[]) BankFold.saved word) BankFold.vertex (List.replicate n true)

def state (word : Word) (n : ℕ) (tail : Word) : Store (T b) :=
  Sum.elim (frame (BankFold.core (fun _=>[])) (seed word n))
    (update (fun _=>[]) 0 tail)

theorem seed_meta (word : Word) (n : ℕ) : BankFold.Meta word n (@seed b word n) := by
  simp [seed,BankFold.Meta,BankFold.saved,BankFold.vertex,BankFold.bad,BankFold.rem,Physical.ones]

theorem bootstrap (symbols : List σ.Symbol) (x : Input σ) (h : ℕ) :
    ∃ k≤20*((x.encode symbols).length+1),
      Executes o (Bootstrap.program.reindex (@embed b))
        (update (fun _=>[]) (.inr 0) (x.encode symbols)) k
        (state (x.encode symbols++
          (List.ofFn (fun _ : Fin x.vertices=>(none : Option (Fin h)))).flatMap optCode)
          x.vertices (codeRows symbols x.rows)) := by
  obtain ⟨k,hk,he⟩ := Bootstrap.legal_source (o:=o) symbols x h
  have hh := he.reindex (@embed b) embed_injective (fun _=>[])
  simp only [Bootstrap.initial] at hh
  simp only [extend_update _ embed_injective,extend_const,embed] at hh
  refine ⟨k,hk,?_⟩
  convert hh using 1
  funext q
  rcases q with q|q
  · rcases q with q|q
    · rcases q with (q|q)|q <;> cases q <;> rfl
    · rcases q with q|q
      · fin_cases q <;> rfl
      · cases q <;> rfl
  · fin_cases q <;> rfl

theorem extend_inl {A B : Type} (s old : Store A) (f : Store B) :
    extend Sum.inl s (Sum.elim old f)=Sum.elim s f := by
  funext q
  cases q with
  | inl q => exact Sum.inl_injective.extend_apply _ _ q
  | inr q =>
    exact extend_apply' _ _ _ (by simp)

def initialBank (word : Word) (n : ℕ) : Store (BankFold.Outer b) :=
  update (seed word n) BankFold.acc (unary 0)

def program (symbols : List σ.Symbol) (p : ℕ) (hp : 0<p)
    (pairs : List (HomArithmetic.ExplicitGuesses.Pair (Fin h))) : Block (T b) :=
  .seq (Bootstrap.program.reindex (@embed b))
    (.seq (.push (.inl (.inr BankFold.acc)) false)
      ((nestedCleared pairs b BankFold.name (DigitLayer.callback symbols p hp)).reindex Sum.inl))

theorem physical (symbols : List σ.Symbol) (badRows : ∀ r,List (Row σ r h))
    (p : ℕ) (hp : 0<p) (x : Input σ)
    (oracle : Word→Option ℕ) (hg : GivesAnswers (pinnedProblem symbols badRows p) oracle)
    (pairs : List (HomArithmetic.ExplicitGuesses.Pair (Fin h)))
    (hpair : pairs.Nodup) (complete : ∀ q,q∈pairs) :
    let C := LeafControl.costConstant b h p symbols*((x.encode symbols).length+1)^2
    ∃ k≤20*((x.encode symbols).length+1)+1+
        (nestedBudget pairs x.vertices C b+b*(2*x.vertices+1)+1),
      Executes oracle (program (b:=b) symbols p hp pairs)
        (update (fun _=>[]) (.inr 0) (x.encode symbols)) k
        (Sum.elim
          (frame (CopyTable.σ (fun _=>0) [] [] 0 [] 0)
            (update (initialBank (x.encode symbols++
              (List.ofFn (fun _ : Fin x.vertices=>(none : Option (Fin h)))).flatMap optCode)
                x.vertices) BankFold.acc (unary
                  ((∑ g : Fin b→HomDigits.DifferenceGuess (Fin h) x.vertices,
                    PinArray.wordCall oracle symbols g x.rows (fun _=>none))%p))))
          (update (fun _=>[]) 0 (codeRows symbols x.rows))) := by
  let word := x.encode symbols++
    (List.ofFn (fun _ : Fin x.vertices=>(none : Option (Fin h)))).flatMap optCode
  let extra : Store (Fin 5) := update (fun _=>[]) 0 (codeRows symbols x.rows)
  let f : Store (BankFold.Outer b) := initialBank word x.vertices
  obtain ⟨k₀,hk₀,h₀⟩ := bootstrap (o:=oracle) (b:=b) symbols x h
  have hpush := Executes.push (o:=oracle) (.inl (.inr (@BankFold.acc b))) false
    (state (b:=b) word x.vertices (codeRows symbols x.rows))
  have hstate : update (state (b:=b) word x.vertices (codeRows symbols x.rows))
      (.inl (.inr BankFold.acc)) (false::state (b:=b) word x.vertices (codeRows symbols x.rows)
        (.inl (.inr BankFold.acc)))=
      Sum.elim (frame (CopyTable.σ (fun _=>0) [] [] 0 [] 0) f) extra := by
    rw [←BankFold.core_ones]
    funext q
    rcases q with q|q
    · rcases q with q|q
      · rcases q with (q|q)|q <;> cases q <;> rfl
      · rcases q with q|q
        · fin_cases q <;> rfl
        · cases q <;> rfl
    · fin_cases q <;> rfl
  rw [hstate] at hpush
  have hf : BankFold.Meta word x.vertices f := by
    exact BankFold.meta_acc word x.vertices _ (seed_meta word x.vertices) _
  have hacc : f BankFold.acc=unary 0 := by simp [f,initialBank]
  have hpend : ∀ i,f (BankFold.pending i)=[] := by
    intro i; simp [f,initialBank,seed,BankFold.pending,BankFold.acc,BankFold.saved,BankFold.vertex]
  have htmp : f BankFold.temp=[] := by
    simp [f,initialBank,seed,BankFold.temp,BankFold.acc,BankFold.saved,BankFold.vertex]
  obtain ⟨k₁,hk₁,h₁⟩ := DigitLayer.physical_digit symbols badRows p hp x oracle hg
    pairs hpair complete f hf hacc hpend htmp
  have hh := h₁.reindex Sum.inl Sum.inl_injective
    (Sum.elim (frame (CopyTable.σ (fun _=>0) [] [] 0 [] 0) f) extra)
  simp only [extend_inl] at hh
  refine ⟨k₀+(1+k₁),by omega,?_⟩
  exact Executes.seq h₀ (Executes.seq hpush hh)
end HomDigitLabels.Startup
