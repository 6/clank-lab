import HomTokenMacros
import Mathlib.Tactic.DeriveFintype

namespace HomHardness
namespace CommonInput

abbrev Answers (k b : ℕ) := Fin k → Fin (b+1)

inductive State (k b M : ℕ)
  | ready (cursor : Fin (k+1)) (answers : Answers k b)
  | copy (j : Fin k) (answers : Answers k b) (phase : Fin 8)
  | tagStart (j : Fin k) (answers : Answers k b)
  | tag (j : Fin k) (answers : Answers k b) (remaining : Fin (k+1))
  | parse (j : Fin k) (answers : Answers k b) (count : Fin (b+1))
  | emitStart (n : Fin (M+1))
  | emit (n : Fin (M+1))
  | halt
  | fail
  deriving DecidableEq, Fintype

abbrev Tapes := Fin 3

def next (j : Fin k) : Fin (k+1) := ⟨j.val+1, by omega⟩

def program (lookup : Answers k b → Fin (M+1)) : Program (State k b M) Tapes
  | .ready c a => if h : c.val < k then
      .pop 1 (.copy ⟨c.val,h⟩ a 0) (.fail) (.fail)
    else .pop 1 (.emitStart (lookup a)) (.fail) (.fail)
  | .copy j a phase => match phase.val with
    | 0 => .pop 0 (.copy j a 3) (.copy j a 1) (.copy j a 2)
    | 1 => .push 1 false (.copy j a 0)
    | 2 => .push 1 true (.copy j a 0)
    | 3 => .pop 1 (.tagStart j a) (.copy j a 4) (.copy j a 5)
    | 4 => .push 0 false (.copy j a 6)
    | 5 => .push 0 true (.copy j a 7)
    | 6 => .push 2 false (.copy j a 3)
    | _ => .push 2 true (.copy j a 3)
  | .tagStart j a => .push 2 false (.tag j a ⟨j.val, by omega⟩)
  | .tag j a r => if h : r.val = 0 then .ask 2 (.parse j a 0) else
      .push 2 true (.tag j a ⟨r.val-1, by omega⟩)
  | .parse j a n => .pop 2 .fail
      (.ready (next j) (Function.update a j n))
      (if h : n.val < b then .parse j a ⟨n.val+1, by omega⟩ else .fail)
  | .emitStart n => .push 2 false (.emit n)
  | .emit n => if h : n.val = 0 then .halt 2 else
      .push 2 true (.emit ⟨n.val-1, by omega⟩)
  | .halt => .halt 2
  | .fail => .halt 1

/-- Legal queries have self-delimiting integer tags. -/
def query (j : ℕ) (w : Word) : Word := unary j ++ w

theorem query_inj {i j : ℕ} {u v : Word} (h : query i u = query j v) :
    i = j ∧ u = v := by
  exact unary_prefix i j u v h

theorem emit_run (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (n : ℕ) (hn : n < M+1) (t : Tapes → Word) :
    (program lookup).run o (n+1) (.emit ⟨n,hn⟩) t =
      some (List.replicate n true ++ t 2) := by
  induction n generalizing t with
  | zero => simp [Program.run, program]
  | succ n ih =>
    rw [Program.run, program]
    simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, false_and, ↓reduceDIte]
    have hr : n+1-1=n := by omega
    simp only [hr]
    rw [ih (by omega)]
    simp [List.replicate_succ', List.append_assoc]

theorem emitStart_run (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (n : Fin (M+1)) (t : Tapes → Word) (ht : t 2 = []) :
    (program lookup).run o (n.val+2) (.emitStart n) t = some (unary n.val) := by
  rw [show n.val+2 = (n.val+1)+1 by omega, Program.run, program]
  dsimp only
  rw [emit_run lookup o n.val n.isLt]
  simp [unary, ht]

/-- Consume the bounded unary answer into finite control, retaining its suffix. -/
theorem parse_run (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (j : Fin k) (a : Answers k b) (m c : ℕ) (hmc : c+m ≤ b)
    (suffix : Word) (t : Tapes → Word) (ht : t 2 = unary m ++ suffix)
    (f : ℕ) (out : Word)
    (hcont : (program lookup).run o f
      (.ready (next j) (Function.update a j ⟨c+m, by omega⟩))
      (Function.update t 2 suffix) = some out) :
    (program lookup).run o (m+1+f) (.parse j a ⟨c, by omega⟩) t = some out := by
  induction m generalizing c t with
  | zero =>
    rw [show 0+1+f=f+1 by omega, Program.run, program]
    dsimp only
    rw [ht]
    simpa only [unary, List.replicate_zero, List.nil_append,
      List.singleton_append, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hcont
  | succ m ih =>
    rw [show m+1+1+f=(m+1+f)+1 by omega, Program.run, program]
    dsimp only
    rw [ht]
    simp only [unary, List.replicate_succ, List.cons_append, ↓reduceIte]
    rw [dif_pos (show c < b by omega)]
    apply ih (c+1) (by omega) (Function.update t 2 (unary m ++ suffix))
      (by simp)
    have hu : Function.update (Function.update t 2 (unary m ++ suffix)) 2 suffix =
        Function.update t 2 suffix := by simp
    have hc : c+1+m=c+(m+1) := by omega
    simpa only [hu, hc] using hcont

/-- Emit the remaining true tag bits and execute one literal ask. -/
theorem tag_run (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (j : Fin k) (a : Answers k b) (r : ℕ) (hr : r < k+1)
    (t : Tapes → Word) (n : ℕ)
    (ho : o (List.replicate r true ++ t 2) = some n)
    (f : ℕ) (out : Word)
    (hcont : (program lookup).run o f (.parse j a 0)
      (Function.update t 2 (unary n)) = some out) :
    (program lookup).run o (r+1+f) (.tag j a ⟨r,hr⟩) t = some out := by
  induction r generalizing t with
  | zero =>
    rw [show 0+1+f=f+1 by omega, Program.run, program]
    simp only [↓reduceDIte]
    simpa only [List.replicate_zero, List.nil_append] using
      (show (o (t 2)).bind (fun n =>
        (program lookup).run o f (.parse j a 0) (Function.update t 2 (unary n))) = some out by
        rw [show o (t 2)=some n by simpa using ho]
        exact hcont)
  | succ r ih =>
    rw [show r+1+1+f=(r+1+f)+1 by omega, Program.run, program]
    simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, false_and, ↓reduceDIte]
    have hrr : r+1-1=r := by omega
    simp only [hrr]
    apply ih (by omega) (Function.update t 2 (true :: t 2))
    · simpa [List.replicate_succ', List.append_assoc] using ho
    · simpa using hcont

/-- A genuine disjoint tagged sum, with component-dependent input types. -/
def taggedFamily (B : Fin k → CountingProblem) : CountingProblem where
  Input := Σ i, (B i).Input
  encode x := query x.1.val ((B x.1).encode x.2)
  value x := (B x.1).value x.2

theorem taggedFamily_encode_injective (B : Fin k → CountingProblem)
    (hB : ∀ i, Function.Injective (B i).encode) :
    Function.Injective (taggedFamily B).encode := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  obtain ⟨hij,hxy⟩ := query_inj he
  have hi : i=j := Fin.ext hij
  subst j
  have hx : x=y := hB i hxy
  subst y
  rfl

private theorem option_eq (u v : Option ℕ)
    (h : ∀ n, u = some n ↔ v = some n) : u=v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some n => have := (h n).mpr rfl; contradiction
  | some n => exact ((h n).mp rfl).symm

theorem standardOracle_taggedFamily (B : Fin k → CountingProblem)
    (hB : ∀ i, Function.Injective (B i).encode) (i : Fin k) (w : Word) :
    standardOracle (taggedFamily B) (query i.val w) = standardOracle (B i) w := by
  apply option_eq
  intro n
  rw [givesAnswers_of_injective (taggedFamily B) (taggedFamily_encode_injective B hB),
    givesAnswers_of_injective (B i) (hB i)]
  constructor
  · rintro ⟨⟨j,x⟩,he,hv⟩
    obtain ⟨hji,hx⟩ := query_inj he
    have hj : j=i := Fin.ext hji
    subst j
    exact ⟨x,hx,hv⟩
  · rintro ⟨x,he,hv⟩
    exact ⟨⟨i,x⟩, by simp only [taggedFamily,he], hv⟩

theorem standardOracle_invalid_tag (B : Fin k → CountingProblem)
    (hB : ∀ i, Function.Injective (B i).encode) (j : ℕ) (hj : k ≤ j) (w : Word) :
    standardOracle (taggedFamily B) (query j w) = none := by
  cases he : standardOracle (taggedFamily B) (query j w) with
  | none => rfl
  | some n =>
    obtain ⟨⟨i,x⟩,hi,_⟩ :=
      (givesAnswers_of_injective (taggedFamily B) (taggedFamily_encode_injective B hB) _ _).mp he
    have hij := (query_inj hi).1
    have := i.isLt
    omega

/-- One common-input query, restoring the complete tape store for the next one. -/
theorem step_run (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (j : Fin k) (a : Answers k b) (n : Fin (b+1))
    (w : Word) (t : Tapes → Word) (hw : t 0=w) (h1 : t 1=[]) (h2 : t 2=[])
    (ho : o (query j.val w)=some n.val) (f : ℕ) (out : Word)
    (hcont : (program lookup).run o f (.ready (next j) (Function.update a j n)) t = some out) :
    (program lookup).run o (5*w.length+j.val+n.val+6+f)
      (.ready ⟨j.val, by omega⟩ a) t = some out := by
  let u := Function.update t 2 (unary n.val)
  have hu : Function.update u 2 []=t := by
    funext q
    by_cases hq : q=2
    · subst q; simp [u,h2]
    · simp [u,Function.update_of_ne hq]
  have hp := parse_run lookup o j a n.val 0 (by omega) [] u (by simp [u]) f out
    (by simpa only [hu,Nat.zero_add] using hcont)
  let v := Function.update (Function.update t 2 w) 2 (false :: w)
  have hv : Function.update v 2 (unary n.val)=u := by simp [v,u]
  have hg := tag_run lookup o j a j.val (by omega) v n.val
    (by simpa [v,query,unary,List.append_assoc] using ho)
    (n.val+1+f) out (by simpa only [hv] using hp)
  have htag : (program lookup).run o (j.val+1+(n.val+1+f)+1)
      (.tagStart j a) (Function.update t 2 w) = some out := by
    rw [Program.run,program]
    exact hg
  have hcopy := (program lookup).copyRestore_run o
    (.copy j a 0) (.copy j a 1) (.copy j a 2) (.copy j a 3)
    (.copy j a 4) (.copy j a 5) (.copy j a 6) (.copy j a 7)
    (.tagStart j a) 0 1 2 (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl w t hw h1
    (j.val+1+(n.val+1+f)+1) out (by simpa only [h2,List.append_nil] using htag)
  have hcost : 5*w.length+j.val+n.val+6+f =
      (5*w.length+2+(j.val+1+(n.val+1+f)+1))+1 := by omega
  rw [hcost,Program.run,program]
  simp only [j.isLt,↓reduceDIte]
  dsimp only
  rw [h1]
  exact hcopy

theorem ready_run (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (values : Answers k b) (w : Word) (t : Tapes → Word)
    (hw : t 0=w) (h1 : t 1=[]) (h2 : t 2=[])
    (ho : ∀ j, o (query j.val w)=some (values j).val)
    (remaining : ℕ) (c : Fin (k+1)) (hc : c.val+remaining=k)
    (a : Answers k b) (ha : ∀ i, i.val<c.val → a i=values i) :
    ∃ f ≤ remaining*(5*w.length+k+b+6)+M+3,
      (program lookup).run o f (.ready c a) t = some (unary (lookup values).val) := by
  induction remaining generalizing c a with
  | zero =>
    have hck : c.val=k := by omega
    have he : a=values := by funext i; exact ha i (by have := i.isLt; omega)
    subst a
    refine ⟨(lookup values).val+3, by have := (lookup values).isLt; omega, ?_⟩
    rw [show (lookup values).val+3=((lookup values).val+2)+1 by omega,
      Program.run,program,dif_neg (by omega)]
    dsimp only
    rw [h1]
    exact emitStart_run lookup o (lookup values) t h2
  | succ r ih =>
    have hcl : c.val<k := by omega
    let j : Fin k := ⟨c.val,hcl⟩
    let a' := Function.update a j (values j)
    have ha' : ∀ i, i.val<(next j).val → a' i=values i := by
      intro i hi
      by_cases hij : i=j
      · subst i; simp [a']
      · have hne : i.val≠j.val := by intro he; apply hij; exact Fin.ext he
        have hi' : i.val<c.val := by dsimp [next,j] at hi hne; omega
        simpa [a',Function.update_of_ne hij] using ha i hi'
    obtain ⟨f,hf,hfrun⟩ := ih (next j) (by dsimp [next,j]; omega) a' ha'
    refine ⟨5*w.length+j.val+(values j).val+6+f, ?_, ?_⟩
    · have hj : j.val≤k := Nat.le_of_lt j.isLt
      have hn : (values j).val≤b := by have := (values j).isLt; omega
      rw [show (r+1)*(5*w.length+k+b+6) =
        r*(5*w.length+k+b+6)+(5*w.length+k+b+6) by exact Nat.succ_mul _ _]
      omega
    · exact step_run lookup o j a (values j) w t hw h1 h2 (ho j) f _ hfrun

/-- Fixed finite tables have a literal common-input oracle realization in linear
word fuel. The table and all oracle answer bounds are compile-time constants. -/
theorem program_run (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (values : Answers k b) (w : Word) (t : Tapes → Word)
    (hw : t 0=w) (h1 : t 1=[]) (h2 : t 2=[])
    (ho : ∀ j, o (query j.val w)=some (values j).val) :
    (program lookup).run o ((k*(k+b+11)+M+3)*(1+w.length))
      (.ready 0 (fun _ => 0)) t = some (unary (lookup values).val) := by
  obtain ⟨f,hf,hr⟩ := ready_run lookup o values w t hw h1 h2 ho k 0 (by simp)
    (fun _ => 0) (by intro i hi; simp only [Fin.val_zero] at hi; omega)
  have hbound : f ≤ (k*(k+b+11)+M+3)*(1+w.length) := by
    calc
      f ≤ k*(5*w.length+k+b+6)+M+3 := hf
      _ ≤ (k*(k+b+11)+M+3)*(1+w.length) := by
        have h5 : 5*w.length ≤ (k+b+11)*w.length :=
          Nat.mul_le_mul_right _ (by omega)
        have hs : 5*w.length+k+b+6 ≤ (k+b+11)*(1+w.length) := by
          rw [Nat.mul_add,Nat.mul_one]
          omega
        have hm := Nat.mul_le_mul_left k hs
        have hm' : M+3 ≤ (M+3)*(1+w.length) := by
          calc
            M+3 = (M+3)*1 := by omega
            _ ≤ (M+3)*(1+w.length) :=
              Nat.mul_le_mul_left (M+3) (show 1 ≤ 1+w.length by omega)
        calc
          k*(5*w.length+k+b+6)+M+3 ≤ k*((k+b+11)*(1+w.length))+(M+3) := by omega
          _ ≤ k*((k+b+11)*(1+w.length))+(M+3)*(1+w.length) := Nat.add_le_add_left hm' _
          _ = (k*(k+b+11)+M+3)*(1+w.length) := by
            rw [← Nat.mul_assoc,← Nat.add_mul]
            congr 1
  have hr' := (program lookup).run_mono o f
    ((k*(k+b+11)+M+3)*(1+w.length)-f) _ t _ hr
  have hsum : f+((k*(k+b+11)+M+3)*(1+w.length)-f) =
      (k*(k+b+11)+M+3)*(1+w.length) := Nat.add_sub_of_le hbound
  simpa only [hsum] using hr'

noncomputable def machine (lookup : Answers k b → Fin (M+1)) : Machine :=
  (program lookup).lower (.ready 0 (fun _ => 0)) 0

theorem machine_execute (lookup : Answers k b → Fin (M+1)) (o : Word → Option ℕ)
    (values : Answers k b) (w : Word)
    (ho : ∀ j, o (query j.val w)=some (values j).val) :
    (machine lookup).execute o ((k*(k+b+11)+M+3)*(1+w.length)) w =
      some (unary (lookup values).val) := by
  let t : Tapes → Word := Function.update (fun _ => []) 0 w
  have ht : t ∘ (indexAtZero (0 : Tapes)).symm = Function.update (fun _ => []) 0 w := by
    rw [← update_relabel]
    simp [Function.comp_def]
  have hl := (program lookup).lower_run (.ready 0 (fun _ => 0)) 0 o
    ((k*(k+b+11)+M+3)*(1+w.length)) (.ready 0 (fun _ => 0)) t
  rw [indexAtZero_apply,ht] at hl
  exact hl.trans (program_run lookup o values w t (by simp [t])
    (by simp [t]) (by simp [t]) ho)

/-- Semantic component witnesses plus common legal word encodings give a genuine
polynomial-time Turing reduction, rather than a cost annotation. -/
theorem polyTuringLe_lookup (A : CountingProblem) (B : Fin k → CountingProblem)
    (hB : ∀ i, Function.Injective (B i).encode)
    (f : ∀ i, A.Input → (B i).Input) (values : A.Input → Answers k b)
    (he : ∀ i x, (B i).encode (f i x)=A.encode x)
    (hv : ∀ i x, (B i).value (f i x)=(values x i).val)
    (lookup : Answers k b → Fin (M+1))
    (hlookup : ∀ x, (lookup (values x)).val=A.value x) :
    PolyTuringLe A (taggedFamily B) := by
  refine ⟨givesAnswers_of_injective _ (taggedFamily_encode_injective B hB),
    machine lookup,k*(k+b+11)+M+3,1,?_⟩
  intro x
  simp only [pow_one]
  rw [← hlookup x]
  apply machine_execute lookup _ (values x)
  intro i
  rw [standardOracle_taggedFamily B hB]
  exact (givesAnswers_of_injective (B i) (hB i) _ _).mpr ⟨f i x,he i x,hv i x⟩

inductive SingleState (tag : ℕ)
  | start
  | bits (r : Fin (tag+1))
  | halt
  deriving DecidableEq, Fintype

def singleProgram (tag : ℕ) : Program (SingleState tag) (Fin 1)
  | .start => .push 0 false (.bits ⟨tag,by omega⟩)
  | .bits r => if h : r.val=0 then .ask 0 .halt else
      .push 0 true (.bits ⟨r.val-1,by omega⟩)
  | .halt => .halt 0

theorem single_bits_run (tag : ℕ) (o : Word → Option ℕ) (r : ℕ)
    (hr : r<tag+1) (t : Fin 1 → Word) (n : ℕ)
    (ho : o (List.replicate r true ++ t 0)=some n) :
    (singleProgram tag).run o (r+2) (.bits ⟨r,hr⟩) t = some (unary n) := by
  induction r generalizing t with
  | zero =>
    have ho' : o (t 0)=some n := by simpa using ho
    simp [Program.run,singleProgram,ho']
  | succ r ih =>
    rw [show r+1+2=(r+2)+1 by omega,Program.run,singleProgram]
    simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,false_and,↓reduceDIte]
    have hr' : r+1-1=r := by omega
    simp only [hr']
    apply ih (by omega)
    simpa [List.replicate_succ',List.append_assoc] using ho

noncomputable def singleMachine (tag : ℕ) : Machine :=
  (singleProgram tag).lower .start 0

theorem singleMachine_execute (tag : ℕ) (o : Word → Option ℕ)
    (w : Word) (n : ℕ) (ho : o (query tag w)=some n) :
    (singleMachine tag).execute o (tag+3) w=some (unary n) := by
  let t : Fin 1 → Word := fun _ => w
  have ht : t ∘ (indexAtZero (0 : Fin 1)).symm = Function.update (fun _ => []) 0 w := by
    funext j
    have hj : j=0 := Fin.eq_zero j
    subst j
    simp [t]
  have hl := (singleProgram tag).lower_run .start 0 o (tag+3) .start t
  rw [indexAtZero_apply,ht] at hl
  apply hl.trans
  rw [show tag+3=(tag+2)+1 by omega,Program.run,singleProgram]
  apply single_bits_run
  simpa [t,query,unary,List.append_assoc] using ho

theorem polyTuringLe_projection (B : Fin k → CountingProblem)
    (hB : ∀ i, Function.Injective (B i).encode) (i : Fin k) :
    PolyTuringLe (B i) (taggedFamily B) := by
  refine ⟨givesAnswers_of_injective _ (taggedFamily_encode_injective B hB),
    singleMachine i.val,i.val+3,0,?_⟩
  intro x
  simp only [pow_zero,mul_one]
  apply singleMachine_execute
  rw [standardOracle_taggedFamily B hB]
  exact (givesAnswers_of_injective (B i) (hB i) _ _).mpr ⟨x,rfl,rfl⟩

def oneLookup (lookup : Fin (b+1) → Fin (M+1)) : Answers 1 b → Fin (M+1) :=
  fun a => lookup (a 0)

noncomputable def postMachine (lookup : Fin (b+1) → Fin (M+1)) : Machine :=
  (program (oneLookup lookup)).lower (.tag 0 (fun _ => 0) 0) 2

/-- One untagged oracle call followed by any fixed finite unary lookup. -/
theorem postMachine_execute (lookup : Fin (b+1) → Fin (M+1))
    (o : Word → Option ℕ) (w : Word) (n : Fin (b+1)) (ho : o w=some n.val) :
    (postMachine lookup).execute o (b+M+5) w=some (unary (lookup n).val) := by
  let t : Tapes → Word := Function.update (fun _ => []) 2 w
  let u := Function.update t 2 (unary n.val)
  let z := Function.update t 2 []
  let a : Answers 1 b := Function.update (fun _ => 0) 0 n
  have h1 : z 1=[] := by simp [z,t]
  have h2 : z 2=[] := by simp [z]
  have hlookup : oneLookup lookup a=lookup n := by simp [oneLookup,a]
  have hr : (program (oneLookup lookup)).run o ((lookup n).val+3)
      (.ready (next 0) a) z=some (unary (lookup n).val) := by
    rw [show (lookup n).val+3=((lookup n).val+2)+1 by omega,
      Program.run,program,dif_neg (by simp [next])]
    dsimp only
    rw [h1,hlookup]
    exact emitStart_run (oneLookup lookup) o (lookup n) z h2
  have hp := parse_run (oneLookup lookup) o 0 (fun _ => 0) n.val 0 (by omega)
    [] u (by simp [u]) ((lookup n).val+3) (unary (lookup n).val)
    (by simpa [u,z,a] using hr)
  have hg := tag_run (oneLookup lookup) o 0 (fun _ => 0) 0 (by decide) t n.val
    (by simpa [t] using ho) (n.val+1+((lookup n).val+3)) (unary (lookup n).val) hp
  have hg' : (program (oneLookup lookup)).run o (n.val+(lookup n).val+5)
      (.tag 0 (fun _ => 0) 0) t=some (unary (lookup n).val) := by
    have hc : 0+1+(n.val+1+((lookup n).val+3))=n.val+(lookup n).val+5 := by omega
    simpa only [hc] using hg
  have hb : n.val+(lookup n).val+5 ≤ b+M+5 := by
    have := n.isLt
    have := (lookup n).isLt
    omega
  have hpad := (program (oneLookup lookup)).run_mono o (n.val+(lookup n).val+5)
    ((b+M+5)-(n.val+(lookup n).val+5)) _ t _ hg'
  have hc : n.val+(lookup n).val+5+((b+M+5)-(n.val+(lookup n).val+5))=b+M+5 :=
    Nat.add_sub_of_le hb
  rw [hc] at hpad
  have ht : t ∘ (indexAtZero (2 : Tapes)).symm = Function.update (fun _ => []) 0 w := by
    rw [← update_relabel]
    simp [Function.comp_def]
  have hl := (program (oneLookup lookup)).lower_run (.tag 0 (fun _ => 0) 0) 2 o
    (b+M+5) (.tag 0 (fun _ => 0) 0) t
  rw [indexAtZero_apply,ht] at hl
  exact hl.trans hpad

theorem polyTuringLe_post (A B : CountingProblem)
    (hB : Function.Injective B.encode) (f : A.Input → B.Input)
    (he : ∀ x, B.encode (f x)=A.encode x)
    (values : A.Input → Fin (b+1)) (hv : ∀ x, B.value (f x)=(values x).val)
    (lookup : Fin (b+1) → Fin (M+1))
    (hlookup : ∀ x, (lookup (values x)).val=A.value x) : PolyTuringLe A B := by
  refine ⟨givesAnswers_of_injective B hB,postMachine lookup,b+M+5,0,?_⟩
  intro x
  simp only [pow_zero,mul_one]
  rw [← hlookup x]
  apply postMachine_execute lookup _ _ (values x)
  exact (givesAnswers_of_injective B hB _ _).mpr ⟨f x,he x,hv x⟩

theorem machine_execute_empty (lookup : Answers 0 b → Fin (M+1))
    (o : Word → Option ℕ) (w : Word) :
    (machine lookup).execute o ((M+3)*(1+w.length)) w =
      some (unary (lookup (fun i => Fin.elim0 i)).val) := by
  simpa only [Nat.zero_mul,Nat.zero_add] using
    machine_execute lookup o (fun i => Fin.elim0 i) w (fun i => Fin.elim0 i)

theorem taggedFamily_empty_oracle (B : Fin 0 → CountingProblem) (w : Word) :
    standardOracle (taggedFamily B) w=none := by
  unfold standardOracle
  split
  · next h => exact Fin.elim0 h.choose.1
  · rfl

@[simp] theorem taggedFamily_single_encode (B : Fin 1 → CountingProblem)
    (x : (B 0).Input) : (taggedFamily B).encode ⟨0,x⟩ = false :: (B 0).encode x := rfl

end CommonInput
end HomHardness

#print axioms HomHardness.CommonInput.machine_execute
#print axioms HomHardness.CommonInput.polyTuringLe_lookup
#print axioms HomHardness.CommonInput.polyTuringLe_projection
#print axioms HomHardness.CommonInput.polyTuringLe_post
#print axioms HomHardness.CommonInput.standardOracle_taggedFamily
#print axioms HomHardness.CommonInput.standardOracle_invalid_tag
#print axioms HomHardness.CommonInput.machine_execute_empty
#print axioms HomHardness.CommonInput.taggedFamily_empty_oracle
