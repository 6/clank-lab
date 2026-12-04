import HomComponentFold
set_option maxRecDepth 8192
namespace HomHardness.Blocks
open Function
variable {T:Type} [DecidableEq T]
def NoAsk:Block T→Prop
  | .skip | .push ..=>True
  | .query ..=>False
  | .seq a b=>NoAsk a ∧ NoAsk b
  | .branch _ a b c=>NoAsk a ∧ NoAsk b ∧ NoAsk c
  | .loop _ a b=>NoAsk a ∧ NoAsk b

theorem pop_length (s:Store T) (src:T) (bit:Bool) (tail:Word)
    (hs:s src=bit::tail) (i:T):(update s src tail i).length≤(s i).length:=by
  by_cases h:i=src
  · subst i; simp[hs]
  · simp[h]

theorem Executes.tape_bound {o:Word→Option ℕ} {c:Block T} {s:Store T} {n:ℕ} {t:Store T}
    (he:Executes o c s n t) (hf:NoAsk c) :
    ∀i,(t i).length≤(s i).length+n:=by
  induction he with
  | skip s=>intro i; simp
  | push dst bit s=>
    intro i
    by_cases h:i=dst
    · subst i; simp
    · simp[h]
  | query=>exact False.elim hf
  | seq ha hb ia ib=>
    intro i
    have h₁:=ia hf.1 i
    have h₂:=ib hf.2 i
    omega
  | empty ht he ih=>
    intro i; have hh:=ih hf.1 i; omega
  | zero ht he ih=>
    intro i; have hh:=ih hf.2.1 i; have hp:=pop_length _ _ _ _ ht i; omega
  | one ht he ih=>
    intro i; have hh:=ih hf.2.2 i; have hp:=pop_length _ _ _ _ ht i; omega
  | done=>intro i; omega
  | loopZero ht ha hb ia ib=>
    intro i
    have h₁:=ia hf.1 i
    have h₂:=ib hf i
    have hp:=pop_length _ _ _ _ ht i
    omega
  | loopOne ht ha hb ia ib=>
    intro i
    have h₁:=ia hf.2 i
    have h₂:=ib hf i
    have hp:=pop_length _ _ _ _ ht i
    omega

def clear (ts:List T):Block T:=
  ts.foldr (fun i rest=>.seq (.erase i) rest) .skip
def cleared (ts:List T) (s:Store T):Store T:=fun i=>if i∈ts then [] else s i

theorem clear_exec (o:Word→Option ℕ) (ts:List T) (s:Store T) (M:ℕ)
    (hs:∀i∈ts,(s i).length≤M):
    ∃time≤ts.length*(2*M+1)+1,Executes o (clear ts) s time (cleared ts s):=by
  induction ts generalizing s with
  | nil=>exact ⟨1,by simp,by simpa[clear,cleared] using Executes.skip (o:=o) s⟩
  | cons i ts ih=>
    let u:=update s i []
    have h₁:=erase_exec (o:=o) i (s i) s rfl
    have hu:∀j∈ts,(u j).length≤M:=by
      intro j hj
      by_cases h:j=i
      · subst j; simp[u]
      · simpa[u,h] using hs j (by simp[hj])
    obtain ⟨time,ht,h₂⟩:=ih u hu
    have he:=Executes.seq h₁ h₂
    have hout:cleared ts u=cleared (i::ts) s:=by
      funext j
      by_cases h:j=i
      · subst j; simp[cleared,u]
      · by_cases hj:j∈ts <;> simp[cleared,u,h,hj]
    rw[hout] at he
    refine ⟨2*(s i).length+1+time,?_,?_⟩
    · have hi:=hs i (by simp)
      simp only[List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simpa[clear] using he

omit [DecidableEq T] in
theorem NoAsk.erase (i:T):NoAsk (Block.erase i):=by trivial
omit [DecidableEq T] in
theorem NoAsk.clear (ts:List T):NoAsk (clear ts):=by
  induction ts with
  | nil=>trivial
  | cons i ts ih=>exact ⟨NoAsk.erase i,ih⟩
end HomHardness.Blocks
#print axioms HomHardness.Blocks.Executes.tape_bound
#print axioms HomHardness.Blocks.clear_exec
