import HomBlockToken

namespace HomHardness.Blocks
open Function
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

namespace Block
def seek (src ctr tmp : T) : Block T :=
  .loop ctr (.branch src .skip (.push tmp false) (.push tmp true))
    (.branch src .skip (.push tmp false) (.push tmp true))
end Block

/-- Pop a materialized unary address while moving exactly that many physical table bits. -/
theorem seek_exec (src ctr tmp : T) (hsc : src≠ctr) (hst : src≠tmp) (hct : ctr≠tmp)
    (left tail : Word) (s : Store T) (hs : s src=left++tail)
    (hc : s ctr=List.replicate left.length true) :
    Executes o (.seek src ctr tmp) s (3*left.length+1)
      (update (update (update s ctr []) src tail) tmp (left.reverse++s tmp)) := by
  induction left generalizing s with
  | nil =>
    have hh : update (update (update s ctr []) src tail) tmp (s tmp)=s := by
      funext j
      by_cases ha : j=src <;> by_cases hb : j=ctr <;> by_cases hd : j=tmp <;>
        (try subst j) <;> simp_all
    simpa [Block.seek,hh] using (Executes.done (o:=o)
      (a:=Block.branch src .skip (.push tmp false) (.push tmp true))
      (b:=Block.branch src .skip (.push tmp false) (.push tmp true)) hc)
  | cons bit left ih =>
    let s₀ := update s ctr (List.replicate left.length true)
    let s₁ := update s₀ src (left++tail)
    let s₂ := update s₁ tmp (bit::s tmp)
    have hsrc : s₀ src=bit::(left++tail) := by simpa [s₀,hsc] using hs
    have htmp : s₁ tmp=s tmp := by simp [s₁,s₀,Ne.symm hst,Ne.symm hct]
    have hp : Executes o (.push tmp bit) s₁ 1 s₂ := by
      simpa [s₂,htmp] using (Executes.push (o:=o) tmp bit s₁)
    have hb : Executes o (.branch src .skip (.push tmp false) (.push tmp true)) s₀ 2 s₂ := by
      cases bit with
      | false => exact Executes.zero hsrc hp
      | true => exact Executes.one hsrc hp
    have hr := ih s₂ (by simp [s₂,s₁,hst]) (by simp [s₂,s₁,s₀,hct,Ne.symm hsc])
    have hn : s ctr=true::List.replicate left.length true := by
      simpa [List.replicate_succ] using hc
    have ht := Executes.loopOne (o:=o) hn hb hr
    have hout : update (update (update s₂ ctr []) src tail) tmp (left.reverse++s₂ tmp) =
        update (update (update s ctr []) src tail) tmp ((bit::left).reverse++s tmp) := by
      funext j
      by_cases ha : j=src <;> by_cases hb : j=ctr <;> by_cases hd : j=tmp <;>
        (try subst j) <;> simp_all [s₂,s₁,s₀,Ne.symm hsc,Ne.symm hst,Ne.symm hct,
          List.append_assoc]
    rw [←hout]
    convert ht using 1
    simp [Block.seek]
    omega

namespace Block
/-- Materialized unary index, one physical cell update, and the old bit on a separate stack. -/
def indexed (src ctr tmp flag out : T) (f : Bool → Bool) : Block T :=
  .seq (.token src ctr flag)
    (.seq (.seek src ctr tmp)
      (.branch src .skip
        (.seq (.push src (f false)) (.seq (.push out false) (.move tmp src)))
        (.seq (.push src (f true)) (.seq (.push out true) (.move tmp src)))))
end Block

theorem indexed_exec (src ctr tmp flag out : T)
    (hsc : src≠ctr) (hst : src≠tmp) (hsf : src≠flag) (hso : src≠out)
    (hct : ctr≠tmp) (hcf : ctr≠flag) (hco : ctr≠out)
    (htf : tmp≠flag) (hto : tmp≠out) (hfo : flag≠out)
    (f : Bool → Bool) (left right : Word) (bit : Bool) (s : Store T)
    (hs : s src=unary left.length ++ (left ++ bit::right))
    (hc : s ctr=[]) (ht : s tmp=[]) (hf : s flag=[]) :
    Executes o (.indexed src ctr tmp flag out f) s (9*left.length+10)
      (update (update s src (left++f bit::right)) out (bit::s out)) := by
  let s₁ := update (update s src (left++bit::right)) ctr (List.replicate left.length true)
  have h₁ : Executes o (.token src ctr flag) s (4*left.length+5) s₁ := by
    simpa [s₁,hc] using token_exec (o:=o) src ctr flag hsc hsf hcf left.length
      (left++bit::right) s hs hf
  let s₂ := update (update (update s₁ ctr []) src (bit::right)) tmp left.reverse
  have h₂ : Executes o (.seek src ctr tmp) s₁ (3*left.length+1) s₂ := by
    simpa [s₂,s₁,ht,Ne.symm hct,Ne.symm hst] using
      seek_exec (o:=o) src ctr tmp hsc hst hct left (bit::right) s₁
        (by simp [s₁,hsc]) (by simp [s₁])
  let s₃ := update s₂ src right
  let s₄ := update s₃ src (f bit::right)
  let s₅ := update s₄ out (bit::s out)
  have hp₁ : Executes o (.push src (f bit)) s₃ 1 s₄ := by
    simpa [s₄,s₃] using Executes.push (o:=o) src (f bit) s₃
  have ho : s₄ out=s out := by
    simp [s₄,s₃,s₂,s₁,Ne.symm hso,Ne.symm hco,Ne.symm hto]
  have hp₂ : Executes o (.push out bit) s₄ 1 s₅ := by
    simpa [s₅,ho] using Executes.push (o:=o) out bit s₄
  have hm := move_exec (o:=o) tmp src (Ne.symm hst) left.reverse s₅
    (by simp [s₅,s₄,s₃,s₂,hto,Ne.symm hst])
  have hout : update (update s₅ tmp []) src (left.reverse.reverse++s₅ src) =
      update (update s src (left++f bit::right)) out (bit::s out) := by
    funext j
    by_cases ha : j=src <;> by_cases hb : j=ctr <;> by_cases hd : j=tmp <;>
      by_cases he : j=flag <;> by_cases hg : j=out <;> (try subst j) <;>
        simp_all [s₅,s₄,s₃,s₂,s₁,Ne.symm hsc,Ne.symm hst,Ne.symm hsf,Ne.symm hso,
          Ne.symm hct,Ne.symm hcf,Ne.symm hco,Ne.symm htf,Ne.symm hto,Ne.symm hfo]
  rw [hout] at hm
  have hb := Executes.seq hp₁ (Executes.seq hp₂ hm)
  have hs₂ : s₂ src=bit::right := by simp [s₂,hst]
  have hbranch : Executes o
      (.branch src .skip
        (.seq (.push src (f false)) (.seq (.push out false) (.move tmp src)))
        (.seq (.push src (f true)) (.seq (.push out true) (.move tmp src))))
      s₂ (2*left.length+4)
      (update (update s src (left++f bit::right)) out (bit::s out)) := by
    cases bit with
    | false =>
      have hh := Executes.zero (o:=o) (a:=Block.skip)
        (c:=Block.seq (.push src (f true)) (.seq (.push out true) (.move tmp src))) hs₂ hb
      convert hh using 1
      simp
      omega
    | true =>
      have hh := Executes.one (o:=o) (a:=Block.skip)
        (b:=Block.seq (.push src (f false)) (.seq (.push out false) (.move tmp src))) hs₂ hb
      convert hh using 1
      simp
      omega
  have hh := Executes.seq h₁ (Executes.seq h₂ hbranch)
  convert hh using 1
  omega

namespace Block
def cell (src ctr tmp out : T) (f : Bool → Bool) : Block T :=
  .seq (.seek src ctr tmp)
    (.branch src .skip
      (.seq (.push src (f false)) (.seq (.push out false) (.move tmp src)))
      (.seq (.push src (f true)) (.seq (.push out true) (.move tmp src))))
end Block

theorem cell_exec (src ctr tmp out : T)
    (hsc : src≠ctr) (hst : src≠tmp) (hso : src≠out)
    (hct : ctr≠tmp) (hco : ctr≠out)
    (hto : tmp≠out)
    (f : Bool → Bool) (left right : Word) (bit : Bool) (s : Store T)
    (hs : s src=left ++ bit::right)
    (hc : s ctr=List.replicate left.length true) (ht : s tmp=[]) :
    Executes o (.cell src ctr tmp out f) s (5*left.length+5)
      (update (update (update s ctr []) src (left++f bit::right)) out (bit::s out)) := by
  let s₂ := update (update (update s ctr []) src (bit::right)) tmp left.reverse
  have h₂ : Executes o (.seek src ctr tmp) s (3*left.length+1) s₂ := by
    simpa [s₂,ht] using
      seek_exec (o:=o) src ctr tmp hsc hst hct left (bit::right) s
        hs hc
  let s₃ := update s₂ src right
  let s₄ := update s₃ src (f bit::right)
  let s₅ := update s₄ out (bit::s out)
  have hp₁ : Executes o (.push src (f bit)) s₃ 1 s₄ := by
    simpa [s₄,s₃] using Executes.push (o:=o) src (f bit) s₃
  have ho : s₄ out=s out := by
    simp [s₄,s₃,s₂,Ne.symm hso,Ne.symm hco,Ne.symm hto]
  have hp₂ : Executes o (.push out bit) s₄ 1 s₅ := by
    simpa [s₅,ho] using Executes.push (o:=o) out bit s₄
  have hm := move_exec (o:=o) tmp src (Ne.symm hst) left.reverse s₅
    (by simp [s₅,s₄,s₃,s₂,hto,Ne.symm hst])
  have hout : update (update s₅ tmp []) src (left.reverse.reverse++s₅ src) =
      update (update (update s ctr []) src (left++f bit::right)) out (bit::s out) := by
    funext j
    by_cases ha : j=src <;> by_cases hb : j=ctr <;> by_cases hd : j=tmp <;>
      by_cases hg : j=out <;> (try subst j) <;>
        simp_all [s₅,s₄,s₃,s₂,Ne.symm hsc,Ne.symm hst,Ne.symm hso,
          Ne.symm hct,Ne.symm hco,Ne.symm hto]
  rw [hout] at hm
  have hb := Executes.seq hp₁ (Executes.seq hp₂ hm)
  have hs₂ : s₂ src=bit::right := by simp [s₂,hst]
  have hbranch : Executes o
      (.branch src .skip
        (.seq (.push src (f false)) (.seq (.push out false) (.move tmp src)))
        (.seq (.push src (f true)) (.seq (.push out true) (.move tmp src))))
      s₂ (2*left.length+4)
      (update (update (update s ctr []) src (left++f bit::right)) out (bit::s out)) := by
    cases bit with
    | false =>
      have hh := Executes.zero (o:=o) (a:=Block.skip)
        (c:=Block.seq (.push src (f true)) (.seq (.push out true) (.move tmp src))) hs₂ hb
      convert hh using 1
      simp
      omega
    | true =>
      have hh := Executes.one (o:=o) (a:=Block.skip)
        (b:=Block.seq (.push src (f false)) (.seq (.push out false) (.move tmp src))) hs₂ hb
      convert hh using 1
      simp
      omega
  have hh := Executes.seq h₂ hbranch
  convert hh using 1
  omega

/-- The actual finite-control machine receives a unary address followed by the bit table. -/
noncomputable def indexedMachine (f : Bool → Bool) : Machine :=
  (Block.indexed (0:Fin 5) 1 2 3 4 f).machine 0 0

noncomputable def indexedReadMachine : Machine :=
  (Block.indexed (0:Fin 5) 1 2 3 4 id).machine 0 4

theorem indexedMachine_execute (o : Word → Option ℕ) (f : Bool → Bool)
    (left right : Word) (bit : Bool) :
    (indexedMachine f).execute o (9*left.length+11)
      (unary left.length ++ (left++bit::right)) = some (left++f bit::right) := by
  let s : Store (Fin 5) := update (fun _=>[]) 0
    (unary left.length ++ (left++bit::right))
  have hh := indexed_exec (o:=o) (0:Fin 5) 1 2 3 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) f left right bit s
    (by simp [s]) (by simp [s]) (by simp [s]) (by simp [s])
  have hm := hh.machine (inp:=0) (out:=0)
  simpa [indexedMachine,s,Nat.add_assoc] using hm

theorem indexedReadMachine_execute (o : Word → Option ℕ)
    (left right : Word) (bit : Bool) :
    indexedReadMachine.execute o (9*left.length+11)
      (unary left.length ++ (left++bit::right)) = some [bit] := by
  let s : Store (Fin 5) := update (fun _=>[]) 0
    (unary left.length ++ (left++bit::right))
  have hh := indexed_exec (o:=o) (0:Fin 5) 1 2 3 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) id left right bit s
    (by simp [s]) (by simp [s]) (by simp [s]) (by simp [s])
  have hm := hh.machine (inp:=0) (out:=4)
  simpa [indexedReadMachine,s,Nat.add_assoc] using hm

theorem indexedMachine_linear (left right : Word) (bit : Bool) :
    9*left.length+11 ≤ 9*(unary left.length ++ (left++bit::right)).length+11 := by
  simp [unary]

namespace Block
/-- Consume two Boolean registers and select one of four finite pieces of code. -/
def select2 (t:T) (body : Bool → Bool → Block T) : Block T :=
  .branch t .skip
    (.branch t .skip (body false false) (body true false))
    (.branch t .skip (body false true) (body true true))
end Block

theorem select2_exec (t:T) (body : Bool → Bool → Block T)
    (a b:Bool) (tail:Word) (s v:Store T) (n:ℕ)
    (hs:s t=b::a::tail)
    (h:Executes o (body a b) (update s t tail) n v) :
    Executes o (.select2 t body) s (2+n) v := by
  have hh : update (update s t (a::tail)) t tail = update s t tail := by
    funext j; by_cases hj:j=t <;> simp [hj]
  rw [←hh] at h
  have hn : 2+n=1+(1+n) := by omega
  rw [hn]
  unfold Block.select2
  cases b <;> cases a
  · exact Executes.zero hs (Executes.zero (by simp) h)
  · exact Executes.zero hs (Executes.one (by simp) h)
  · exact Executes.one hs (Executes.zero (by simp) h)
  · exact Executes.one hs (Executes.one (by simp) h)

namespace Block
def pathCell : Block (Fin 7) :=
  .seq (.cell 0 1 4 6 id) (.seq (.cell 0 2 4 6 id)
    (.select2 6 (fun a b=>.cell 0 3 4 6 (fun z=>z || (a && b)))))
end Block

/-- A physical Warshall cell update from three materialized unary-address stacks.
The table itself remains on stack0; there is no arbitrary graph lookup instruction. -/
theorem pathCell_exec (o : Word → Option ℕ) (s : Store (Fin 7))
    (w li ri lj rj lk rk:Word) (a b c:Bool)
    (hi:w=li++a::ri) (hj:w=lj++b::rj) (hk:w=lk++c::rk)
    (hs:s 0=w) (h₁:s 1=List.replicate li.length true)
    (h₂:s 2=List.replicate lj.length true) (h₃:s 3=List.replicate lk.length true)
    (h₄:s 4=[]) :
    ∃ v, Executes o Block.pathCell s (5*(li.length+lj.length+lk.length)+17) v ∧
      v 0=lk++(c || (a && b))::rk := by
  let s₁ := update (update (update s 1 []) 0 w) 6 (a::s 6)
  have he₁ : Executes o (.cell (0:Fin 7) 1 4 6 id) s (5*li.length+5) s₁ := by
    simpa only [id_eq,←hi] using cell_exec (o:=o) (0:Fin 7) 1 4 6 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) id li ri a s
      (hs.trans hi) h₁ h₄
  let s₂ := update (update (update s₁ 2 []) 0 w) 6 (b::s₁ 6)
  have he₂ : Executes o (.cell (0:Fin 7) 2 4 6 id) s₁ (5*lj.length+5) s₂ := by
    simpa only [id_eq,←hj] using cell_exec (o:=o) (0:Fin 7) 2 4 6 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) id lj rj b s₁
      (by simp [s₁,hj]) (by simp [s₁,h₂]) (by simp [s₁,h₄])
  let s₃ := update s₂ 6 (s 6)
  let v := update (update (update s₃ 3 []) 0 (lk++(c || (a&&b))::rk)) 6 (c::s₃ 6)
  have he₃ : Executes o (.cell (0:Fin 7) 3 4 6 (fun z=>z || (a&&b))) s₃
      (5*lk.length+5) v :=
    cell_exec (o:=o) (0:Fin 7) 3 4 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ lk rk c s₃
      (by simp [s₃,s₂,hk]) (by simp [s₃,s₂,s₁,h₃])
      (by simp [s₃,s₂,s₁,h₄])
  have hd : Executes o
      (.select2 (6:Fin 7) (fun a b=>.cell 0 3 4 6 (fun z=>z || (a&&b)))) s₂
      (2+(5*lk.length+5)) v := by
    exact select2_exec 6 _ a b (s 6) s₂ v _ (by simp [s₂,s₁]) he₃
  have he := Executes.seq he₁ (Executes.seq he₂ hd)
  refine ⟨v,?_,?_⟩
  · convert he using 1
    omega
  · simp [v]

namespace Block
def pathStep : Block (Fin 7) :=
  .seq (.token 0 1 5) (.seq (.token 0 2 5) (.seq (.token 0 3 5) .pathCell))
end Block

noncomputable def pathMachine : Machine := Block.pathStep.machine 0 0

/-- Actual accepted-word trace: three unary indices and the complete raw bit table. -/
theorem pathMachine_execute (o : Word → Option ℕ)
    (w li ri lj rj lk rk:Word) (a b c:Bool)
    (hi:w=li++a::ri) (hj:w=lj++b::rj) (hk:w=lk++c::rk) :
    pathMachine.execute o (9*(li.length+lj.length+lk.length)+33)
      (unary li.length ++ (unary lj.length ++ (unary lk.length ++ w))) =
      some (lk++(c || (a&&b))::rk) := by
  let s : Store (Fin 7) := update (fun _=>[]) 0
    (unary li.length ++ (unary lj.length ++ (unary lk.length ++ w)))
  let s₁ := update (update s 0 (unary lj.length ++ (unary lk.length ++ w)))
    1 (List.replicate li.length true)
  have h₁ : Executes o (.token (0:Fin 7) 1 5) s (4*li.length+5) s₁ := by
    simpa [s₁,s] using token_exec (o:=o) (0:Fin 7) 1 5 (by decide) (by decide)
      (by decide) li.length _ s (by simp [s]) (by simp [s])
  let s₂ := update (update s₁ 0 (unary lk.length ++ w)) 2 (List.replicate lj.length true)
  have h₂ : Executes o (.token (0:Fin 7) 2 5) s₁ (4*lj.length+5) s₂ := by
    simpa [s₂,s₁,s] using token_exec (o:=o) (0:Fin 7) 2 5 (by decide) (by decide)
      (by decide) lj.length _ s₁ (by simp [s₁]) (by simp [s₁,s])
  let s₃ := update (update s₂ 0 w) 3 (List.replicate lk.length true)
  have h₃ : Executes o (.token (0:Fin 7) 3 5) s₂ (4*lk.length+5) s₃ := by
    simpa [s₃,s₂,s₁,s] using token_exec (o:=o) (0:Fin 7) 3 5 (by decide) (by decide)
      (by decide) lk.length _ s₂ (by simp [s₂]) (by simp [s₂,s₁,s])
  obtain ⟨v,hv,hout⟩ := pathCell_exec o s₃ w li ri lj rj lk rk a b c hi hj hk
    (by simp [s₃]) (by simp [s₃,s₂,s₁]) (by simp [s₃,s₂])
    (by simp [s₃]) (by simp [s₃,s₂,s₁,s])
  have hh := Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ hv))
  have he : Executes o Block.pathStep s (9*(li.length+lj.length+lk.length)+32) v := by
    convert hh using 1
    omega
  have hm := he.machine (inp:=0) (out:=0)
  simpa only [←hout,pathMachine,Nat.add_assoc] using hm

theorem pathMachine_linear (w li lj lk:Word) :
    9*(li.length+lj.length+lk.length)+33 ≤
      9*(unary li.length ++ (unary lj.length ++ (unary lk.length ++ w))).length+33 := by
  simp [unary]
  omega

/-- Every in-bounds triple is accepted, including repeated addresses and the first/last cell. -/
theorem pathMachine_indexed (o : Word → Option ℕ) (w:Word) (i j k:Fin w.length) :
    pathMachine.execute o (9*(i.val+j.val+k.val)+33)
      (unary i.val ++ (unary j.val ++ (unary k.val ++ w))) =
      some (w.set k.val (w[k.val] || (w[i.val] && w[j.val]))) := by
  have decomp (q:Fin w.length) :
      w=w.take q.val ++ w[q.val]::w.drop (q.val+1) := by
    rw [←List.drop_eq_getElem_cons q.isLt]
    exact (List.take_append_drop q.val w).symm
  have he := pathMachine_execute o w (w.take i.val) (w.drop (i.val+1))
    (w.take j.val) (w.drop (j.val+1)) (w.take k.val) (w.drop (k.val+1))
    w[i.val] w[j.val] w[k.val] (decomp i) (decomp j) (decomp k)
  simpa [List.length_take,Nat.min_eq_left (Nat.le_of_lt i.isLt),
    Nat.min_eq_left (Nat.le_of_lt j.isLt),Nat.min_eq_left (Nat.le_of_lt k.isLt),
    List.set_eq_take_append_cons_drop,k.isLt] using he
end HomHardness.Blocks





#print axioms HomHardness.Blocks.seek_exec

#print axioms HomHardness.Blocks.cell_exec
#print axioms HomHardness.Blocks.indexedMachine_execute
#print axioms HomHardness.Blocks.indexedReadMachine_execute

#print axioms HomHardness.Blocks.pathCell_exec

#print axioms HomHardness.Blocks.pathMachine_execute
#print axioms HomHardness.Blocks.pathMachine_linear

#print axioms HomHardness.Blocks.pathMachine_indexed
