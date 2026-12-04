import HomBlockWorkspace
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace HomPhysicalFold
open HomExplicitSAT HomHardness HomHardness.Blocks Function HomRelCode HomTransfer HomPhysicalParity

def parityBank (i:Fin 16):Fin 21:=⟨i.val,by omega⟩
def componentBank (i:Fin 7):Fin 21:=![0,5,16,17,18,19,20] i
theorem parityBank_inj:Injective parityBank:=by
  intro i j h
  exact Fin.ext (show i.val=j.val from congrArg (fun x:Fin 21=>x.val) h)
theorem componentBank_inj:Injective componentBank:=by decide

def parityFold (F:Transition q h) (r:Fin q):Block (Fin 21):=
  .seq (algorithm.reindex parityBank)
    (.seq (.literal 16 (unary r.val)) ((component F).reindex componentBank))

noncomputable def parityFoldMachine (F:Transition q h) (r:Fin q):Machine:=
  (parityFold F r).machine 1 16

theorem parityFold_exec (o:Word→Option ℕ) (F:Transition q h)
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) (r:Fin q):
    ∃t:Store (Fin 21),Executes o (parityFold F r)
      (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()]))
      (cost g a-1+(r.val+2+componentCost F g a r)) t ∧
      t 16=unary ((items g a).foldl (advance F) r).val:=by
  obtain ⟨v,hv,h0,h5⟩:=algorithm_encode o g a
  let s:Store (Fin 21):=update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])
  let w:Store (Fin 21):=extend parityBank v s
  have hp:=hv.reindex parityBank parityBank_inj s
  have hinit:extend parityBank
      (update (fun _=>[]) 1 (unary (2*a.val)++g.encode [()])) s=s:=by
    apply extend_eq_of_frame
    intro i
    by_cases hi:i=1
    · subst i; rfl
    · have he:parityBank i≠1:=by
        intro hh
        apply hi
        apply Fin.ext
        simpa[parityBank] using congrArg Fin.val hh
      simp[s,hi,he]
  rw[hinit] at hp
  have h16:w 16=[]:=by
    exact extend_apply' _ _ _ (by intro h; obtain ⟨i,hi⟩:=h; have hh:=congrArg Fin.val hi; have hn:=i.isLt; dsimp[parityBank] at hh; omega)
  have h17:w 17=[]:=by
    exact extend_apply' _ _ _ (by intro h; obtain ⟨i,hi⟩:=h; have hh:=congrArg Fin.val hi; have hn:=i.isLt; dsimp[parityBank] at hh; omega)
  have h18:w 18=[]:=by
    exact extend_apply' _ _ _ (by intro h; obtain ⟨i,hi⟩:=h; have hh:=congrArg Fin.val hi; have hn:=i.isLt; dsimp[parityBank] at hh; omega)
  have h19:w 19=[]:=by
    exact extend_apply' _ _ _ (by intro h; obtain ⟨i,hi⟩:=h; have hh:=congrArg Fin.val hi; have hn:=i.isLt; dsimp[parityBank] at hh; omega)
  have h20:w 20=[]:=by
    exact extend_apply' _ _ _ (by intro h; obtain ⟨i,hi⟩:=h; have hh:=congrArg Fin.val hi; have hn:=i.isLt; dsimp[parityBank] at hh; omega)
  have hw0:w 0=result (g.query.rows ()) a:=by
    change extend parityBank v s (parityBank 0)=_
    simpa[parityBank_inj.extend_apply] using h0
  have hw5:w 5=g.encode [()]:=by
    change extend parityBank v s (parityBank 5)=_
    simpa[parityBank_inj.extend_apply] using h5
  let u:=update w 16 (unary r.val)
  have hl:Executes o (.literal (16:Fin 21) (unary r.val)) w (r.val+2) u:=by
    simpa[u,unary,h16] using literal_exec (o:=o) w (16:Fin 21) (unary r.val)
  let cs:Store (Fin 7):=u∘componentBank
  have hc:=component_exec o F g a r cs
    (by simpa[cs,componentBank,u] using hw0)
    (by simpa[cs,componentBank,u] using hw5)
    (by simp[cs,componentBank,u])
    (by simp[cs,componentBank,u,h17])
    (by simp[cs,componentBank,u,h18])
    (by simp[cs,componentBank,u,h19])
    (by simp[cs,componentBank,u,h20])
  have hcf:=hc.reindex componentBank componentBank_inj u
  have hstart:extend componentBank cs u=u:=extend_eq_of_frame componentBank u cs (fun _=>rfl)
  rw[hstart] at hcf
  refine ⟨_,Executes.seq hp (Executes.seq hl hcf),?_⟩
  change extend componentBank _ u (componentBank 2)=_
  simp[componentBank_inj.extend_apply]

theorem parityFoldMachine_encode (o:Word→Option ℕ) (F:Transition q h)
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) (r:Fin q):
    (parityFoldMachine F r).execute o
      (cost g a-1+(r.val+2+componentCost F g a r)+1)
      (unary (2*a.val)++g.encode [()])=
      some (unary ((items g a).foldl (advance F) r).val):=by
  obtain ⟨t,ht,ho⟩:=parityFold_exec o F g a r
  simpa[parityFoldMachine,ho] using ht.machine (inp:=1) (out:=16)
end HomPhysicalFold
#print axioms HomPhysicalFold.parityFoldMachine_encode
