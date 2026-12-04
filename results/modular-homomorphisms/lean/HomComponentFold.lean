import HomParserFrame
import HomParityItems
set_option maxRecDepth 8192
namespace HomPhysicalFold
open HomExplicitSAT HomHardness HomHardness.Blocks Function HomRelCode HomTransfer HomPhysicalParity

def parseBank (i:Fin 5):Fin 7:=![1,3,4,5,6] i
def foldBank (i:Fin 4):Fin 7:=![0,1,2,3] i
theorem parseBank_inj:Injective parseBank:=by decide
theorem foldBank_inj:Injective foldBank:=by decide

def component (F:Transition q h):Block (Fin 7):=
  .seq (HomGraphRowScan.parse.reindex parseBank) ((run F).reindex foldBank)

def componentCost (F:Transition q h) (g:Pins simpleGraphSignature h)
    (a:Fin g.query.vertices) (r:Fin q):ℕ:=
  4*g.query.vertices+4*(g.query.rows ()).length+HomGraphRowScan.cost (g.query.rows ())+10+
    runCost F r (items g a)

/-- The fold reads the pin section of the actual original encoding.
Graph row multiplicities, either orientation and loops are all accepted. -/
theorem component_exec (o:Word→Option ℕ) (F:Transition q h)
    (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices) (r:Fin q)
    (s:Store (Fin 7)) (h0:s 0=result (g.query.rows ()) a) (h1:s 1=g.encode [()])
    (h2:s 2=unary r.val) (h3:s 3=[]) (h4:s 4=[]) (h5:s 5=[]) (h6:s 6=[]) :
    Executes o (component F) s (componentCost F g a r)
      (update (update (update (update s 3 []) 0 []) 1 [])
        2 (unary ((items g a).foldl (advance F) r).val)):=by
  let ps:Store (Fin 5):=s∘parseBank
  have hp:=HomGraphRowScan.parse_frame o g ps
    (by simpa[ps,parseBank] using h1) (by simpa[ps,parseBank] using h3)
    (by simpa[ps,parseBank] using h4) (by simpa[ps,parseBank] using h5)
    (by simpa[ps,parseBank] using h6)
  have hpf:=hp.reindex parseBank parseBank_inj s
  have start:extend parseBank ps s=s:=extend_eq_of_frame parseBank s ps (fun _=>rfl)
  rw[←extend_update parseBank parseBank_inj,←extend_update parseBank parseBank_inj,start] at hpf
  let u:=update (update s 1 ((List.ofFn g.fixAt).flatMap optCode))
    3 (List.replicate g.query.vertices true)
  have hu:Executes o (HomGraphRowScan.parse.reindex parseBank) s
      (4*g.query.vertices+4*(g.query.rows ()).length+HomGraphRowScan.cost (g.query.rows ())+10) u:=by
    simpa[u,parseBank] using hpf
  let fs:Store (Fin 4):=u∘foldBank
  have hf:=run_exec o F (items g a) r [] [] fs
    (by simpa[fs,foldBank,u,items_parity] using h0)
    (by simp[fs,foldBank,u,items_pins])
    (by simp[fs,foldBank,u,h2])
    (by simp[fs,foldBank,u,items_length])
  have hff:=hf.reindex foldBank foldBank_inj u
  have startf:extend foldBank fs u=u:=extend_eq_of_frame foldBank u fs (fun _=>rfl)
  rw[←extend_update foldBank foldBank_inj,←extend_update foldBank foldBank_inj,
    ←extend_update foldBank foldBank_inj,←extend_update foldBank foldBank_inj,startf] at hff
  have he:=Executes.seq hu hff
  have ht:update (update (update (update u (foldBank 3) []) (foldBank 0) []) (foldBank 1) [])
        (foldBank 2) (unary ((items g a).foldl (advance F) r).val)=
      update (update (update (update s 3 []) 0 []) 1 [])
        2 (unary ((items g a).foldl (advance F) r).val):=by
    funext j; fin_cases j <;> simp[foldBank,u]
  rw[ht] at he
  simpa[component,componentCost] using he

theorem componentCost_quadratic (F:Transition q h) (g:Pins simpleGraphSignature h)
    (a:Fin g.query.vertices) (r:Fin q):
    componentCost F g a r≤(2*q+h+60)*(1+(g.encode [()]).length)^2:=by
  have hs:=input_size_le [()] g
  have hr:rowCount [()] g.query.rows=(g.query.rows ()).length:=by simp[rowCount]
  rw[hr] at hs
  have hn:g.query.vertices≤(g.encode [()]).length:=by omega
  have hm:(g.query.rows ()).length≤(g.encode [()]).length:=by omega
  have hc:=HomGraphRowScan.cost_le (g.query.rows ())
  have hf:=runCost_linear F r (items g a)
  rw[items_length] at hf
  dsimp[componentCost]
  have hnm:=Nat.mul_le_mul hn hm
  have hh:1≤(1+(g.encode [()]).length)^2:=by nlinarith
  have hlin:(g.encode [()]).length≤(1+(g.encode [()]).length)^2:=by nlinarith
  nlinarith
end HomPhysicalFold
#print axioms HomPhysicalFold.component_exec
#print axioms HomPhysicalFold.componentCost_quadratic
