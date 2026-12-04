import HomFiniteFoldLoop
import HomBlockFrame
set_option maxRecDepth 8192
namespace HomGraphRowScan
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.Blocks Function

theorem parse_frame (o:Word→Option ℕ) {h:ℕ} (g:Pins simpleGraphSignature h)
    (s:Store (Fin 5)) (hs:s 0=g.encode [()])
    (h1:s 1=[]) (h2:s 2=[]) (h3:s 3=[]) (h4:s 4=[]) :
    Executes o parse s
      (4*g.query.vertices+4*(g.query.rows ()).length+cost (g.query.rows ())+10)
      (update (update s 0 ((List.ofFn g.fixAt).flatMap optCode))
        1 (List.replicate g.query.vertices true)):=by
  let rs:=g.query.rows ()
  let tail:=(List.ofFn g.fixAt).flatMap optCode
  let a:=update (update s 0 (unary rs.length++(rs.flatMap rowCode++tail)))
    1 (List.replicate g.query.vertices true)
  let b:=update (update a 0 (rs.flatMap rowCode++tail))
    2 (List.replicate rs.length true)
  have hc:g.encode [()]=unary g.query.vertices++
      (unary rs.length++(rs.flatMap rowCode++tail)):=by
    simp[Pins.encode,Input.encode,codeRows,tableCode,rs,tail,List.append_assoc]
  have h₁:Executes o (.token (0:Fin 5) 1 4) s (4*g.query.vertices+5) a:=by
    simpa[a,h1] using token_exec (o:=o) (0:Fin 5) 1 4 (by decide) (by decide)
      (by decide) g.query.vertices _ s (by simp[hs,hc]) h4
  have h₂:Executes o (.token (0:Fin 5) 2 4) a (4*rs.length+5) b:=by
    simpa[b,a,h2] using token_exec (o:=o) (0:Fin 5) 2 4 (by decide) (by decide)
      (by decide) rs.length _ a (by simp[a]) (by simp[a,h4])
  have h₃:=rows_exec o rs tail b (by simp[b]) (by simp[b]) (by simp[b,a,h3]) (by simp[b,a,h4])
  have ht:update (update b 2 []) 0 tail=update (update s 0 tail)
      1 (List.replicate g.query.vertices true):=by
    funext j; fin_cases j <;> simp[b,a,h2]
  rw[ht] at h₃
  have he:=Executes.seq h₁ (Executes.seq h₂ h₃)
  convert he using 1
  dsimp[rs]
  omega
end HomGraphRowScan
#print axioms HomGraphRowScan.parse_frame
