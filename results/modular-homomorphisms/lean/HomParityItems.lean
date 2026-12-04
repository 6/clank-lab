import HomLeastRootMeaning
import Mathlib.Data.List.OfFn
namespace HomPhysicalFold
open HomPhysicalParity HomPhysicalSweep HomRelCode HomTransfer

def items {h:ℕ} (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices):List (Item h):=
  let x:=(Undirected.sweep (coverRows (g.query.rows ())))^[2*g.query.vertices]
    (rootBits (liftVertex a false))
  List.ofFn (fun v:Fin g.query.vertices=>((x (liftVertex v false),x (liftVertex v true)),g.fixAt v))

theorem items_length {h:ℕ} (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices):
    (items g a).length=g.query.vertices:=by simp[items]

theorem items_pins {h:ℕ} (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices):
    pinWord (items g a)=(List.ofFn g.fixAt).flatMap optCode:=by
  simp only[pinWord,items,List.flatMap_def,List.map_ofFn,Function.comp_def]

theorem items_parity {h:ℕ} (g:Pins simpleGraphSignature h) (a:Fin g.query.vertices):
    parityWord (items g a)=result (g.query.rows ()) a:=by
  unfold result bits
  rw[List.ofFn_mul']
  simp only[parityWord,items,List.flatMap_def,List.map_ofFn,Function.comp_def]
  congr 1
end HomPhysicalFold
#print axioms HomPhysicalFold.items_parity
