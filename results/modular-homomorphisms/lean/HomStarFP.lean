import HomStarJoinSemantics
import HomSelectedRootMachine
open scoped BigOperators
namespace HomStarJoin
set_option maxHeartbeats 1000000
open HomTransfer HomRelCode HomExplicitSAT HomHardness
open HomPhysicalParity HomStarPinsSemantics HomPhysicalFold HomPhysicalSweep
open HomStarProductControl
noncomputable section

theorem badRoot_eq (g : Pins simpleGraphSignature h) (r : Fin g.query.vertices) :
    badRoot g r = !(physicalRoot (g.query.rows ()) r) := by
  have hh := HomPhysicalRoot.prefix_root_iff (g.query.rows ()) r
  have ht : badRoot g r = false ↔ physicalRoot (g.query.rows ()) r = true := by
    rw [physicalRoot_iff]
    simpa [badRoot,HomPhysicalRoot.flagWord] using hh
  cases hb : badRoot g r <;> cases hp : physicalRoot (g.query.rows ()) r <;> simp_all

theorem selected_fold (hq : 0<q) (leaf : Fin k→ℕ)
    (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (e : H ≃g HomStarForest.graph (fun i=>Fin (leaf i)))
    (xs : List (Fin g.query.vertices)) (a : Fin q) :
    xs.foldl (selectedAdvance (transition hq leaf e) (initial (k:=k) hq)
      (combine hq true) g) a =
    (xs.map fun r => (physicalRoot (g.query.rows ()) r,
      (HomPhysicalFold.items g r).foldl
        (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq))).foldl
      (fun a x=>combine hq x.1 a x.2) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons r xs ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    congr 1
    simp only [selectedAdvance,badRoot_eq,rootAdvance]
    cases hp : physicalRoot (g.query.rows ()) r
    · apply Fin.ext
      simp [HomStarProductControl.combine,rootFactor,Nat.mod_eq_of_lt a.isLt]
    · rfl

theorem selected_count (hq : 0<q) (leaf : Fin k→ℕ)
    (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (e : H ≃g HomStarForest.graph (fun i=>Fin (leaf i))) :
    ((List.finRange g.query.vertices).foldl
      (selectedAdvance (transition hq leaf e) (initial (k:=k) hq)
        (combine hq true) g) ⟨1%q,Nat.mod_lt _ hq⟩).val =
      Nat.card (PinnedHom (source g.query.rows) (simpleGraphRelations H) (pinValue g.fixAt)) % q := by
  rw [selected_fold]
  have hh := scan_roots hq leaf g H e (physicalRoot (g.query.rows ()))
  have hm : (List.finRange g.query.vertices).map (fun r =>
      (physicalRoot (g.query.rows ()) r,(HomPhysicalFold.items g r).foldl
      (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq))) =
      List.ofFn (fun r => (physicalRoot (g.query.rows ()) r,(HomPhysicalFold.items g r).foldl
      (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq))) := by
    simp [List.finRange,Function.comp_def]
  rw [hm,hh,selected_product,physical_count g H leaf e]


/-- A genuine oracle-free quartic word machine for every labelled finite star
forest, retaining the original row-list and arbitrary pin encoding. -/
theorem labelledStarMachine (q : ℕ) (hq : 0<q) :
    HomGraphEasyAssembly.LabelledStarMachine q := by
  classical
  intro h k H leaf ⟨es⟩ bad iso
  let K : SimpleGraph (Fin h) := H.comap iso.1
  let ek : K ≃g H := ⟨iso.1,by intro a b; rfl⟩
  let e := ek.trans es
  have ht : target bad = simpleGraphRelations K := by
    funext r t
    apply propext
    exact (iso.2 r t).symm
  let F := transition hq leaf e
  let r : Fin (count q k) := initial hq
  let G := HomStarProductControl.combine (k:=k) hq true
  let v : Fin q := ⟨1%q,Nat.mod_lt _ hq⟩
  let M := selectedMachine F r G v
  let c := 210*count q k+50*h+3*q+104201
  refine ⟨M,c,4,?_⟩
  intro g
  obtain ⟨fuel,hf,he⟩ := selectedMachine_polynomial (fun _=>none) F r G v g
  have hc := selected_count hq leaf g K e
  have hv : ((List.finRange g.query.vertices).foldl (selectedAdvance F r G g) v).val =
      (pinnedProblem (σ:=simpleGraphSignature) [()] bad q).value g := by
    change _ = Nat.card (PinnedHom (source g.query.rows) (target bad) (pinValue g.fixAt)) % q
    rw [ht]
    exact hc
  rw [hv] at he
  have hx := M.execute_mono (fun _=>none) fuel
    (c*(1+(g.encode [()]).length)^4-fuel) (g.encode [()]) _ he
  have hsum : fuel+(c*(1+(g.encode [()]).length)^4-fuel) =
      c*(1+(g.encode [()]).length)^4 := Nat.add_sub_of_le hf
  simpa only [hsum] using hx

end
end HomStarJoin
