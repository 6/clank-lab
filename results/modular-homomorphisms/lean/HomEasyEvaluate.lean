import HomParityTable
import HomStarForest
import HomPrune
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max

open scoped BigOperators
open SimpleGraph

namespace HomEasyEvaluate

def rootBit (reach : HomReachTable.Table n) (r : Fin n) : Bool :=
  (List.finRange n).all fun v => !(HomReachTable.get reach r v) || decide (r ≤ v)

def IsRoot (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  ∀ v, G.Reachable r v → r ≤ v

theorem rootBit_correct (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (ha : ∀i j, adj i j = true ↔ G.Adj i j) (r : Fin n) :
    rootBit (HomReachTable.output adj) r = true ↔ IsRoot G r := by
  simp only [rootBit, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h v hv
    rcases h v with h | h
    · have ht := (HomReachTable.output_correct G adj ha r v).mpr hv
      rw [ht] at h; contradiction
    · exact h
  · intro h v
    by_cases hv : G.Reachable r v
    · exact Or.inr (h v hv)
    · left
      cases hb : HomReachTable.get (HomReachTable.output adj) r v
      · rfl
      · exact False.elim (hv ((HomReachTable.output_correct G adj ha r v).mp hb))

theorem root_exists (G : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ r, IsRoot G r ∧ G.Reachable r v := by
  classical
  let s := Finset.univ.filter (fun r => G.Reachable r v)
  have hv : v ∈ s := by simpa [s] using (SimpleGraph.Reachable.refl v : G.Reachable v v)
  let r := s.min' ⟨v,hv⟩
  have hr : G.Reachable r v := (Finset.mem_filter.mp (s.min'_mem _)).2
  refine ⟨r, ?_, hr⟩
  intro u hu
  have hu' : u ∈ s := by simp [s, hu.symm.trans hr]
  exact s.min'_le u hu'

theorem root_unique (G : SimpleGraph (Fin n)) {r s : Fin n}
    (hr : IsRoot G r) (hs : IsRoot G s) (h : G.Reachable r s) : r = s :=
  le_antisymm (hr s h) (hs r h.symm)

noncomputable def rootEquiv (G : SimpleGraph (Fin n)) :
    {r // IsRoot G r} ≃ G.ConnectedComponent :=
  Equiv.ofBijective (fun r => G.connectedComponentMk r.1) (by
    constructor
    · intro r s h
      apply Subtype.ext
      exact root_unique G r.2 s.2 (SimpleGraph.ConnectedComponent.eq.mp h)
    · intro c
      obtain ⟨v,hv⟩ := c.exists_rep
      obtain ⟨r,hr,hrv⟩ := root_exists G v
      exact ⟨⟨r,hr⟩, (SimpleGraph.ConnectedComponent.eq.mpr hrv).trans hv⟩)

def centerBit : Option A → Bool
  | none => true
  | some _ => false

@[simp] theorem centerBit_eq (a : Option A) :
    centerBit a = HomStarConstraint.center a := by
  classical
  cases a <;> simp [centerBit, HomStarConstraint.center]

abbrev Host (leaf : Fin k → ℕ) := (i : Fin k) × Option (Fin (leaf i))

def factor (leaf : Fin k → ℕ) (allow : Fin n → Host leaf → Bool)
    (i : Fin k) (b : Bool) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Option (Fin (leaf i)))).filter
    (fun a => centerBit a = b ∧ allow v ⟨i,a⟩ = true)).card

theorem factor_card (leaf : Fin k → ℕ) (allow : Fin n → Host leaf → Bool)
    (i : Fin k) (b : Fin n → Bool) (v : Fin n) :
    factor leaf allow i (b v) v =
      Nat.card (HomStarConstraint.Allowed b (fun x a => allow x ⟨i,a⟩ = true) v) := by
  classical
  simp only [factor, centerBit_eq]
  rw [Nat.card_eq_fintype_card]
  simp [HomStarConstraint.Allowed, Fintype.card_subtype]

def compValue (leaf : Fin k → ℕ) (allow : Fin n → Host leaf → Bool)
    (reach : HomReachTable.Table n) (parity : HomReachTable.Table (n*2))
    (r : Fin n) : ℕ :=
  ∑ i : Fin k,
    ((∏ v : Fin n, if HomReachTable.get reach r v then
      factor leaf allow i (HomReachTable.get parity
        ((HomParityTable.enumeration n).symm (r,false))
        ((HomParityTable.enumeration n).symm (v,true))) v else 1) +
     (∏ v : Fin n, if HomReachTable.get reach r v then
      factor leaf allow i (!(HomReachTable.get parity
        ((HomParityTable.enumeration n).symm (r,false))
        ((HomParityTable.enumeration n).symm (v,true)))) v else 1))

def evaluate (leaf : Fin k → ℕ) (adj : Fin n → Fin n → Bool)
    (allow : Fin n → Host leaf → Bool) : ℕ :=
  let reach := HomReachTable.output adj
  let parity := HomParityTable.parityTable adj
  if (List.finRange n).any (fun r => HomReachTable.get parity
      ((HomParityTable.enumeration n).symm (r,false))
      ((HomParityTable.enumeration n).symm (r,true))) then 0
  else ∏ r : Fin n, if rootBit reach r then compValue leaf allow reach parity r else 1

theorem selected_prod (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℕ) :
    (∏ v : Fin n, if p v then f v else 1) = ∏ v : {v // p v}, f v := by
  classical
  rw [← Finset.prod_filter]
  apply Finset.prod_subtype
  intro v
  simp

theorem component_mem (G : SimpleGraph (Fin n)) (r v : Fin n) :
    v ∈ (G.connectedComponentMk r).supp ↔ G.Reachable r v := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

open Classical in
theorem component_prod (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (ha : ∀i j, adj i j = true ↔ G.Adj i j) (r : Fin n) (f : Fin n → ℕ) :
    (∏ v : Fin n, if HomReachTable.get (HomReachTable.output adj) r v then f v else 1) =
    ∏ v : (G.connectedComponentMk r).supp, f v := by
  classical
  rw [← selected_prod (fun v => v ∈ (G.connectedComponentMk r).supp) f]
  apply Fintype.prod_congr
  intro v
  have he := (HomReachTable.output_correct G adj ha r v).trans (component_mem G r v).symm
  cases hb : HomReachTable.get (HomReachTable.output adj) r v <;> simp_all

theorem no_duplicate_components (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (ha : ∀i j, adj i j = true ↔ G.Adj i j)
    (f : G.ConnectedComponent → ℕ) :
    (∏ r : Fin n, if rootBit (HomReachTable.output adj) r then
      f (G.connectedComponentMk r) else 1) = ∏ c : G.ConnectedComponent, f c := by
  classical
  simp_rw [rootBit_correct G adj ha]
  rw [selected_prod]
  exact (rootEquiv G).prod_comp f

theorem component_count (leaf : Fin k → ℕ) (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (ha : ∀i j, adj i j = true ↔ G.Adj i j)
    (allow : Fin n → Host leaf → Bool) (r : Fin n)
    (hr : ¬ (HomParityTable.cover G).Reachable (r,false) (r,true)) :
    Nat.card (HomStarForest.Maps (G.induce (G.connectedComponentMk r).supp)
      (fun x z => allow x z = true)) =
    compValue leaf allow (HomReachTable.output adj) (HomParityTable.parityTable adj) r := by
  classical
  let b : (G.connectedComponentMk r).supp → Bool :=
    fun x => HomParityTable.color adj r x.1
  have hb : HomStarConstraint.IsColoring (G.induce (G.connectedComponentMk r).supp) b := by
    intro x y hxy
    have hn := HomParityTable.color_is_local G adj ha r hr x.1 y.1
      ((component_mem G r x).mp x.2) hxy
    cases hx : b x <;> cases hy : b y <;> simp_all [b]
  rw [HomStarForest.connected_count (G.connectedComponentMk r).connected_induce_supp hb]
  unfold compValue
  apply Finset.sum_congr rfl
  intro i _
  rw [component_prod G adj ha r, component_prod G adj ha r]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro x _
  · exact (factor_card leaf allow i (HomParityTable.color adj r) x.1).symm
  · exact (factor_card leaf allow i (fun v => !(HomParityTable.color adj r v)) x.1).symm

theorem evaluate_correct (leaf : Fin k → ℕ) (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (ha : ∀i j, adj i j = true ↔ G.Adj i j)
    (allow : Fin n → Host leaf → Bool) :
    evaluate leaf adj allow =
      Nat.card (HomStarForest.Maps G (fun x z => allow x z = true)) := by
  classical
  let odd := (List.finRange n).any (fun r => HomParityTable.color adj r r)
  by_cases ho : odd = true
  · have hr : ∃ r, HomParityTable.color adj r r = true := by
      simpa [odd, List.any_eq_true] using ho
    obtain ⟨r,hr⟩ := hr
    have hc := (HomParityTable.odd_table_iff_component_not_two_colorable G adj ha r).mp hr
    have hs : (G.connectedComponentMk r).supp = {v | G.Reachable r v} :=
      Set.ext (component_mem G r)
    have hn : ¬ ∃ b, HomStarConstraint.IsColoring
        (G.induce (G.connectedComponentMk r).supp) b := by
      rw [hs]
      intro ⟨b,hb⟩
      apply hc
      refine ⟨b, ?_⟩
      intro u v huv he
      have h := hb huv
      rw [he] at h
      cases hval : b v <;> simp only [hval, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at h
    rw [HomStarForest.noncolorable_zero (fun x z => allow x z = true)
      (G.connectedComponentMk r) hn]
    simpa [evaluate, odd, HomParityTable.color] using
      (show (if odd then 0 else
        ∏ r : Fin n, if rootBit (HomReachTable.output adj) r then
          compValue leaf allow (HomReachTable.output adj) (HomParityTable.parityTable adj) r else 1) = 0
        by rw [if_pos ho])
  · have hr : ∀ r, ¬ (HomParityTable.cover G).Reachable (r,false) (r,true) := by
      intro r h
      apply ho
      have hb := (HomParityTable.parityTable_correct G adj ha r r false true).mpr h
      exact List.any_eq_true.mpr ⟨r, by simp, hb⟩
    have heval : evaluate leaf adj allow =
        ∏ r : Fin n, if rootBit (HomReachTable.output adj) r then
          compValue leaf allow (HomReachTable.output adj) (HomParityTable.parityTable adj) r else 1 := by
      change (if odd then 0 else _) = _
      rw [if_neg ho]
    rw [heval]
    calc
      _ = ∏ r : Fin n, if rootBit (HomReachTable.output adj) r then
        Nat.card (HomStarForest.Maps (G.induce (G.connectedComponentMk r).supp)
          (fun x z => allow x z = true)) else 1 := by
        apply Fintype.prod_congr
        intro r
        rw [component_count leaf G adj ha allow r (hr r)]
      _ = ∏ c : G.ConnectedComponent,
          Nat.card (HomStarForest.Maps (G.induce c.supp)
            (fun x z => allow x z = true)) := no_duplicate_components G adj ha
            (fun c => Nat.card (HomStarForest.Maps (G.induce c.supp)
              (fun x z => allow x z = true)))
      _ = _ := by
        simpa only [Nat.card_pi] using
          (Nat.card_congr (HomStarForest.componentEquiv (fun x z => allow x z = true))).symm

def pinAllow (leaf : Fin k → ℕ) (pins : Fin n → Option (Host leaf))
    (v : Fin n) (z : Host leaf) : Bool :=
  match pins v with
  | none => true
  | some w => decide (z = w)

theorem pinAllow_correct (leaf : Fin k → ℕ) (pins : Fin n → Option (Host leaf))
    (v : Fin n) (z : Host leaf) :
    pinAllow leaf pins v z = true ↔ ∀ w, pins v = some w → z = w := by
  cases hp : pins v <;> simp [pinAllow, hp]

def pinnedMapsEquiv (leaf : Fin k → ℕ) (G : SimpleGraph (Fin n))
    (pins : Fin n → Option (Host leaf)) :
    HomPrune.PinnedColoring G (HomStarForest.graph (fun i => Fin (leaf i))) pins ≃
      HomStarForest.Maps G (fun v z => pinAllow leaf pins v z = true) where
  toFun f := ⟨f.toFun, (by intro x y h; exact f.map_adj h), fun v =>
    (pinAllow_correct leaf pins v (f.toFun v)).mpr (fun w hw => f.pin_eq v w hw)⟩
  invFun f := ⟨f.1, (by intro x y h; exact f.2.1 h), fun v w hw =>
    (pinAllow_correct leaf pins v (f.1 v)).mp (f.2.2 v) w hw⟩
  left_inv f := by cases f; rfl
  right_inv f := rfl

def compValueMod (p : ℕ) (leaf : Fin k → ℕ) (allow : Fin n → Host leaf → Bool)
    (reach : HomReachTable.Table n) (parity : HomReachTable.Table (n*2))
    (r : Fin n) : ZMod p :=
  ∑ i : Fin k,
    ((∏ v : Fin n, if HomReachTable.get reach r v then
      (factor leaf allow i (HomReachTable.get parity
        ((HomParityTable.enumeration n).symm (r,false))
        ((HomParityTable.enumeration n).symm (v,true))) v : ZMod p) else 1) +
     (∏ v : Fin n, if HomReachTable.get reach r v then
      (factor leaf allow i (!(HomReachTable.get parity
        ((HomParityTable.enumeration n).symm (r,false))
        ((HomParityTable.enumeration n).symm (v,true)))) v : ZMod p) else 1))

def evaluateMod (p : ℕ) (leaf : Fin k → ℕ) (adj : Fin n → Fin n → Bool)
    (allow : Fin n → Host leaf → Bool) : ZMod p :=
  let reach := HomReachTable.output adj
  let parity := HomParityTable.parityTable adj
  if (List.finRange n).any (fun r => HomReachTable.get parity
      ((HomParityTable.enumeration n).symm (r,false))
      ((HomParityTable.enumeration n).symm (r,true))) then 0
  else ∏ r : Fin n, if rootBit reach r then compValueMod p leaf allow reach parity r else 1

theorem evaluateMod_cast (p : ℕ) (leaf : Fin k → ℕ)
    (adj : Fin n → Fin n → Bool) (allow : Fin n → Host leaf → Bool) :
    evaluateMod p leaf adj allow = (evaluate leaf adj allow : ZMod p) := by
  simp only [evaluateMod, evaluate, compValueMod, compValue, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_add]

/-- Concrete rows/pins: both graph bits and optional pins are materialized
vectors; no arbitrary-computation oracle occurs in these input accesses. -/
def runPinnedMod (p : ℕ) (leaf : Fin k → ℕ) (rows : HomReachTable.Table n)
    (pins : Vector (Option (Host leaf)) n) : ZMod p :=
  evaluateMod p leaf (HomReachTable.get rows)
    (pinAllow leaf (fun v => pins[v.val]))

theorem runPinnedMod_correct (p : ℕ) (leaf : Fin k → ℕ)
    (G : SimpleGraph (Fin n)) (rows : HomReachTable.Table n)
    (ha : ∀i j, HomReachTable.get rows i j = true ↔ G.Adj i j)
    (pins : Vector (Option (Host leaf)) n) :
    runPinnedMod p leaf rows pins =
      (Nat.card (HomPrune.PinnedColoring G
        (HomStarForest.graph (fun i => Fin (leaf i)))
        (fun v => pins[v.val])) : ZMod p) := by
  rw [runPinnedMod, evaluateMod_cast, evaluate_correct leaf G _ ha]
  exact congrArg (fun a : ℕ => (a : ZMod p))
    (Nat.card_congr (pinnedMapsEquiv leaf G (fun v => pins[v.val]))).symm


def hostSize (leaf : Fin k → ℕ) : ℕ := ∑ i, (leaf i + 1)

theorem hostSize_card (leaf : Fin k → ℕ) :
    Fintype.card (Host leaf) = hostSize leaf := by
  simp [Host, hostSize, Fintype.card_sigma, Fintype.card_option]

/-- Charge every candidate root (even skipped ones), both orientations,
every input vertex, and every fixed host option in each factor scan.
Includes root-test and odd-return scans. -/
def remainingWork (n k H : ℕ) : ℕ :=
  4*n*n + 3*n + n*(2*n*(6*H+4*k)+k)

theorem remaining_work_bound (n k H : ℕ) :
    remainingWork n k H ≤ 20*(H+k+1)*(n+1)^2 := by
  unfold remainingWork
  nlinarith

/-- A declared elementary cached-table/modular-operation schedule. H is the
fixed host vertex count; no bit-machine semantics is asserted here. -/
def chargedEasyWork (n k H : ℕ) : ℕ :=
  HomReachTable.chargedWork n n +
  HomReachTable.chargedWork (n*2) (n*2) +
  remainingWork n k H

theorem easy_work_bound (n k H : ℕ) :
    chargedEasyWork n k H ≤
      8*(n+1)^4 + 8*(2*n+1)^4 + 20*(H+k+1)*(n+1)^2 := by
  unfold chargedEasyWork
  exact Nat.add_le_add
    (Nat.add_le_add (HomReachTable.output_work_bound n)
      (HomParityTable.parity_work_bound n)) (remaining_work_bound n k H)

theorem empty_source (p : ℕ) (leaf : Fin k → ℕ)
    (rows : HomReachTable.Table 0) (pins : Vector (Option (Host leaf)) 0) :
    runPinnedMod p leaf rows pins = 1 := by
  simp [runPinnedMod, evaluateMod]

theorem empty_host (p : ℕ) (leaf : Fin 0 → ℕ)
    (G : SimpleGraph (Fin n)) (rows : HomReachTable.Table n)
    (ha : ∀i j, HomReachTable.get rows i j = true ↔ G.Adj i j)
    (pins : Vector (Option (Host leaf)) n) (hn : 0 < n) :
    runPinnedMod p leaf rows pins = 0 := by
  rw [runPinnedMod_correct p leaf G rows ha pins]
  haveI : IsEmpty (HomPrune.PinnedColoring G
      (HomStarForest.graph (fun i => Fin (leaf i))) (fun v => pins[v.val])) :=
    ⟨fun f => Fin.elim0 (f.toFun ⟨0,hn⟩).1⟩
  simp

end HomEasyEvaluate
