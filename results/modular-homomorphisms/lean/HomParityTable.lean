import HomReachTable
import Mathlib.Logic.Equiv.Fin.Basic

open SimpleGraph

namespace HomParityTable
variable {V : Type*} (G : SimpleGraph V)

def cover : SimpleGraph (V × Bool) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm := by intro x y h; exact ⟨h.1.symm, h.2.symm⟩
  loopless := by intro x h; exact h.2 rfl

def project : cover G →g G where
  toFun := Prod.fst
  map_rel' := fun h => h.1

def flip : cover G ≃g cover G where
  toEquiv := Equiv.prodCongr (Equiv.refl V) (⟨Bool.not, Bool.not, by intro b; simp, by intro b; simp⟩)
  map_rel_iff' := by
    rintro ⟨x,b⟩ ⟨y,c⟩
    cases b <;> cases c <;> simp [cover]


def finish : {u v : V} → G.Walk u v → Bool → Bool
  | _, _, .nil, b => b
  | _, _, .cons _ w, b => finish w (!b)

def liftWalk : {u v : V} → (w : G.Walk u v) → (b : Bool) →
    (cover G).Walk (u,b) (v,finish G w b)
  | _, _, .nil, b => .nil
  | _, _, .cons h w, b => (liftWalk w (!b)).cons
      ⟨h, by cases b <;> simp⟩

theorem finish_flip {u v : V} (w : G.Walk u v) (b : Bool) :
    finish G w (!b) = !(finish G w b) := by
  induction w generalizing b with
  | nil => rfl
  | cons h w ih => simpa only [finish] using ih (!b)

theorem reachable_iff (u v : V) (b : Bool) :
    G.Reachable u v ↔ ∃ c, (cover G).Reachable (u,b) (v,c) := by
  constructor
  · rintro ⟨w⟩; exact ⟨_, (liftWalk G w b).reachable⟩
  · rintro ⟨c, w⟩; exact w.map (project G)

theorem flip_reachable {u v : V} {b c : Bool}
    (h : (cover G).Reachable (u,b) (v,c)) :
    (cover G).Reachable (u,!b) (v,!c) :=
  by simpa [flip] using h.map (flip G).toHom

theorem unique_orientation {r v : V}
    (hr : ¬ (cover G).Reachable (r,false) (r,true))
    (h0 : (cover G).Reachable (r,false) (v,false))
    (h1 : (cover G).Reachable (r,false) (v,true)) : False := by
  exact hr (h0.trans (flip_reachable G h1).symm)

/-- Every vertex in the root component has one and only one orientation
unless the root has an odd-parity closed walk. -/
theorem exists_unique_orientation {r v : V}
    (hr : ¬ (cover G).Reachable (r,false) (r,true))
    (hv : G.Reachable r v) :
    ∃! b : Bool, (cover G).Reachable (r,false) (v,b) := by
  obtain ⟨b, hb⟩ := (reachable_iff G r v false).mp hv
  refine ⟨b, hb, ?_⟩
  intro c hc
  cases b <;> cases c <;> try rfl
  · exact False.elim (unique_orientation G hr hb hc)
  · exact False.elim (unique_orientation G hr hc hb)

/-- Every proper Boolean coloring alternates along lifted walks. -/
theorem coloring_lift_invariant (f : V → Bool)
    (hf : ∀ {u v}, G.Adj u v → f u ≠ f v)
    {x y : V × Bool} (w : (cover G).Walk x y) :
    (f x.1 == x.2) = (f y.1 == y.2) := by
  induction w with
  | nil => rfl
  | @cons a z t h w ih =>
    have he : (f a.1 == a.2) = (f z.1 == z.2) := by
      have hh := hf h.1
      have hc := h.2
      cases ha : f a.1 <;> cases hz : f z.1 <;>
        cases ab : a.2 <;> cases zb : z.2 <;> simp_all
    exact he.trans ih

theorem opposite_forbids_coloring (r : V)
    (h : (cover G).Reachable (r,false) (r,true)) :
    ¬ ∃ f : V → Bool, ∀ {u v}, G.Adj u v → f u ≠ f v := by
  rintro ⟨f,hf⟩
  obtain ⟨w⟩ := h
  have he := coloring_lift_invariant G f hf w
  cases hh : f r <;> simp [hh] at he

theorem finish_parity {u v : V} (w : G.Walk u v) (b : Bool) :
    finish G w b = if w.length % 2 = 0 then b else !b := by
  induction w generalizing b with
  | nil => simp [finish]
  | cons h w ih =>
    rw [finish, ih]
    simp only [SimpleGraph.Walk.length_cons]
    split_ifs <;> simp_all <;> omega

theorem project_finish {x y : V × Bool} (w : (cover G).Walk x y) :
    finish G (w.map (project G)) x.2 = y.2 := by
  induction w with
  | nil => rfl
  | @cons a z t h w ih =>
    have he : (!a.2) = z.2 := by
      have hn := h.2
      cases ha : a.2 <;> cases hz : z.2 <;> simp_all
    change finish G (w.map (project G)) (!a.2) = t.2
    rw [he]
    exact ih

theorem cover_reachable_walk {u v : V} {b c : Bool} :
    (cover G).Reachable (u,b) (v,c) ↔
      ∃ w : G.Walk u v, (if w.length % 2 = 0 then b else !b) = c := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.map (project G), (finish_parity G _ b).symm.trans (project_finish G w)⟩
  · rintro ⟨w, hw⟩
    have he : finish G w b = c := (finish_parity G w b).trans hw
    rw [← he]
    exact (liftWalk G w b).reachable

/-- The root-local condition avoids any assumptions about other components. -/
def LocalColoring (r : V) (f : V → Bool) : Prop :=
  ∀ u v, G.Reachable r u → G.Adj u v → f u ≠ f v

theorem local_coloring_invariant {r : V} (f : V → Bool)
    (hf : LocalColoring G r f) {x y : V × Bool}
    (hx : G.Reachable r x.1) (w : (cover G).Walk x y) :
    (f x.1 == x.2) = (f y.1 == y.2) := by
  induction w with
  | nil => rfl
  | @cons a z t h w ih =>
    have he : (f a.1 == a.2) = (f z.1 == z.2) := by
      have hh := hf a.1 z.1 hx h.1
      have hc := h.2
      cases ha : f a.1 <;> cases hz : f z.1 <;>
        cases ab : a.2 <;> cases zb : z.2 <;> simp_all
    exact he.trans (ih (hx.trans h.1.reachable))

theorem opposite_forbids_local_coloring (r : V)
    (h : (cover G).Reachable (r,false) (r,true)) :
    ¬ ∃ f : V → Bool, LocalColoring G r f := by
  rintro ⟨f,hf⟩
  obtain ⟨w⟩ := h
  have he := local_coloring_invariant G f hf (SimpleGraph.Reachable.refl _) w
  cases hh : f r <;> simp [hh] at he

def enumeration (n : ℕ) : Fin (n*2) ≃ (Fin n × Bool) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

def encodedCover (adj : Fin n → Fin n → Bool) :
    Fin (n*2) → Fin (n*2) → Bool :=
  fun i j => adj ((enumeration n) i).1 ((enumeration n) j).1 &&
    !(((enumeration n) i).2 == ((enumeration n) j).2)

def parityTable (adj : Fin n → Fin n → Bool) :
    HomReachTable.Table (n*2) := HomReachTable.output (encodedCover adj)

theorem parityTable_correct (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (u v : Fin n) (b c : Bool) :
    HomReachTable.get (parityTable adj)
      ((enumeration n).symm (u,b)) ((enumeration n).symm (v,c)) = true ↔
    (cover G).Reachable (u,b) (v,c) := by
  let e := enumeration n
  let H := (cover G).comap e
  have hh : ∀ i j, encodedCover adj i j = true ↔ H.Adj i j := by
    intro i j
    simp [encodedCover, H, e, SimpleGraph.comap, cover, ha]
  let iso : H ≃g cover G := ⟨e, by intro a b; rfl⟩
  rw [parityTable, HomReachTable.output_correct H _ hh]
  simpa [iso, e] using (SimpleGraph.Iso.reachable_iff (φ := iso)
    (u := e.symm (u,b)) (v := e.symm (v,c))).symm

def color (adj : Fin n → Fin n → Bool) (r v : Fin n) : Bool :=
  HomReachTable.get (parityTable adj)
    ((enumeration n).symm (r,false)) ((enumeration n).symm (v,true))

theorem color_lifts (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (r v : Fin n)
    (hr : ¬ (cover G).Reachable (r,false) (r,true))
    (hv : G.Reachable r v) :
    (cover G).Reachable (r,false) (v,color adj r v) := by
  obtain ⟨b, hb, hu⟩ := exists_unique_orientation G hr hv
  have he : color adj r v = true ↔
      (cover G).Reachable (r,false) (v,true) := parityTable_correct G adj ha r v false true
  cases hbv : color adj r v
  · cases b
    · exact hb
    · have ht := he.mpr hb; rw [hbv] at ht; contradiction
  · exact he.mp hbv

theorem color_is_local (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (r : Fin n)
    (hr : ¬ (cover G).Reachable (r,false) (r,true)) :
    LocalColoring G r (color adj r) := by
  intro u v hu huv
  have hv := hu.trans huv.reachable
  have hcu := color_lifts G adj ha r u hr hu
  have hcv := color_lifts G adj ha r v hr hv
  have hstep : (cover G).Adj (u,color adj r u) (v,!(color adj r u)) :=
    ⟨huv, by cases hc : color adj r u <;> simp⟩
  have ht := hcu.trans hstep.reachable
  obtain ⟨b,hb,huniq⟩ := exists_unique_orientation G hr hv
  have heq : color adj r v = !(color adj r u) :=
    (huniq _ hcv).trans (huniq _ ht).symm
  rw [heq]
  cases hc : color adj r u <;> simp

theorem odd_table_iff_no_local_coloring (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (r : Fin n) :
    color adj r r = true ↔ ¬ ∃ f, LocalColoring G r f := by
  rw [show color adj r r = true ↔ (cover G).Reachable (r,false) (r,true) from
    parityTable_correct G adj ha r r false true]
  constructor
  · exact opposite_forbids_local_coloring G r
  · intro hn
    by_contra h
    exact hn ⟨color adj r, color_is_local G adj ha r h⟩

theorem local_colorings_two_orientations (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (r : Fin n)
    (hr : ¬ (cover G).Reachable (r,false) (r,true))
    (f : Fin n → Bool) (hf : LocalColoring G r f)
    (v : Fin n) (hv : G.Reachable r v) :
    f v = if f r then !(color adj r v) else color adj r v := by
  obtain ⟨w⟩ := color_lifts G adj ha r v hr hv
  have he := local_coloring_invariant G f hf (SimpleGraph.Reachable.refl _) w
  cases hfr : f r <;> cases hfv : f v <;>
    cases hc : color adj r v <;> simp_all

theorem local_iff_component_coloring (G : SimpleGraph V) (r : V) :
    (∃ f : V → Bool, LocalColoring G r f) ↔
    ∃ f : {v // G.Reachable r v} → Bool,
      ∀ u v, (G.induce {v | G.Reachable r v}).Adj u v → f u ≠ f v := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨fun v => f v.1, fun u v h => hf u.1 v.1 u.2 h⟩
  · classical
    rintro ⟨f,hf⟩
    refine ⟨fun v => if h : G.Reachable r v then f ⟨v,h⟩ else false, ?_⟩
    intro u v hu huv
    have hv := hu.trans huv.reachable
    simpa [hu,hv] using hf ⟨u,hu⟩ ⟨v,hv⟩ huv

theorem odd_table_iff_component_not_two_colorable (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool)
    (ha : ∀ i j, adj i j = true ↔ G.Adj i j) (r : Fin n) :
    color adj r r = true ↔
    ¬ ∃ f : {v // G.Reachable r v} → Bool,
      ∀ u v, (G.induce {v | G.Reachable r v}).Adj u v → f u ≠ f v := by
  rw [odd_table_iff_no_local_coloring G adj ha r,
    local_iff_component_coloring G r]

theorem parity_work_bound (n : ℕ) :
    HomReachTable.chargedWork (n*2) (n*2) ≤ 8*(2*n+1)^4 := by
  simpa [Nat.mul_comm] using HomReachTable.output_work_bound (n*2)

/-- An actual two-vertex edge has two consistent orientations. -/
theorem edge_control :
    color (n := 2) (fun i j => decide (i ≠ j)) 0 0 = false := by decide

/-- The three-cycle has an odd return and hence no consistent orientation. -/
theorem triangle_control :
    color (n := 3) (fun i j => decide (i ≠ j)) 0 0 = true := by decide

end HomParityTable
