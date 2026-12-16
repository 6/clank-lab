import Product
import TransferGeometry
import World

/- Observe the finite pinned measure on individual
   bonds. Keep the periodic evaluation in the definition of the event. -/
namespace Potts.FK
open Potts.Transfer
open scoped Classical
variable {d q N r : Nat}

def pins (ps : List (V d)) (f : State d q) := ∀ x ∈ ps, (f x).1.val = 0
def arm (x : V d) (r : Nat) (f : State d q) := ∃ y, Path f x y ∧ dist x y = r
def test (N r : Nat) (x : V d) (a : Edge d → Bool) :=
  reaches x r (fun e => a (wrap N e.1, e.2))

theorem test_inc (x : V d) : Increasing (test N r x) := by
  intro a b hab ha
  exact reachesMono ha (fun _ _ => hab _)

noncomputable def fixes (N : Nat) (ps : List (V d)) (c : Vertex d N → Fin q) :=
  ∀ x ∈ ps, (c (vertexIndex N x)).val = 0

noncomputable def law (q N : Nat) (t : Odds) (ps : List (V d)) (b : Edge d → Bool) :=
  factors (edgeKeys d N) t b * spinMultiplicity b (fixes (q := q) N ps)

theorem pins_mass (hq : 0 < q) (N : Nat) (t : Odds) (ps : List (V d)) :
    mass d q t N (pins ps) = total (edgeKeys d N) (law q N t ps) := by
  have he := massJoint (d := d) (N := N) hq t _ (configs_nodup (edgeKeysNodup d N))
    (fun _ => mem_configs) (fun _ => True) (fixes N ps) (pins ps)
    (by intro b _ c; rw [true_and]; rfl)
  simp only [↓reduceIte] at he
  exact he

theorem pins_arm (hq : 0 < q) (N : Nat) (t : Odds) (ps : List (V d)) (x : V d) :
    mass d q t N (fun f => pins ps f ∧ arm x r f) =
    total (edgeKeys d N) (onEvent (law q N t ps) (test N r x)) := by
  apply massJoint hq t _ (configs_nodup (edgeKeysNodup d N))
    (fun _ => mem_configs) (test N r x) (fixes N ps)
  intro b _ c
  rw [and_comm]
  exact and_congr (reachesIffPath (worldOf b c) x).symm Iff.rfl

theorem free_mass (hq : 0 < q) (N : Nat) (t : Odds) :
    mass d q t N (fun _ => True) = total (edgeKeys d N) (law q N t []) := by
  simpa [show @pins d q [] = fun _ => True from by funext f; simp [pins]] using pins_mass (d := d) hq N t []

theorem free_arm (hq : 0 < q) (N : Nat) (t : Odds) (x : V d) :
    mass d q t N (arm x r) =
    total (edgeKeys d N) (onEvent (law q N t []) (test N r x)) := by
  simpa [pins] using pins_arm (r := r) hq N t [] x

theorem pins_pos (hq : 0 < q) (N : Nat) (t : Odds) (ps : List (V d)) :
    0 < mass d q t N (pins ps) := by
  let f : State d q := fun _ => (⟨0,hq⟩,fun _ => false)
  have hf : f ∈ worlds d q N := (worldsMem hq f).mpr (fun _ => rfl)
  unfold mass
  apply List.sum_pos_iff_exists_pos_nat.mpr
  refine ⟨weight t N f, List.mem_map.mpr ⟨f,hf,ite_eq_left (by intro x _; rfl)⟩, ?_⟩
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro _ h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro _ h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact t.hv

noncomputable def linked (N : Nat) (b : Edge d → Bool) (i j : Vertex d N) :=
  ∃ e ∈ edgeKeys d N, b e = true ∧ vertexIndex N e.1 = i ∧
    vertexIndex N (step e.1 e.2 1) = j

noncomputable def fixed (N : Nat) (ps : List (V d)) (i : Vertex d N) :=
  ∃ x ∈ ps, vertexIndex N x = i

theorem fix_iff (z : Fin q) (hz : z.val = 0) (ps : List (V d)) (c : Vertex d N → Fin q) :
    fixes N ps c ↔ ∀ i, fixed N ps i → c i = z := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact Fin.ext ((h x hx).trans hz.symm)
  · intro h x hx
    rw [h _ ⟨x,hx,rfl⟩, hz]

theorem comp_iff (b : Edge d → Bool) (c : Vertex d N → Fin q) :
    compatible (edgeKeys d N) b c ↔ ∀ i j, linked N b i j → c i = c j := by
  constructor
  · rintro h _ _ ⟨e,he,ho,rfl,rfl⟩
    exact h _ he ho
  · intro h e he ho
    exact h _ _ ⟨e,he,ho,rfl,rfl⟩

end Potts.FK
