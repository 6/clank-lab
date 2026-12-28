import Earliest
import RankJoin

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Finset

/-- A common upper bound for one packet's time cost, per unit mass. -/
def speed (G : Network) : ℝ := 1 / G.rate + ∑ e, 1 / G.cap e

theorem speed_rate (G : Network) : 1 / G.rate ≤ speed G :=
  le_add_of_nonneg_right (sum_nonneg fun e _ => div_nonneg zero_le_one (G.capPos e).le)

theorem speed_nn (G : Network) : 0 ≤ speed G :=
  (div_nonneg zero_le_one G.ratePos.le).trans (speed_rate G)

theorem speed_edge (G : Network) (e : G.E) : 1 / G.cap e ≤ speed G :=
  (single_le_sum (f := fun i => 1 / G.cap i)
    (fun i _ => div_nonneg zero_le_one (G.capPos i).le) (mem_univ e)).trans
    (le_add_of_nonneg_left (div_nonneg zero_le_one G.ratePos.le))

structure Node (G : Network) extends Point G where
  R : G.E → ℝ

structure Good (u : Node G) (z h : ℝ) : Prop where
  src : u.L G.src = z / G.rate
  div : ∀ v, G.div u.X v = G.flux z v
  lo : ∀ e, u.L (G.head e) ≤ u.R e
  hi : ∀ e, u.R e ≤ u.L (G.head e) + h / G.cap e
  via : ∀ v, Via G (Ready G u.L u.R) v

structure Move (u w : Node G) (h : ℝ) : Prop where
  l : ∀ v, u.L v ≤ w.L v ∧ w.L v ≤ u.L v + speed G * h
  r : ∀ e, u.R e ≤ w.R e
  x : ∀ e, w.X e - u.X e ≤ h
  bound : ∀ e, Bounds (G.cap e) (G.delay e) (u.L (G.tail e)) (u.R e)
    (w.L (G.tail e)) (w.R e) (w.X e - u.X e)

theorem Move.add {u w v : Node G} {h k : ℝ} (m : Move u w h) (n : Move w v k) :
    Move u v (h+k) := by
  refine ⟨fun i => ⟨(m.l i).1.trans (n.l i).1, ?_⟩, fun e => (m.r e).trans (n.r e),
    fun e => ?_, fun e => ?_⟩
  · linarith only [(m.l i).2, (n.l i).2]
  · linarith only [m.x e, n.x e]
  have b := (m.bound e).add (n.bound e) (G.capPos e).le (m.l _).1 (n.l _).1 (m.r e) (n.r e)
  rwa [show w.X e - u.X e + (v.X e - w.X e) = v.X e - u.X e by ring] at b

theorem Move.id (u : Node G) : Move u u 0 := by
  refine ⟨by simp, fun _ => le_rfl, by simp, fun e => ?_⟩
  rw [sub_self]
  exact ⟨le_rfl, mul_nonneg (G.capPos e).le (le_max_left ..),
    mul_nonpos_of_nonneg_of_nonpos (G.capPos e).le (sub_nonpos.mpr (le_max_left ..))⟩

theorem start_good (a : Point G) (ha : Valid a 1) {h : ℝ} (hh : 0 ≤ h) :
    Good (⟨a, fun e => a.L (G.head e)⟩ : Node G) 1 h :=
  ⟨ha.src, ha.div, fun _ => le_rfl, fun e => le_add_of_nonneg_right
    (div_nonneg hh (G.capPos e).le), fun v =>
    (ha.via v).mono fun _ he => ⟨le_rfl, he⟩⟩

end
end Traffic.Forever

#print axioms Traffic.Forever.speed_rate
#print axioms Traffic.Forever.speed_edge
#print axioms Traffic.Forever.Move.add
#print axioms Traffic.Forever.Move.id
#print axioms Traffic.Forever.start_good
