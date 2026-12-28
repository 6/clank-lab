import LastRow

/-! Index the transfer charges by the two actual levels. All prices
below use a single background row with two coordinates overwritten. -/
namespace Traffic.V2
noncomputable section
open Finset Function Transfer

structure Panel (m : ℕ) where
  x : Profile m
  i : Fin m
  j : Fin m
  τ : ℝ
  cap : ℕ

namespace Panel
variable {m : ℕ} (A : Panel m) (F : Profile m → Profile m) (p q : ℕ)

def row := update (update A.x A.i (p*A.τ)) A.j (q*A.τ)
def I := F (A.row p q) A.i
def J := F (A.row p q) A.j
def forward := A.J F (p+1) q - A.J F p q
def reverse := A.I F p q - A.I F p (q+1)
def cross := (q*A.τ / (((p+1:ℕ):ℝ)*A.τ)) * A.forward F p q + A.reverse F p q

def drop (w : ℕ → ℝ) (p v : ℕ) :=
  ∑ q ∈ Ico 1 A.cap, max (w (q+1) - w (q+2)) 0 *
    ∑ u ∈ Ico p v, A.forward F u (q+1)

def top (d : ℕ → ℝ) (u : ℕ) :=
  ∑ q ∈ Ico 1 A.cap, 2 * (A.τ * d (q+1)) * max (A.I F u q) 0

def bottom (d : ℕ → ℝ) (p : ℕ) :=
  ∑ q ∈ Ico 1 A.cap, 2 * (A.τ * d (q+1)) * max (-A.I F p q) 0

def crossing (d : ℕ → ℝ) (p u : ℕ) :=
  ∑ q ∈ Ico 1 A.cap, 2 * (A.τ * d (q+1)) * ∑ s ∈ Ico p u, A.cross F s q

end Panel

namespace Ticks
variable (T : Ticks) {n : ℕ} {x : Profile (T.grid n).m}
  {i j : Fin (T.grid n).m} {p v : ℕ}
  (hx : (T.grid n).has x) (hij : i.val + 1 = j.val)
  (hp : 1 ≤ p) (hL : p + (v-p) ≤ T.L) (hV : 1 + (T.L-1) ≤ T.L)

def panel (x : Profile (T.grid n).m) (i j : Fin (T.grid n).m) : Panel (T.grid n).m :=
  ⟨x,i,j,T.τ,T.L⟩

local notation "S" => T.sheet hx hij hp (le_rfl : 1 ≤ 1) hL hV
local notation "A" => T.panel x i j

theorem panel_X (a b : ℕ) : (S).X a b = (A).row (p+a) (1+b) := by
  simp only [sheet_X, Panel.row, panel, Nat.cast_add]

variable (F : Profile (T.grid n).m → Profile (T.grid n).m)

theorem panel_I (a b : ℕ) : (S).I F a b = (A).I F (p+a) (1+b) := by
  rw [Sheet.I, T.panel_X]
  rfl

theorem panel_forward (a b : ℕ) :
    (S).forward F a b = (A).forward F (p+a) (1+b) := by
  simp only [Sheet.forward, Sheet.J, T.panel_X, Panel.forward, Panel.J, Nat.add_assoc]
  rfl

theorem panel_cross (a b : ℕ) :
    (S).cross F a b = (A).cross F (p+a) (1+b) := by
  rw [Sheet.cross,Sheet.reverse,T.panel_forward,T.panel_I,T.panel_I,sheet_q,sheet_p]
  simp only [Panel.cross,Panel.reverse,Nat.cast_add,← add_assoc]
  rfl

theorem panel_drop (w : ℕ → ℝ) :
    (S).dropCost F (fun b => w (b+2)) = (A).drop F w p v := by
  rw [Sheet.dropCost,Panel.drop,sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro b _
  rw [sum_Ico_eq_sum_range]
  have hb : 1+b+1 = b+2 := by omega
  have hb' : 1+b+2 = b+1+2 := by omega
  simp only [T.panel_forward,← Nat.add_assoc,hb,hb']
  rfl

end Ticks
end
end Traffic.V2

#print axioms Traffic.V2.Ticks.panel_X
#print axioms Traffic.V2.Ticks.panel_I
#print axioms Traffic.V2.Ticks.panel_forward
#print axioms Traffic.V2.Ticks.panel_cross
#print axioms Traffic.V2.Ticks.panel_drop
