import SheetPost

/-! At the last predecessor level the rectangular transfer charges
exactly the one-site differences in the original base row. -/
namespace Traffic.V2.Ticks
noncomputable section
open Transfer.Sheet Function Finset
variable (T : Ticks) {n : ℕ} {x : Profile (T.grid n).m}
  {i j : Fin (T.grid n).m} {p L : ℕ}
  (hx : (T.grid n).has x) (hij : i.val + 1 = j.val)
  (hp : 1 ≤ p) (hL : p + L ≤ T.L) (hV : 1 + (T.L-1) ≤ T.L)

local notation "S" => T.sheet hx hij hp (le_rfl : 1 ≤ 1) hL hV

theorem sheet_last_X (he : x i = ((p:ℝ)+L)*T.τ) (b : ℕ) :
    (S).X L b = update x j (((b+1:ℕ):ℝ)*T.τ) := by
  rw [sheet_X,← he, update_eq_self]
  push_cast
  rw [add_comm (1:ℝ)]

theorem sheet_last_charge (he : x i = ((p:ℝ)+L)*T.τ)
    (F : Profile (T.grid n).m → Profile (T.grid n).m) (w : ℕ → ℝ) :
    (S).charge F (fun b => w (b+2)) L =
      ∑ l ∈ Icc 2 T.L, w l *
        (F (update x j (l*T.τ)) j - F (update x j (((l-1:ℕ):ℝ)*T.τ)) j) := by
  change (∑ b ∈ range (T.L-1), w (b+2) *
    (F ((S).X L (b+1)) j - F ((S).X L b) j)) = _
  apply sum_bij (fun b _ => b+2)
  · intro b hb
    rw [mem_range] at hb
    rw [mem_Icc]
    omega
  · intro b _ c _ h
    omega
  · intro l hl
    rw [mem_Icc] at hl
    exact ⟨l-2,mem_range.mpr (by omega),by omega⟩
  intro b _
  rw [T.sheet_last_X hx hij hp hL hV he, T.sheet_last_X hx hij hp hL hV he]
  rfl

end
end Traffic.V2.Ticks

#print axioms Traffic.V2.Ticks.sheet_last_X
#print axioms Traffic.V2.Ticks.sheet_last_charge
