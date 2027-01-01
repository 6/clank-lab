import SR.Main
import SR.Table
/-! The definitions aren't empty, and the check rejects damaged positions. -/
namespace SR

/-- `K₆ − K₄` without its edge `14` -/
def near : Gr := fun a b => (a, b) ∈
  [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(0,3),(3,0),(1,3),(3,1),(0,4),(4,0),(0,5),(5,0),(1,5),(5,1)]

/-- one edge short, Player 1 wins at once on six vertices -/
theorem win_example : P1Wins (· < 6) 1 ⟨near, fun _ _ => false⟩ :=
  ⟨1, 4, by omega, by omega, ⟨by decide, by decide, rfl⟩,
    Or.inl ⟨0, 1, 2, 3, 4, 5, by unfold D6; decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩⟩

theorem intact : checkNode tab.get M (tab.get 370) = true := by decide +kernel
/-- Player 2's answer dropped onto Player 1's own edge -/
theorem bad_move : checkNode tab.get M { tab.get 370 with i := 0, j := 1 } = false := by decide +kernel
/-- the listed continuations removed -/
theorem bad_next : checkNode tab.get M { tab.get 370 with ex := [] } = false := by decide +kernel
/-- the reasons removed -/
theorem bad_hint : checkNode tab.get M { tab.get 370 with hs := [] } = false := by decide +kernel
/-- one more edge for Player 1 -/
theorem bad_edge : checkNode tab.get M { tab.get 370 with A := addM (tab.get 370).A 0 3 } = false := by decide +kernel
/-- one edge of Player 2 forgotten -/
theorem bad_lost : checkNode tab.get M { tab.get 370 with B := 0 } = false := by decide +kernel
end SR
