import KeyRow
import PayCrossing

/-! The two payments are evaluated with the other step already taken.
Overwriting one coordinate makes the table independent of its offset. -/
namespace Traffic.V2.Schedule
open Function SwapScore Curl
noncomputable section
variable {g : Grid} {α : Type} {C : Config g α} {x : Fin g.m → α} {Y : Prices g.m}
    {a b : Keys.Label g.m} (z : ℝ) {k j : ℕ} (q : ℕ)

def pinRow (C : Config g α) (B : Stage) (x : Fin g.m → α) (b a : Keys.Label g.m) :=
  update (beforeKey C B x b) a.1 ((a.2:ℝ) * C.τ)

theorem pinRow_update (B : Stage) (hne : a.1 ≠ b.1) (u : α) :
    pinRow C B (update x a.1 u) b a = pinRow C B x b a := by
  funext i
  unfold pinRow
  by_cases hi : i = a.1
  · subst i
    simp
  rw [update_of_ne hi, update_of_ne hi]
  exact beforeKey_congr B (update_of_ne hne.symm ..) (update_of_ne hi ..)

theorem Crossing.after_first (h : Crossing C x k j a b) (r : Regular C) (hf : fineClock C) :
    prior C x z k j q a + bump a.1 C.τ = beforeKey C (mesh C z k j q) x b := by
  obtain ⟨U,V,e⟩ := (h.marked r hf).adjacent z q
  have nd : (steps C (mesh C z k j q) x).Nodup := Keys.nodup ..
  rw [e] at nd
  rw [← before_eq_beforeKey _ h.right, prior, e, PairGain.before_eq _ _ _ nd]
  have e' : U ++ a :: b :: V = (U ++ [a]) ++ b :: V := by simp
  rw [e'] at nd ⊢
  rw [PairGain.before_eq _ _ _ nd, List.map_append, finish_append]
  rfl


theorem Crossing.pin_rows (h : Crossing C x k j a b) (r : Regular C) (hf : fineClock C) :
    let B := mesh C z k j q
    let p := prior C x z k j q a
    p + bump a.1 C.τ = pinRow C B x b a ∧ p + bump b.1 C.τ = pinRow C B x a b := by
  intro B p
  have e₁ : p = beforeKey C B x a := before_eq_beforeKey _ h.left
  have e₂ : p + bump a.1 C.τ = beforeKey C B x b := h.after_first z q r hf
  have ha := beforeKey_self B h.left hf.1 hf.2 r
  have hb := beforeKey_self B h.right hf.1 hf.2 r
  constructor
  · funext i
    by_cases hi : i = a.1
    · subst i
      rw [e₁, Pi.add_apply, ha, pinRow, update_self]
      simp [bump]
    · rw [e₂, pinRow, update_of_ne hi]
  · funext i
    by_cases hi : i = b.1
    · subst i
      rw [← e₂, Pi.add_apply] at hb
      simp [bump, h.later.ne] at hb
      rw [Pi.add_apply, hb, pinRow, update_self]
      simp [bump]
    · rw [e₁, pinRow, update_of_ne hi, Pi.add_apply]
      simp [bump, hi]

theorem Crossing.prices (h : Crossing C x k j a b) (ht : Tests g Y)
    (r : Regular C) (hf : fineClock C) (hz : z ∈ g.S) :
    let B := mesh C z k j q
    let v := value C x Y z k j q a b
    C.τ * delta b.1 C.τ (fun p => Y.price p a.1) (pinRow C B x b a) ≤ v ∧
    C.τ * (-delta a.1 C.τ (fun p => Y.price p b.1) (pinRow C B x a b)) ≤ v := by
  obtain ⟨h₁,h₂⟩ := h.pin_rows z q r hf
  dsimp only
  rw [← h₁, ← h₂]
  exact (h.pays q ht r hf hz).2

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.pinRow_update
#print axioms Traffic.V2.Schedule.Crossing.after_first
#print axioms Traffic.V2.Schedule.Crossing.pin_rows
#print axioms Traffic.V2.Schedule.Crossing.prices
