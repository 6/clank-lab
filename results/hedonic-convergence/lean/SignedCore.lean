import Core

namespace Club

/-- The integrated theorem, including the signed classification for every positive scale. -/
def FullClaim : Prop :=
  Claim ∧ (∀ a, Positive a → (Universal a false ↔ Flat a))

/-- A closed sequence of legal moves, allowing signed weights. -/
def SignedLoop (a : Scale) :=
  ∃ (V : Type) (_ : Fintype V) (w : Net V), Undir w ∧
    ∃ (p : ℕ → V → Fin 3) (r : ℕ), 0 < r ∧ p r = p 0 ∧
      ∀ t < r, Step a w (p t) (p (t+1))

theorem Loop.toSigned {a : Scale} (h : Loop a) : SignedLoop a := by
  obtain ⟨V, inst, w, hw, _, p, r, hr, he, hs⟩ := h
  exact ⟨V, inst, w, hw, p, r, hr, he, hs⟩

theorem repeat_signed_loop {a : Scale} (c : SignedLoop a) : ¬ Universal a false := by
  obtain ⟨V, inst, w, hw, p, r, hr, he, hs⟩ := c
  intro hu
  apply hu V (Fin 3) w hw (by simp)
  refine ⟨fun n => p (n % r), ?_⟩
  intro n
  have hlt := Nat.mod_lt n hr
  have hmod : (n + 1) % r = (n % r + 1) % r := by rw [Nat.mod_add_mod]
  dsimp only
  rw [hmod]
  by_cases eq : n % r + 1 = r
  · have h := hs _ hlt
    rw [eq, he] at h
    rwa [eq, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show n % r + 1 < r by omega)]
    exact hs _ hlt

end Club
