import DW.NodesB4

/-!
# The explicit spaces at two, three and four nodes
-/

open Polynomial

namespace DW

section
variable {K : Type} [Field K]

/-- At two nodes: the span of `X + e₂`. -/
noncomputable def u2 (a : ℕ → K) (T : Finset ℕ) : ℕ → K × K :=
  fun i => if i ∈ T then (1, ∏ j ∈ T, a j) else 0

noncomputable def G2 (a : ℕ → K) (T : Finset ℕ) : Submodule K (ℕ → K × K) :=
  Submodule.span K {u2 a T}

/-- At three nodes. -/
noncomputable def G3 (a : ℕ → K) (T : Finset ℕ) : Submodule K (ℕ → K × K) := G3' a T

/-- At four nodes. -/
noncomputable def G4 (a : ℕ → K) (T : Finset ℕ) : Submodule K (ℕ → K × K) := G4' a T

theorem G3_supp (a : ℕ → K) (T : Finset ℕ) : G3 a T ≤ suppOn T := G3'_supp a T
theorem G3_deg {a : ℕ → K} {T : Finset ℕ} (hT : T.card = 3) : ∀ g ∈ G3 a T, DegOK a T g :=
  G3'_deg hT
theorem G3_finrank {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 3) :
    Module.finrank K (G3 a T) = 2 := G3'_finrank h hT
theorem G3_del {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 3) :
    ∀ b ∈ T, Submodule.map (delL a b) (G3 a T) ≤
      G2 a (T.erase b) ⊔ Submodule.span K {oneOn (T.erase b)} := G3'_del h hT

theorem G4_supp (a : ℕ → K) (T : Finset ℕ) : G4 a T ≤ suppOn T := G4'_supp a T
theorem G4_deg {a : ℕ → K} {T : Finset ℕ} (hT : T.card = 4) : ∀ g ∈ G4 a T, DegOK a T g :=
  G4'_deg hT
theorem G4_finrank {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 4) :
    Module.finrank K (G4 a T) = 3 := G4'_finrank h hT
theorem G4_del {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 4) :
    ∀ b ∈ T, Submodule.map (delL a b) (G4 a T) ≤
      G3 a (T.erase b) ⊔ Submodule.span K {oneOn (T.erase b)} := G4'_del h hT

end

end DW
