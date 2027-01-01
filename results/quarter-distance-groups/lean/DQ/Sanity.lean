import DQ.Final

/-! The definitions are not vacuous: at order 4 the two groups are at quarter distance. -/
namespace DQ

@[reducible] def z4 : Group (Fin 4) := inferInstanceAs (Group (Multiplicative (ZMod 4)))

def F4 : Type := Fin 4
instance : DecidableEq F4 := inferInstanceAs (DecidableEq (Fin 4))
instance : Fintype F4 := inferInstanceAs (Fintype (Fin 4))
instance : Mul F4 := ⟨fun x y => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) x y⟩
instance : One F4 := ⟨(0 : Fin 4)⟩
instance : Inv F4 := ⟨fun x => x⟩
@[reducible] def g4 : Group F4 := Group.ofLeftAxioms (by decide) (by decide) (by decide)

/-- The four-group, as addition without carry. -/
@[reducible] def v4 : Group (Fin 4) := g4

theorem dist_four : dist z4 v4 = 4 := by decide

theorem quarter_four : Quarter z4 v4 :=
  ⟨z4, v4, ⟨MulEquiv.refl _⟩, ⟨MulEquiv.refl _⟩, by rw [dist_four]; norm_num⟩

end DQ
