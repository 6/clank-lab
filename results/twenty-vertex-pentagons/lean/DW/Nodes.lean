import DW.NodesRec
import DW.NodesDet

/-!
# The spaces at generic nodes
-/

namespace DW

theorem node_statement : NodeStatement := by
  intro K _ _ a h
  refine ⟨Gs a, ?_⟩
  have hg := good_all h
  exact
    { supp := fun T g hgT i hi => (hg T).supp hgT i hi
      dim := fun T hT => (hg T).dim hT
      one := fun T hT => (hg T).one hT
      del := fun T b hb h2 => by
        have := congrArg (fun S : Submodule K (ℕ → K × K) => (S : Set (ℕ → K × K)))
          ((hg T).del h2 b hb)
        simp only [Submodule.map_coe, AS] at this
        exact this
      deg := fun T h2 g hgT => (hg T).deg h2 g hgT
      det := det_part h (Gs a) hg (F1_all h) }

end DW
