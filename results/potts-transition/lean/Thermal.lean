import SliceMass
import Mean

/- All edge counts are for the outgoing periodic bonds. -/
namespace Potts
open SliceFinite

noncomputable def ensemble (d q N : Nat) (hq : 0 < q) :=
  assignments (List.finRange q) (fun (_ : V d) => (⟨0, hq⟩ : Fin q)) (cube d N)

def energy {d q : Nat} (N : Nat) (s : V d → Fin q) :=
  ((edges d N).filter fun e => s e.1 == s (wrap N (step e.1 e.2 1))).length

def boltz {d q : Nat} (t : Odds) (N : Nat) (s : V d → Fin q) :=
  ((edges d N).map (spinFactor t N s)).prod

noncomputable def part (d q : Nat) (t : Odds) (N : Nat) (hq : 0 < q) :=
  ((ensemble d q N hq).map (boltz t N)).sum

noncomputable def thermal (d q : Nat) (t : Odds) (N : Nat) (hq : 0 < q) :=
  ((ensemble d q N hq).map fun s => boltz t N s * energy N s).sum

end Potts
