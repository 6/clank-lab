import HomPhysicalInverse
import HomThreshold

/-! Recovery above the automorphism valuation uses the original target and its original pin labels. -/
namespace HomPhysicalTransfer
open HomTransfer HomHardness HomHardness.ScalarTables HomRelCode HomExplicitSAT HomConcreteAnchor HomAnchorAssembler HomQueryTables
noncomputable section
variable {sig : Signature.{0}} [Fintype sig.Symbol] {m p a : ℕ}

/-- The anchor on the original target has a single diagonal. The fixed residue lookup
removes exactly its automorphism factor before returning the prime-modulus pinned count. -/
theorem above_inverse (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r m)) (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (target bad) (target bad))) < a) :
    PolyTuringLe (pinnedProblem symbols bad p) (plainProblem symbols bad (p^a)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p^a) := ⟨(pow_pos hp.pos a).ne'⟩
  let H := target bad
  let aut := Nat.card (Iso H H)
  let v := padicValNat p aut
  let u := aut / p^v
  have hn : aut ≠ 0 := (auto_card_pos H).ne'
  have fac : aut = p^v * u := (Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := aut))).symm
  have hu : ¬p ∣ u := by
    rintro ⟨k,hk⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hn
    exact ⟨k, by calc
      aut = p^v * u := fac
      _ = p^(v+1)*k := by rw [hk,pow_succ]; ac_rfl⟩
  let enc := HomRelCode.Pins.encode (m := m) symbols
  let C := plainProblem symbols bad (p^a)
  let pairs := pairProblem symbols (hostRows H) bad (p^a)
  let vals (g : Pins sig m) (_ : Unit) : Fin (p^a+1) :=
    ⟨pairs.value g,Nat.lt_succ_of_le (Nat.mod_lt _ (pow_pos hp.pos a)).le⟩
  let op (f : Unit → Fin (p^a+1)) : Fin (p+1) :=
    let z : ZMod p := ((((f ()).val / p^v : ℕ) : ZMod p) * (u : ZMod p)⁻¹)
    ⟨z.val,Nat.lt_succ_of_le (ZMod.val_lt z).le⟩
  have term (_ : Unit) : PolyTuringLe (scalar enc (fun g => (vals g ()).val)) C :=
    pair_reduce symbols hs (hostRows H) bad
  have ht := table_reduce enc (prefix_injective (pins_prefix symbols hs)) C
    (prefix_injective (input_prefix symbols hs)) (fun _ => (Nat.mod_lt _ (pow_pos hp.pos a)).le)
    vals op term
  have point (g : Pins sig m) : (op (vals g)).val = (pinnedProblem symbols bad p).value g := by
    let n := Nat.card (PinnedHom (source g.query.rows) H (pinValue g.fixAt))
    have pe : pairs.value g = aut*n % (p^a) := by
      change Nat.card (AnchorPair _ (tableRelations (hostRows H)) H _) % (p^a) = _
      rw [hostRows_rel, anchorPair_card]
    have hc : Nat.ModEq (p^a) (pairs.value g) (p^v*(u*n)) := by
      rw [pe, ← Nat.mul_assoc, ← fac]
      exact Nat.mod_modEq _ _
    have hz := congrArg ZMod.val (quotient_recover hp ha hu hc).2
    rw [ZMod.val_natCast] at hz
    exact hz
  rw [show (fun g => (op (vals g)).val) = (pinnedProblem symbols bad p).value from funext point] at ht
  exact ht

end
end HomPhysicalTransfer
#print axioms HomPhysicalTransfer.above_inverse
