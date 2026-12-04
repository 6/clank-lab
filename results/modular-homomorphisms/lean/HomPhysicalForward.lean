import HomAnchorHostEquiv
import HomFiniteDispatch
import HomNormalizedCost

/-! Finite simultaneous reduction of the automatically normalized mixture on the standard input. -/
namespace HomPhysicalTransfer
open HomTransfer HomHardness HomHardness.ScalarTables HomHardness.CommonInput HomRelCode HomExplicitSAT
open HomCost HomRelDigits
open scoped BigOperators
noncomputable section
variable {sig : Signature.{0}} [Fintype sig.Symbol] {m p a q : ℕ}

def pinnedFamily (symbols : List sig.Symbol) (L : List (WeightedHost sig)) (p : ℕ)
    (i : Fin L.length) : CountingProblem := pinnedProblem symbols (survivorBad L[i]) p

omit [Fintype sig.Symbol] in
theorem plain_card {X A : Type} (S : Relations sig X) (T : Relations sig A) {n : ℕ} (e : Fin n ≃ A) :
    homCount S (labelRelations T e) = homCount S T := by
  apply Nat.card_congr
  exact { toFun := fun f => ⟨e ∘ f.val,fun r u hu => f.property r u hu⟩
          invFun := fun f => ⟨e.symm ∘ f.val,by
            intro r u hu
            simpa [labelRelations,Function.comp_def] using f.property r u hu⟩
          left_inv := fun f => by apply Subtype.ext; funext x; simp [Function.comp_def]
          right_inv := fun f => by apply Subtype.ext; funext x; simp [Function.comp_def] }

omit [Fintype sig.Symbol] in
theorem survivor_plain_value (symbols : List sig.Symbol) (T : WeightedHost sig) (q : ℕ)
    (x : Input sig) :
    (plainProblem symbols (survivorBad T) q).value x = homCount (source x.rows) T.relations % q := by
  change homCount (source x.rows) (target (survivorBad T)) % q=_
  rw [survivorBad,target_forbiddenRows,plain_card]

def residue (n : ℕ) (q : ℕ) [NeZero q] : Fin (q+1) :=
  ⟨n%q, Nat.lt_succ_of_le (Nat.mod_lt _ (NeZero.pos q)).le⟩

def components (symbols : List sig.Symbol) (L : List (WeightedHost sig)) (q : ℕ) [NeZero q]
    (x : Input sig) (i : Fin L.length) : Fin (q+1) :=
  ⟨(plainProblem symbols (survivorBad L[i]) q).value x,
    Nat.lt_succ_of_le (Nat.mod_lt _ (NeZero.pos q)).le⟩

def weighted (L : List (WeightedHost sig)) (q : ℕ) [NeZero q]
    (v : Fin L.length → Fin (q+1)) : Fin (q+1) :=
  residue (∑ i : Fin L.length, L[i].coefficient * (v i).val) q

theorem mixture_eq (symbols : List sig.Symbol) (bad : ∀ r,List (Row sig r m)) (hp : p.Prime)
    [NeZero (p^a)] (x : Input sig) :
    (weighted (actualSurvivors (target bad) p a) (p^a)
      (components symbols (actualSurvivors (target bad) p a) (p^a) x)).val =
    (plainProblem symbols bad (p^a)).value x := by
  let L := actualSurvivors (target bad) p a
  let q := p^a
  have hm := actualSurvivors_mixture (a := a) (target bad) hp _ (source x.rows)
  change _ % q=homCount (source x.rows) (target bad) % q
  apply (Nat.ModEq.trans ?_ hm.symm)
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  simp only [Nat.cast_sum,Nat.cast_mul,components,survivor_plain_value,ZMod.natCast_mod]

/-- Each leaf invokes only the one-template digit lift, followed by a fixed tag. -/
theorem forward_of_template (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r m)) (hp : p.Prime)
    (digit : ∀ i : Fin (actualSurvivors (target bad) p a).length,
      PolyTuringLe (plainProblem symbols (survivorBad (actualSurvivors (target bad) p a)[i]) (p^a))
        (pinnedFamily symbols (actualSurvivors (target bad) p a) p i)) :
    PolyTuringLe (plainProblem symbols bad (p^a))
      (taggedFamily (pinnedFamily symbols (actualSurvivors (target bad) p a) p)) := by
  letI : NeZero (p^a) := ⟨(pow_pos hp.pos _).ne'⟩
  let L := actualSurvivors (target bad) p a
  let B := pinnedFamily symbols L p
  let C := taggedFamily B
  have hi (i : Fin L.length) : Function.Injective (B i).encode :=
    prefix_injective (pins_prefix symbols hs)
  have hb (z : C.Input) : C.value z≤p := (Nat.mod_lt _ hp.pos).le
  have hh := table_reduce (b' := p) (Input.encode symbols) (prefix_injective (input_prefix symbols hs))
    C (taggedFamily_encode_injective B hi) hb (components symbols L (p^a)) (weighted L (p^a))
    (fun i => (digit i).trans_bounded _ _ _ (polyTuringLe_projection B hi i) p p
      (fun _ => (Nat.mod_lt _ hp.pos).le) hb)
  have he := funext (mixture_eq (a := a) symbols bad hp)
  rw [he] at hh
  exact hh

end
end HomPhysicalTransfer
#print axioms HomPhysicalTransfer.plain_card
#print axioms HomPhysicalTransfer.mixture_eq
#print axioms HomPhysicalTransfer.forward_of_template
