import HomPinRelabelPoly
import HomFiniteDispatch
import HomOracleCompose
import HomSpectrumTransport
set_option linter.unusedSectionVars false

namespace HomPinIsoTransfer
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.CommonInput
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol]

abbrev OptionPinned {X A : Type} (R : Relations σ X) (T : Relations σ A)
    (pins : X → Option A) :=
  {f : X → A // Preserves R T f ∧ ∀ x a, pins x = some a → f x = a}

def optionEquiv {n h : ℕ} (R : Relations σ (Fin n)) (T : Relations σ (Fin h))
    (pins : Fin n → Option (Fin h)) :
    PinnedHom R T (pinValue pins) ≃ OptionPinned R T pins where
  toFun f := ⟨f.1,f.2.1,by
    intro x a ha
    let xp : pinDomain pins := ⟨x,by simp [pinDomain,ha]⟩
    have he := f.2.2 xp
    have hp : pinValue pins xp = a := by change (pins x).get _ = a; simp [ha]
    exact he.trans hp⟩
  invFun f := ⟨f.1,f.2.1,fun x => f.2.2 x.1 _ (Option.some_get x.property).symm⟩
  left_inv f := Subtype.ext rfl
  right_inv f := Subtype.ext rfl

def mapEquiv {X A B : Type} (R : Relations σ X)
    {T : Relations σ A} {U : Relations σ B} (e : Iso T U) (pins : X → Option A) :
    OptionPinned R T pins ≃ OptionPinned R U (fun x => (pins x).map e.1) where
  toFun f := ⟨e.1 ∘ f.1,(fun r t ht => (e.2 r (f.1 ∘ t)).mpr (f.2.1 r t ht)),by
    intro x b hb
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact congrArg e.1 (f.2.2 x a ha)⟩
  invFun f := ⟨e.1.symm ∘ f.1,
    (fun r t ht => (e.symm.2 r (f.1 ∘ t)).mpr (f.2.1 r t ht)),by
    intro x a ha
    have hb : (pins x).map e.1 = some (e.1 a) := by simp [ha]
    simpa using congrArg e.1.symm (f.2.2 x (e.1 a) hb)⟩
  left_inv f := Subtype.ext (by funext x; exact e.1.symm_apply_apply _)
  right_inv f := Subtype.ext (by funext x; exact e.1.apply_symm_apply _)

theorem iso_value {h k : ℕ} (symbols : List σ.Symbol)
    (badH : ∀ r,List (Row σ r h)) (badK : ∀ r,List (Row σ r k)) (p : ℕ)
    (e : Iso (target badH) (target badK)) (x : Pins σ h) :
    (pinnedProblem symbols badK p).value (HomPinRelabel.relabel e.1 x) =
      (pinnedProblem symbols badH p).value x := by
  apply congrArg (fun n => n % p)
  exact (Nat.card_congr ((optionEquiv (source x.query.rows) (target badH) x.fixAt).trans
    ((mapEquiv (source x.query.rows) e x.fixAt).trans
      (optionEquiv (source x.query.rows) (target badK) _).symm))).symm

theorem pinned_iso {h k : ℕ} (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    (badH : ∀ r,List (Row σ r h)) (badK : ∀ r,List (Row σ r k)) (p : ℕ)
    (e : Iso (target badH) (target badK)) :
    PolyTuringLe (pinnedProblem symbols badH p) (pinnedProblem symbols badK p) :=
  HomPinRelabel.polyTuringLe_of_value_law symbols hs badH badK p e.1
    (iso_value symbols badH badK p e)

def family {k : ℕ} (symbols : List σ.Symbol) (sizes : Fin k → ℕ)
    (bad : ∀ i r,List (Row σ r (sizes i))) (p : ℕ) : Fin k → CountingProblem :=
  fun i => pinnedProblem symbols (bad i) p

theorem tagged_transport {k l : ℕ} (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    (sizesA : Fin k → ℕ) (sizesB : Fin l → ℕ)
    (badA : ∀ i r,List (Row σ r (sizesA i)))
    (badB : ∀ i r,List (Row σ r (sizesB i))) {p : ℕ} (hp : 0<p)
    (index : Fin k → Fin l)
    (iso : ∀ i,Iso (target (badA i)) (target (badB (index i)))) :
    PolyTuringLe (taggedFamily (family symbols sizesA badA p))
      (taggedFamily (family symbols sizesB badB p)) := by
  let A := family symbols sizesA badA p
  let B := family symbols sizesB badB p
  have injB : ∀ i,Function.Injective (B i).encode :=
    fun _ => prefix_injective (pins_prefix symbols hs)
  apply polyTuringLe_taggedFamily_of_injective _ _ (taggedFamily_encode_injective B injB)
  intro i
  exact (pinned_iso symbols hs (badA i) (badB (index i)) p (iso i)).trans_bounded _ _ _
    (polyTuringLe_projection B injB (index i)) p p
    (fun _ => (Nat.mod_lt _ hp).le) (fun x => (Nat.mod_lt _ hp).le)

theorem tagged_equiv {k l : ℕ} (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    (sizesA : Fin k → ℕ) (sizesB : Fin l → ℕ)
    (badA : ∀ i r,List (Row σ r (sizesA i)))
    (badB : ∀ i r,List (Row σ r (sizesB i))) {p : ℕ} (hp : 0<p)
    (index : Fin k ≃ Fin l)
    (iso : ∀ i,Iso (target (badA i)) (target (badB (index i)))) :
    PolyTuringLe (taggedFamily (family symbols sizesA badA p))
      (taggedFamily (family symbols sizesB badB p)) ∧
    PolyTuringLe (taggedFamily (family symbols sizesB badB p))
      (taggedFamily (family symbols sizesA badA p)) := by
  refine ⟨tagged_transport symbols hs sizesA sizesB badA badB hp index iso,?_⟩
  apply tagged_transport symbols hs sizesB sizesA badB badA hp index.symm
  intro j
  exact (congrArg (fun t => Iso (target (badB t))
    (target (badA (index.symm j)))) (index.apply_symm_apply j)).mp (iso (index.symm j)).symm

end
end HomPinIsoTransfer
#print axioms HomPinIsoTransfer.tagged_equiv
