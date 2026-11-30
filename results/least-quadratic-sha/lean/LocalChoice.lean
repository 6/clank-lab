import Std

/- The local step is uniform in the ambient global group and in the number
   of places. Only the common local quadratic space is finite. -/
namespace QuadraticDescent

structure Local where
  x : Bool
  y : Bool
  f : Bool
  g : Bool
deriving DecidableEq

def zero : Local := ⟨false, false, false, false⟩

def add (v w : Local) : Local :=
  ⟨v.x.xor w.x, v.y.xor w.y, v.f.xor w.f, v.g.xor w.g⟩

def quadratic (v : Local) : Bool := (v.x && v.f).xor (v.y && v.g)
def unramified (v : Local) : Prop := v.x = false ∧ v.y = false

def ramified : Bool → Local → Prop
  | false, v => v.f = false ∧ v.g = false
  | true, v => v.f = v.y ∧ v.g = v.x

private theorem collision : ∀ a b i j : Bool,
    (⟨a, b, false, false⟩ : Local) ≠ zero →
    (⟨i, j, j, i⟩ : Local) ≠ zero →
    let w := add ⟨a,b,false,false⟩ ⟨i,j,j,i⟩
    quadratic w = true ∨ (unramified w ∧ w ≠ zero) := by
  intro a b i j
  cases a <;> cases b <;> cases i <;> cases j <;>
    unfold unramified <;> decide

/-- At least one actual ramified plane is disjoint from the relaxed image. -/
theorem avoidingPlane (Z : Local → Prop)
    (closed : ∀ v w, Z v → Z w → Z (add v w))
    (singular : ∀ v, Z v → quadratic v = false)
    (transverse : ∀ v, Z v → unramified v → v = zero) :
    ∃ choice : Bool, ∀ v, Z v → ramified choice v → v = zero := by
  classical
  by_cases h : ∀ v, Z v → ramified false v → v = zero
  · exact ⟨false, h⟩
  · obtain ⟨x, bad⟩ := Classical.not_forall.mp h
    have xmem : Z x := Classical.byContradiction (fun h' => bad (fun hx => False.elim (h' hx)))
    have xplane : ramified false x := Classical.byContradiction
      (fun h' => bad (fun _ hx => False.elim (h' hx)))
    have xne : x ≠ zero := fun h' => bad (fun _ _ => h')
    refine ⟨true, ?_⟩
    intro y ymem yplane
    apply Classical.byContradiction
    intro yne
    obtain ⟨a,b,c,d⟩ := x
    obtain ⟨i,j,k,l⟩ := y
    obtain ⟨hc,hd⟩ := xplane
    obtain ⟨hk,hl⟩ := yplane
    change c = false at hc
    change d = false at hd
    change k = j at hk
    change l = i at hl
    subst c; subst d; subst k; subst l
    have member := closed _ _ xmem ymem
    rcases collision a b i j xne yne with q | ⟨u, nonzero⟩
    · have impossible := (singular _ member).symm.trans q
      contradiction
    · exact nonzero (transverse _ member u)

/-- Equality of the global conditions, including the entire kernel. -/
theorem samePreimage {G : Type} (relax : G → Prop) (loc : G → Local)
    (Z : Local → Prop) (image : ∀ c, relax c → Z (loc c))
    (closed : ∀ v w, Z v → Z w → Z (add v w))
    (singular : ∀ v, Z v → quadratic v = false)
    (transverse : ∀ v, Z v → unramified v → v = zero) :
    ∃ choice, ∀ c, (relax c ∧ unramified (loc c)) ↔
                      (relax c ∧ ramified choice (loc c)) := by
  obtain ⟨choice, avoid⟩ := avoidingPlane Z closed singular transverse
  refine ⟨choice, fun c => ?_⟩
  constructor
  · rintro ⟨r, u⟩
    refine ⟨r, ?_⟩
    rw [transverse _ (image c r) u]
    cases choice <;> exact ⟨rfl, rfl⟩
  · rintro ⟨r, t⟩
    refine ⟨r, ?_⟩
    rw [avoid _ (image c r) t]
    exact ⟨rfl, rfl⟩

/-- An arbitrary finite list of places can be imposed while preserving the
    exact initial Selmer space. Choices may depend on all preceding states. -/
theorem preserveSites {I State S : Type} (value : State → S) (base : S)
    (step : I → State → Bool → State)
    (one : ∀ i s, value s = base → ∃ b, value (step i s b) = base)
    (sites : List I) (s : State) (initial : value s = base) :
    ∃ choices : List Bool, choices.length = sites.length ∧
      value ((sites.zip choices).foldl (fun a e => step e.1 a e.2) s) = base := by
  induction sites generalizing s with
  | nil => exact ⟨[], rfl, initial⟩
  | cons i rest ih =>
    obtain ⟨b, hb⟩ := one i s initial
    obtain ⟨bs, len, finish⟩ := ih (step i s b) hb
    exact ⟨b :: bs, congrArg Nat.succ len, finish⟩

#print axioms avoidingPlane
#print axioms samePreimage
#print axioms preserveSites
end QuadraticDescent
