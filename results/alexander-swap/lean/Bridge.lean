import Collar
import Enumerate

/-!
Scope of the conditional proof. "Geometry" is an explicit list of
obligations, NOT an imported theory of knot diagrams. In particular we
do not derive the flyping theorem, spherical isotopy of the local
tangles or Reidemeister invariance from a PL definition of a knot.
-/
namespace Knot
open Swaps Maps
variable {D : Type} (m : Model D)

def chart (d : D) (p : Curl.View) : Prop :=
  m.cpx d = p.cpx ∧ ∀ w, m.move d w ↔ p.move w

def Separation (v : Fin 17) (f : Nat → Bool) : Prop :=
  cut f (residual v) ≤ 2 ∧ ¬ Constant (vertices v) f

structure Geometry : Prop where
  /-- Standard closure, its complexity and normalized Alexander rule. -/
  standard : (∀ p, canonical p = true) →
    ∃ V, chart m m.std ⟨circles,V⟩ ∧ Reads V
  burau : regular braid = true → m.alex = computed braid
  /-- Prime alternating diagram theorem and flyping theorem. -/
  flyping : ((List.range 4).all (fun k => cycle4.count k == 1) = true) →
    alternating = true → (∀ f, cut f edges ≤ 2 → Constant (List.range 17) f) →
    ∀ d, m.reduced d → Reached m d
  refl : m.view m.std m.std
  /-- A sphere drawing is specified up to view by its signed rotation
  system. A nontrivial flype cuts off two disks. Either disk may be
  chosen after allowing a global turnover. The output has the indicated
  matching, rotations and levels. -/
  collar : Collar.valid = true → ∃ draws : D → Collar.Map → Prop,
    (∀ e g, draws e g → Collar.Iso g → m.view m.std e) ∧
    ∀ d e, m.view m.std d → m.flype d e → m.view m.std e ∨
      ∃ v f, Separation v f ∧ ∀ p, (Collar.exits v (Collar.subset v f p)).length = 2 →
        ∃ c ∈ Collar.frames v (Collar.subset v f p),
        draws e (Collar.result (Collar.subset v f p) c)
  viewed : ∀ d, m.view m.std d → m.cpx d = m.cpx m.std ∧
    ∀ w, m.move d w → m.move m.std w
  /-- Close the unknot lobe at a nugatory crossing. Bankwitz gives
  the noninterleaving matching. Consecutive visits in the lobe give
  the local charts of a removable monogon. -/
  lobe : ∀ d, ¬ m.reduced d → ∃ g : Curl.Gauss, ∀ i, Curl.Together g i →
    ∃ e p, m.crossings e < m.crossings d ∧
      chart m d (Curl.Leaf.old p) ∧ chart m e p.new

variable {m}

theorem allMoves (h : Geometry m) : m.cpx m.std = 4 ∧
    ∀ w, m.move m.std w ↔ w ∈ choices := by
  obtain ⟨V,⟨cx,acts⟩,ok⟩ := h.standard presentation.2.2.1
  exact ⟨cx.trans (requests.1.trans presentation.2.2.2.1),
    fun w => (acts w).trans (outputs ok w)⟩

theorem inputs (h : Geometry m) : Inputs m original choices where
  stdCpx := (allMoves h).1
  original := by
    rw [h.burau base.2.1, computed, base.2.2]
    rfl
  images := fun w => ((allMoves h).2 w).mp
  obstruction := valley
  flyping := h.flyping presentation.1 presentation.2.1 primeCut
  refl := h.refl
  rigid := by
    intro d e view step
    obtain ⟨draws,iso,read⟩ := h.collar Collar.matching
    rcases read d e view step with ok | ⟨v,f,⟨le,both⟩,sides⟩
    · exact ok
    · obtain ⟨p,two,all⟩ := Collar.small v f le both
      obtain ⟨c,hc,g⟩ := sides p two
      exact iso e _ g (all c hc)
  viewCpx := fun d hd => (h.viewed d hd).1
  viewMoves := fun d w hd => (h.viewed d hd).2 w
  smooth := by
    intro d hd
    obtain ⟨g,read⟩ := h.lobe d hd
    obtain ⟨i,pair⟩ := Curl.adjacent g
    obtain ⟨e,p,lt,⟨cx,mx⟩,⟨cy,my⟩⟩ := read i pair
    have down := Curl.descent p
    refine ⟨e,lt,?_⟩
    rw [cx,cy]
    exact ⟨down.1,fun eq w hw => (my w).mpr (down.2 eq w ((mx w).mp hw))⟩

theorem obstruction (h : Geometry m) :
    (∀ d, 4 ≤ m.cpx d) ∧ m.cpx m.std = 4 ∧ Claim m :=
  ⟨fun d => (normalize (inputs h) d).1,(inputs h).stdCpx,main_of_inputs (inputs h)⟩

end Knot
