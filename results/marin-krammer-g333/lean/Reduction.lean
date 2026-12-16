import Language

namespace Marin

def AllNonzero (p : Row) : Prop :=
  p.1 ≠ (fun _ => 0) ∧ p.2.1 ≠ (fun _ => 0) ∧
  p.2.2.1 ≠ (fun _ => 0) ∧ p.2.2.2 ≠ (fun _ => 0)

/-- Allowed changes of projective coordinates. At an atom the parameter
    is a dummy. Use the seed after each reset. -/
inductive Change (p : Row) : Row → Prop
  | keep : Change p p
  | reset : Change p seed
  | turn {q} : Change p q → Change p (rot q)
  | A {q} : Change p q → Change p (stepA q)
  | B {q} : Change p q → Change p (stepB q)

theorem Change.preserves {p q : Row} (h : Change p q) (hp : Reach p) : Reach q := by
  induction h with
  | keep => exact hp
  | reset => exact .start
  | turn _ ih => exact .turn ih
  | A _ ih => exact .A ih
  | B _ ih => exact .B ih

theorem Pos.ne {s : Series} (h : Pos s) : s ≠ (fun _ => 0) := by
  obtain ⟨i, hi, _⟩ := h
  intro he
  rw [he] at hi
  simp at hi

theorem Positive.nonzero (h : Positive) {p : Row} (hp : Reach p) : AllNonzero p := by
  obtain ⟨a, b, c, d⟩ := h p hp
  exact ⟨a.ne, b.ne, c.ne, d.ne⟩

variable {V : Type}

/-- act x is right multiplication by the residue of x. -/
def run (act : Factor → V → V) : List Factor → V → V
  | [], v => v
  | a::l, v => run act l (act a v)

structure Charts (ok : Factor → Factor → Prop) (act : Factor → V → V)
    (zero : V) (chart : Factor → Row → V → Prop) : Prop where
  init : ∀ x, ∃ v, chart x seed (act x v)
  live : ∀ x p v, chart x p v → v ≠ zero
  step : ∀ x y p v, ok x y → chart x p v → AllNonzero p →
    ∃ q, Change p q ∧ chart y q (act y v)

theorem survives {ok act zero} {chart : Factor → Row → V → Prop}
    (h : Charts ok act zero chart) (pos : Positive) (l : List Factor)
    (x : Factor) (p : Row) (v : V) (hl : Chain ok x l) (hp : Reach p)
    (hv : chart x p v) : run act l v ≠ zero := by
  induction l generalizing x p v with
  | nil => exact h.live _ _ _ hv
  | cons y l ih =>
    obtain ⟨a,b⟩ := hl
    obtain ⟨q,c,d⟩ := h.step x y p v a hv (pos.nonzero hp)
    exact ih y q (act y v) b (c.preserves hp) d

theorem length_bound (l : List Factor) : size l ≤ 2*l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    simp only [size, degree, List.length_cons]
    split <;> omega

/-- normal w j l means w = δ^j times the ordered product l in the group.
    Identity is tested on the formal matrix, before either specialization. -/
structure Inputs (image trivial : Word → Prop)
    (ok : Factor → Factor → Prop) (normal : Word → Int → List Factor → Prop)
    (act : Factor → V → V) (zero : V) (chart : Factor → Row → V → Prop) : Prop where
  coverage : Covers ok normal
  determinant : ∀ w j l, normal w j l → image w → 3*j + (size l : Int) = 0
  empty : ∀ w, normal w 0 [] → trivial w
  reduction : ∀ w j l, normal w j l → image w →
    0 < 4*(l.length : Int) - (size l : Int) + j → ∀ v, run act l v = zero
  charts : Charts ok act zero chart
  positive : Positive

theorem main_of_inputs {image trivial ok normal act zero}
    {chart : Factor → Row → V → Prop}
    (h : Inputs image trivial ok normal act zero chart) : Claim image trivial := by
  intro w hw
  obtain ⟨j,l,e,g⟩ := h.coverage w
  have d := h.determinant _ _ _ e hw
  cases l with
  | nil =>
    simp only [size] at d
    have hj : j = 0 := by omega
    subst j
    exact h.empty _ e
  | cons x l =>
    have bound := length_bound (x::l)
    have val : 0 < 4*((x::l).length : Int) - (size (x::l) : Int) + j := by
      simp only [List.length_cons] at bound ⊢
      omega
    obtain ⟨v, hv⟩ := h.charts.init x
    exact False.elim ((survives h.charts h.positive l x seed _ g .start hv)
      (h.reduction _ _ _ e hw val v))

#print axioms main_of_inputs
end Marin
