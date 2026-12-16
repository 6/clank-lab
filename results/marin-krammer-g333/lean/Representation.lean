import Model
import Rows
namespace Marin

variable {G M V : Type}

/-- A multiplicative model of group elements as matrices. For a matrix X
    wt X is minus the u-adic order of det X. The relation red X k f
    says u^k H⁻¹ X H is integral and induces f on projective rows
    with an extra zero. The group and matrices need not be identified. -/
structure Representation (m : Model G) (M V : Type) where
  one : M
  mul : M → M → M
  mat : G → M
  unit : mat m.one = one
  hom : ∀ x y, mat (m.mul x y) = mul (mat x) (mat y)
  left : ∀ x, mul one x = x
  right : ∀ x, mul x one = x
  wt : M → Int
  wtMul : ∀ x y, wt (mul x y) = wt x + wt y
  zero : V
  red : M → Int → (V → V) → Prop
  unique : ∀ x k f g, red x k f → red x k g → ∀ v, f v = g v
  identity : red one 0 id
  vanish : ∀ k, 0 < k → red one k (fun _ => zero)
  compose : ∀ x y k l f g, red x k f → red y l g →
    red (mul x y) (k+l) (fun v => g (f v))

variable {m : Model G}
namespace Representation
variable (r : Representation m M V)

def image (w : Word) : Prop := r.mat (m.eval w) = r.one

/-- All hypotheses specific to the representation are on single
    simples, the two delta shifts, and the finite chart diagrams. -/
structure Checks (act : Factor → V → V) (ray : Factor → Row → V) : Prop where
  weight : ∀ x, r.wt (r.mat (m.simple x)) = 3 * degree x
  center : r.wt (r.mat (m.delta 1)) = 9
  forward : ∃ f, r.red (r.mat (m.delta 1)) 1 f
  backward : ∃ f, r.red (r.mat (m.delta (-1))) (-1) f
  integral : ∀ x, r.red (r.mat (m.simple x)) (4 - (degree x : Int)) (act x)
  diagrams : Diagrams permitted act r.zero ray

variable {r} {act : Factor → V → V} {ray : Factor → Row → V}

theorem unit_weight (r : Representation m M V) : r.wt r.one = 0 := by
  have h := r.wtMul r.one r.one
  rw [r.left] at h
  omega

theorem Checks.pathWeight (h : r.Checks act ray) (l : List Factor) :
    r.wt (r.mat (m.path l)) = 3 * (size l : Int) := by
  induction l with
  | nil => change r.wt (r.mat m.one) = 3 * ((0 : Nat) : Int)
           rw [r.unit, unit_weight]; decide
  | cons x l ih =>
    change r.wt (r.mat (m.mul (m.simple x) (m.path l))) = _
    rw [r.hom, r.wtMul, h.weight, ih, size]
    omega

def GoodShift (r : Representation m M V) (j : Int) : Prop :=
  r.wt (r.mat (m.delta j)) = 9*j ∧ ∃ f, r.red (r.mat (m.delta j)) j f

theorem addShift {i j : Int} (hi : r.GoodShift i) (hj : r.GoodShift j) :
    r.GoodShift (i+j) := by
  obtain ⟨a, f, b⟩ := hi
  obtain ⟨c, g, d⟩ := hj
  unfold GoodShift
  rw [m.power_add, r.hom, r.wtMul, a, c]
  exact ⟨by omega, _, r.compose _ _ _ _ _ _ b d⟩

theorem Checks.delta (h : r.Checks act ray) (j : Int) : r.GoodShift j := by
  have z : r.GoodShift 0 := by
    unfold GoodShift
    rw [m.power_zero, r.unit, unit_weight]
    exact ⟨by decide, _, r.identity⟩
  have f : r.GoodShift 1 := ⟨by rw [h.center]; decide, h.forward⟩
  have b : r.GoodShift (-1) := by
    have e := m.power_add 1 (-1)
    rw [show (1 : Int) + (-1) = 0 by decide, m.power_zero] at e
    have t := congrArg (fun a => r.wt (r.mat a)) e
    dsimp at t
    rw [r.unit, unit_weight, r.hom, r.wtMul, h.center] at t
    exact ⟨by omega, h.backward⟩
  cases j with
  | ofNat n =>
    change r.GoodShift (n : Int)
    induction n with
    | zero => exact z
    | succ n ih => exact addShift ih f
  | negSucc n =>
    induction n with
    | zero => exact b
    | succ n ih => exact addShift ih b

theorem Checks.reducePath (h : r.Checks act ray) (l : List Factor) :
    r.red (r.mat (m.path l)) (4*(l.length : Int) - (size l : Int)) (run act l) := by
  induction l with
  | nil =>
    change r.red (r.mat m.one) 0 id
    rw [r.unit]
    exact r.identity
  | cons x l ih =>
    change r.red (r.mat (m.mul (m.simple x) (m.path l))) _ _
    have e : 4*((x::l).length : Int) - (size (x::l) : Int) =
        (4 - (degree x : Int)) + (4*(l.length : Int) - (size l : Int)) := by
      simp only [List.length_cons, size]
      omega
    rw [r.hom, e]
    exact r.compose _ _ _ _ (act x) (run act l) (h.integral x) ih

theorem Checks.det (h : r.Checks act ray) {w j l} (e : m.normal w j l)
    (hw : r.image w) : 3*j + (size l : Int) = 0 := by
  unfold image at hw
  unfold Model.normal at e
  rw [e, r.hom] at hw
  have t := congrArg r.wt hw
  rw [r.wtMul, (h.delta j).1, h.pathWeight, unit_weight] at t
  omega

theorem Checks.reduce (h : r.Checks act ray) {w j l} (e : m.normal w j l)
    (hw : r.image w) (vpos : 0 < 4*(l.length : Int) - (size l : Int) + j) :
    ∀ v, run act l v = r.zero := by
  unfold image at hw
  unfold Model.normal at e
  have t := congrArg (fun x => r.mat (m.mul (m.delta (-j)) x)) e
  dsimp at t
  rw [← m.assoc, ← m.power_add, show -j+j=0 by omega, m.power_zero, m.one_mul,
    r.hom, hw, r.right] at t
  have p := h.reducePath l
  rw [← t] at p
  obtain ⟨_,f,a⟩ := h.delta (-j)
  have b := r.compose _ _ _ _ _ _ a (r.vanish _ vpos)
  rw [r.right, show -j + (4*(l.length : Int) - (size l : Int) + j) =
    4*(l.length : Int) - (size l : Int) by omega] at b
  exact r.unique _ _ _ _ p b

end Representation
end Marin
