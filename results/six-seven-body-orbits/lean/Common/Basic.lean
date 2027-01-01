import NBody.Guard

/-! Shared conventions. The second configuration is velocity. Only the Jacobi
momenta below are mass-weighted. Use `hα : NBody.α = 1` at Newtonian applications. -/

noncomputable section
namespace SixSeven
open NBody

def Low (n d : ℕ) : Prop := (n = 6 ∧ (d = 4 ∨ d = 5)) ∨ (n = 7 ∧ d = 7)

def eps (n : ℕ) : ℝ := if n = 6 then 0.004 else 0.001
def a (n : ℕ) : ℝ := if n = 6 then 0.75 else 0.79
def gamma (n : ℕ) : ℝ := if n = 6 then 0.70 else 0.77
def h (n : ℕ) (v : ℝ) : ℝ := v ^ (-2 + eps n)
def lam (n : ℕ) (v : ℝ) : ℝ := v * h n v
def s (n : ℕ) (v : ℝ) : ℝ := v ^ (-a n)
def qScale (n : ℕ) (v : ℝ) : ℝ := v ^ (-gamma n)
def speedCut (v : ℝ) : ℝ := v ^ (0.40 : ℝ)
def u₀ (v : ℝ) : ℝ := v ^ (-1.95 : ℝ)

structure Triple (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  deriving DecidableEq

namespace Triple
variable {n : ℕ} (t : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

def Outside (l : Fin n) : Prop := l ≠ t.i ∧ l ≠ t.j ∧ l ≠ t.k

variable [Setting]
def mx : PairMass := massesAt hm t.i t.j
def my : PairMass := ⟨(t.mx hm).total, m t.k, add_pos (hm t.i) (hm t.j), hm t.k⟩


def x (q : Config (Fin n)) : Space := q t.j - q t.i
def g (q : Config (Fin n)) : Space := (t.mx hm).center (q t.i) (q t.j)
def y (q : Config (Fin n)) : Space := q t.k - t.g hm q
def cm (q : Config (Fin n)) : Space := (t.my hm).center (t.g hm q) (q t.k)
def px (u : Config (Fin n)) : Space := (t.mx hm).μ • t.x u
def p (u : Config (Fin n)) : Space := (t.my hm).μ • t.y hm u
def Ssq (q : Config (Fin n)) : ℝ :=
  (t.mx hm).μ * ‖t.x q‖^2 + (t.my hm).μ * ‖t.y hm q‖^2
def S (q : Config (Fin n)) : ℝ := Real.sqrt (t.Ssq hm q)
def e (q u : Config (Fin n)) : ℝ := binding hm q u t.i t.j

/-- Weak inequalities allow any minimizer. Fix ties separately when selecting one. -/
def Closest (q : Config (Fin n)) : Prop :=
  ‖t.x q‖ ≤ ‖q t.k - q t.i‖ ∧ ‖t.x q‖ ≤ ‖q t.k - q t.j‖

def Qge (q : Config (Fin n)) (r : ℝ) : Prop :=
  (∀ l, t.Outside l → r ≤ ‖q l - t.cm hm q‖) ∧
  ∀ l b, t.Outside l → t.Outside b → l ≠ b → r ≤ ‖q l - q b‖

def spin (q u : Config (Fin n)) (i j : Fin Setting.d) : ℝ :=
  t.x q i * t.px hm u j - t.px hm u i * t.x q j +
  (t.y hm q i * t.p hm u j - t.p hm u i * t.y hm q j)

end Triple
end SixSeven
