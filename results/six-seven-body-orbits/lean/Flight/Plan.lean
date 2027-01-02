import Flight.Scene

/-! # Constants and continuation hypotheses

O,F,H,D,W,Z are the thresholds in the alternatives. P is the improved
inverse square budget. K includes the masses and twice that budget.
G is the inverse distance scale from the binary center, N bounds its
integrated forces, X bounds its internal size. E is the minimum binding
magnitude. B controls tracking and L controls raw velocity changes. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter Network
open scoped Topology Classical

structure Plan where
  O : ℝ
  F : ℝ
  H : ℝ
  D : ℝ
  W : ℝ
  Z : ℝ
  P : ℝ
  K : ℝ
  A : ℝ
  R : ℝ
  T : ℝ
  G : ℝ
  N : ℝ
  X : ℝ
  E : ℝ
  B : ℝ
  L : ℝ
  C : ℝ
  M : ℝ
  sep : ℝ

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}
  (p : Scene d hm) (a : Plan)

def Plan.dip (a : Plan) (n : ℕ) :=
  n * (a.M*(2304*a.G^2*a.X^2)*a.N)

def Scene.shift := 4*(d.my hm).total / (p.w*p.r)
def Scene.residue := a.dip (Fintype.card (Node d)) +
  (d.my hm).total * (20480*a.B/(p.w^2*p.r))
def Scene.delay := 4*(d.my hm).total/p.w^2 *
  (Real.log (p.r + a.T*p.w) - Real.log p.r)

structure Valid : Prop where
  alpha : α = 1
  margin : Margin a.K a.O a.F a.H a.D a.W a.Z a.A a.R a.T a.P
  order : a.O ≤ a.F
  count : (Fintype.card (Node d):ℝ)*a.K+1 = a.A
  total : ∀ i, nodeMass d hm i ≤ a.M
  mass : a.M ≤ a.K
  pull : a.M*(2*a.P) ≤ a.K
  inverse : 0 < a.G
  edge : 2*(turnFactor*a.R) ≤ a.G*a.F
  inner : 4 ≤ a.G*p.r
  force : 16/(p.w*p.r) ≤ a.N
  other : 2*a.P/a.F ≤ a.N
  binding : 0 < a.E
  size : m d.i*m d.j / a.E ≤ a.X
  small : 2*a.G*a.X ≤ 1
  tracking : 2*(a.A*(1/a.F)) < a.B
  absorb : 4*a.B ≤ p.w
  dipole : a.dip (Fintype.card (Node d)) ≤ a.O/a.Z
  residual : p.residue a ≤ a.F/a.Z
  budget : p.residue a ≤ 1/a.F
  tail : p.delay a ≤ a.F/a.Z
  init : p.r ≤ 1
  speed : ∀ i, ‖node d hm (p.u 0) i‖ ≤ a.C
  position : ∀ i, ‖node d hm (p.q 0) i‖ ≤ a.C
  energy : d.e hm (p.q 0) (p.u 0) ≤ -(2*a.E)
  change : a.A*(1/a.O) + 2*p.shift ≤ a.L
  growth : 2*(a.C + a.T*(a.C+a.L)) ≤ a.R
  cap : 2*(a.C + a.L + p.shift) ≤ a.R
  sep_pos : 0 < a.sep
  far : 2*a.sep*(2*(turnFactor*a.R)) ≤ a.O
  close : 8*a.sep ≤ p.r
  tiny : a.X ≤ a.sep
  work : (∑ i, m i)*a.C*a.L + (∑ i, m i)^2/(2*a.sep) < a.E
  safe : p.net.start.Safe a.O a.F a.H a.D a.W a.Z

def trial (t : ℝ) : Prop :=
  d.e hm (p.q t) (p.u t) ≤ -a.E ∧ ‖d.y hm (p.u t) - p.U t‖ ≤ a.B ∧
  ∀ i j, link i j → EdgeBudget (diff p.net.x i j) t (p.net.start.J i j)
    (2*(turnFactor*a.R)) (2*a.P)

structure Prefix (b : ℝ) : Prop extends Valid p a where
  time : b ∈ Icc 0 a.T
  regular : Regular m p.q p.u (Icc 0 b)
  bounds : ∀ t ∈ Icc 0 b, trial p a t

variable {a p} {i j : Node d} {b : ℝ}

namespace Valid
variable (h : Valid p a)
include h

lemma minimum (hl : link i j) : a.O < p.net.start.J i j := by
  by_cases e : ordinaryEdge i j
  · exact h.safe.ordinary i j hl e
  exact h.order.trans_lt (h.safe.target i j hl e)

lemma pos (hl : link i j) : 0 < p.net.start.J i j := h.margin.ordinary.trans (h.minimum hl)

lemma price : 0 < a.P := by linarith only [h.margin.nearK,Real.pi_pos]
lemma width : 0 < a.X :=
  (div_pos (mul_pos (hm _) (hm _)) h.binding).trans_le h.size
lemma amp : 0 ≤ a.A := by rw [←h.count]; have := h.margin.pos; positivity
lemma track : 0 < a.B := lt_of_le_of_lt (by have := h.amp;have := h.margin.target;positivity) h.tracking
omit h in
lemma damp (p : Scene d hm) : 0 < p.shift := div_pos (mul_pos (by norm_num) p.escape.mass)
  (mul_pos p.escape.wpos p.escape.rpos)
lemma raw : 0 < a.L := lt_of_lt_of_le (by
    have := h.amp;have := damp p;have := h.margin.ordinary;positivity) h.change
lemma velocity : 0 ≤ a.C := (norm_nonneg _).trans (h.speed (.inr true))

end Valid

namespace Prefix
variable (h : Prefix p a b)
include h

lemma restrict {t} (ht : t ∈ Icc 0 b) : Prefix p a t :=
  ⟨h.toValid,⟨ht.1,ht.2.trans h.time.2⟩,h.regular.mono (Icc_subset_Icc le_rfl ht.2),
    fun r hr => h.bounds r ⟨hr.1,hr.2.trans ht.2⟩⟩

lemma length {t} (ht : t ∈ Icc 0 b) (hl : link i j) :
    0 < ‖diff p.net.x i j t‖ :=
  pos_of_mul_pos_right ((h.pos hl).trans_le ((h.bounds t ht).2.2 i j hl).floor)
    (by have := h.margin.large; have := turn_pos; positivity)

lemma grav (hl : link i j) :
    Cost b (fun t => NBody.grav (diff p.net.x i j t)) (2*a.P/p.net.start.J i j) :=
  grav_cost h.alpha ((p.motion h.regular).dx i j) (fun _ ht => h.length ht hl)
    ((h.bounds b (right_mem_Icc.mpr h.time.1)).2.2 i j hl).budget

lemma pulls : p.net.Bounds b a.K := by
  constructor
  · intro i
    change |nodeMass d hm i| ≤ _
    rw [abs_of_pos (nodeMass_pos d hm i)]
    exact (h.total i).trans h.mass
  intro i j hl
  have hc := (h.grav hl.symm).smul (nodeMass d hm j)
  rw [p.net.start.flip j i,abs_of_pos (nodeMass_pos d hm j),←mul_div_assoc] at hc
  simp only [Flight.pull,hl,↓reduceIte]
  exact hc.mono (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (h.total j) (by have := h.price; positivity)).trans h.pull)
    (h.pos hl).le)

end Prefix
end SixSeven.Flight
