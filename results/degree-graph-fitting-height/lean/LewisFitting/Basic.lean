import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable

/- Basic definitions, the normalizer argument, and the reduction of the main
theorem to the two fields of Inputs. The field values are proved in the later files. -/
namespace Lewis

variable (G : Type) [Group G]

def fit : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

instance fitNormal : (fit G).Normal := by
  unfold fit
  apply Subgroup.sSup_normal
  exact fun _ h => h.1

abbrev up := G ⧸ fit G
abbrev second := up (up G)
abbrev third := up (second G)

def heightAtMostFour : Prop := Group.IsNilpotent (third G)

def degree (d : ℕ) : Prop :=
  ∃ ρ : Representation ℂ G (Fin d → ℂ), Representation.IsIrreducible ρ

def vertex (p : ℕ) : Prop := p.Prime ∧ ∃ d, degree G d ∧ p ∣ d

def edge (p q : ℕ) : Prop := ∃ d, degree G d ∧ p*q ∣ d

def miss (p q : ℕ) : Prop :=
  vertex G p ∧ vertex G q ∧ p ≠ q ∧ ¬ edge G p q

def universal (p : ℕ) : Prop := vertex G p ∧ ∀ q, ¬ miss G p q

def Claim : Prop :=
  (∀ p q, universal G p → universal G q → p = q) → heightAtMostFour G

def divides (p : ℕ) : Prop := p.Prime ∧ p ∣ Nat.card G

def movesDerived (p : ℕ) : Prop :=
  ∃ g : G, (∃ n : ℕ, g ^ (p ^ n) = 1) ∧ ∃ h ∈ derivedSeries G 2, g * h ≠ h * g

def deep (p : ℕ) : Prop :=
  divides (derivedSeries (second G) 2) p ∨ movesDerived (second G) p

def active (p : ℕ) : Prop :=
  divides (fit (third G)) p ∧ movesDerived (second G) p

def middle (p : ℕ) : Prop :=
  divides (second G) p ∧ ¬ divides (fit (up G)) p

def high (p : ℕ) : Prop :=
  middle G p ∧ divides (third G) p ∧ ¬ divides (fit (second G)) p

/- The normalizer argument in Section 5. -/
variable {T : Type} [Group T]

def Double (J C : Subgroup T) (x : T) : Prop :=
  ∃ a ∈ J, ∃ c ∈ C, ∃ b ∈ J, x = a * c * b

theorem collapse [Finite T] [Group.IsNilpotent T] (J C : Subgroup T)
    (cover : ∀ x, Double J C x) :
    ∀ x, ∃ a ∈ J, ∃ c ∈ C, x = a * c := by
  induction J using WellFoundedGT.induction with
  | ind J ih =>
    by_cases ht : J = ⊤
    · intro x
      exact ⟨x, by simp [ht], 1, C.one_mem, (mul_one x).symm⟩
    let N := Subgroup.normalizer (J : Set T)
    have hlt : J < N := Group.normalizerCondition_of_isNilpotent J (lt_top_iff_ne_top.mpr ht)
    have hn : ∀ x, Double N C x := by
      intro x
      obtain ⟨a, ha, c, hc, b, hb, he⟩ := cover x
      exact ⟨a, hlt.le ha, c, hc, b, hlt.le hb, he⟩
    intro x
    obtain ⟨n, hn', d, hd, rfl⟩ := ih N hlt hn x
    obtain ⟨a, ha, c, hc, b, hb, e⟩ := cover n
    rw [e] at hn' ⊢
    have cn : c ∈ N := (N.mul_mem_cancel_left (hlt.le ha)).mp
      ((N.mul_mem_cancel_right (hlt.le hb)).mp hn')
    refine ⟨a * (c * b * c⁻¹), J.mul_mem ha
      ((Subgroup.mem_normalizer_iff.mp cn b).mp hb), c * d, C.mul_mem hc hd, ?_⟩
    simp [mul_assoc]

/- T acts on the orbit of one line, J stabilizes the line, σ comes from Q₁.
   A fixed representative on each coset forces every displacement into J. -/
theorem fixes [Finite T] [Group.IsNilpotent T] (J C : Subgroup T)
    (σ : MulAut T) (stable : ∀ a ∈ J, σ a ∈ J) (fixed : ∀ c ∈ C, σ c = c)
    (cover : ∀ x, Double J C x) (x : T) : σ x * x⁻¹ ∈ J := by
  obtain ⟨a, ha, c, hc, rfl⟩ := collapse J C cover x
  simpa [map_mul, fixed c hc, mul_assoc] using J.mul_mem (stable a ha) (J.inv_mem ha)

/-- Primitive divisor in the semilinear module. -/
def primitive (t n z : ℕ) : Prop :=
  z.Prime ∧ n < z ∧ t ^ n % z = 1 ∧ ∀ i, 0 < i → i < n → t ^ i % z ≠ 1

/-- The alternative if no common Sylow subgroup fixes the two lines.
    On a splitting field H is a y-generator and Q a z-generator.
    The two selected vectors may be equal. -/
structure BadPair (t y : ℕ) (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  H : V →ₗ[F] V
  Q : V →ₗ[F] V
  μ : V
  ν : V
  a : F
  b : F
  hb : b ≠ 0
  prime : y.Prime
  diff : t ≠ y
  yOrders : ∃ m : ℕ, a ^ (y ^ m) = 1 ∧ b ^ (y ^ m) = 1
  tOrder : ∃ n : ℕ, (a / b) ^ (t ^ n) = 1
  hμ : H μ = a • μ
  hν : H ν = b • ν
  moved : ∀ w, ∃ c d : F, H w - w = c • μ + d • ν
  v : V
  u₀ : F
  u₁ : F
  u₂ : F
  q₀ : Q v = u₀ • v
  q₁ : Q (H v) = u₁ • H v
  q₂ : Q (H (H v)) = u₂ • H (H v)
  nz : H (H v) ≠ 0
  d₀ : u₂ ≠ u₀
  d₁ : u₂ ≠ u₁

theorem badPairImpossible {t y : ℕ} {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (pt : t.Prime) (p : BadPair t y F V) : False := by
  obtain ⟨m, ha, hb⟩ := p.yOrders
  obtain ⟨n, hn⟩ := p.tOrder
  have hm : (p.a / p.b) ^ (y ^ m) = 1 := by rw [div_pow, ha, hb, div_one]
  have e : p.a = p.b := by
    apply (div_eq_one_iff_eq p.hb).mp
    apply orderOf_eq_one_iff.mp
    exact ((Nat.coprime_pow_primes n m pt p.prime p.diff).of_dvd_left
      (orderOf_dvd_of_pow_eq_one hn)).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hm)
  have poly : p.H (p.H p.v) - p.H p.v = p.a • (p.H p.v - p.v) := by
    rw [← map_sub]
    obtain ⟨c,d,h⟩ := p.moved p.v
    rw [h, map_add, map_smul, map_smul, p.hμ, p.hν, ← e, smul_add, smul_comm c, smul_comm d]
  let f : V →ₗ[F] V := p.Q - p.u₀ • LinearMap.id
  let g : V →ₗ[F] V := p.Q - p.u₁ • LinearMap.id
  have f₀ : f p.v = 0 := by simp [f, p.q₀]
  have g₁ : g (p.H p.v) = 0 := by simp [g, p.q₁]
  have f₁ : f (p.H p.v) = (p.u₁ - p.u₀) • p.H p.v := by simp [f, p.q₁, sub_smul]
  have f₂ : f (p.H (p.H p.v)) = (p.u₂ - p.u₀) • p.H (p.H p.v) := by simp [f, p.q₂, sub_smul]
  have g₂ : g (p.H (p.H p.v)) = (p.u₂ - p.u₁) • p.H (p.H p.v) := by simp [g, p.q₂, sub_smul]
  have h := congrArg (fun w => g (f w)) poly
  simp only [map_sub, map_smul, f₀, f₁, f₂, g₁, g₂, smul_zero, sub_zero] at h
  exact smul_ne_zero (sub_ne_zero.mpr p.d₀) (smul_ne_zero (sub_ne_zero.mpr p.d₁) p.nz) h

def ratio (t y : ℕ) : Prop :=
  ∃ (F V : Type) (_ : Field F) (_ : AddCommGroup V) (_ : Module F V), Nonempty (BadPair t y F V)

theorem noRatio {t y : ℕ} (pt : t.Prime) : ¬ ratio t y := by
  rintro ⟨F,V,field,add,modu,⟨p⟩⟩
  exact badPairImpossible pt p

/-- A common point of J q and g J q gives a double coset representative. -/
theorem common {Ω : Type} [MulAction T Ω] (q : Ω) (J : Subgroup T) (g : T)
    (h : ∃ a ∈ J, ∃ b ∈ J, a • q = g • (b • q)) :
    Double J (MulAction.stabilizer T q) g := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  refine ⟨a, ha, a⁻¹ * (g * b), MulAction.mem_stabilizer_iff.mpr ?_, b⁻¹, J.inv_mem hb, ?_⟩
  · rw [mul_smul, mul_smul, ← e, inv_smul_smul]
  · rw [mul_inv_cancel_left, mul_inv_cancel_right]

def displacement (σ : MulAut T) (D : Subgroup T) : Subgroup T :=
  Subgroup.closure {x | ∃ d ∈ D, σ d * d⁻¹ = x}

/-- Input to the last step. The point q represents Q₁ modulo conjugation
    by the other primary factors of F(K). The two stabilizers are those of
    a weight line and of a nonzero weight on it. The repeated displacement
    condition is the coprime action identity [T,Q₁,Q₁] = [T,Q₁]. -/
structure OrbitData (t y : ℕ) (P Ω : Type) [Group P] [MulAction P Ω] where
  q : Ω
  J : Subgroup P
  J₀ : Subgroup P
  σ : MulAut P
  stable : ∀ a ∈ J, σ a ∈ J
  fixed : ∀ c ∈ MulAction.stabilizer P q, σ c = c
  repeatDisp : displacement σ ⊤ = displacement σ (displacement σ ⊤)
  scalar : ∀ a ∈ J, σ a * a⁻¹ ∈ J₀
  pairs : ∀ g : P, (∃ a ∈ J, ∃ b ∈ J, a • q = g • (b • q)) ∨ ratio t y

theorem allFixed {t y : ℕ} {Ω : Type} [MulAction T Ω] [Finite T] [Group.IsNilpotent T]
    (pt : t.Prime) (o : OrbitData t y T Ω) : displacement o.σ ⊤ ≤ o.J₀ := by
  have cover : ∀ x, Double o.J (MulAction.stabilizer T o.q) x :=
    fun x => common o.q o.J x ((o.pairs x).resolve_right (noRatio pt))
  have h : displacement o.σ ⊤ ≤ o.J := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨d, _, rfl⟩
    exact fixes o.J _ _ o.stable o.fixed cover d
  rw [o.repeatDisp]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨d, hd, rfl⟩
  exact o.scalar d (h hd)

def movedOrbit (t y : ℕ) : Prop :=
  ∃ (P Ω : Type) (_ : Group P) (_ : MulAction P Ω) (_ : Finite P) (_ : Group.IsNilpotent P)
    (o : OrbitData t y P Ω), ¬ displacement o.σ ⊤ ≤ o.J₀

/-- Statements tied to a choice of a simple summand (Section 2).
    The parameters t, n, u denote its characteristic, dimension and moving prime.
    The predicate on primes restricts attention to actions on this summand. -/
structure Layers (t n u : ℕ) (onSummand : ℕ → Prop) : Prop where
  first : vertex G t ∧ divides (derivedSeries (second G) 2) t
  moving : u ≠ t ∧ onSummand u
  action : ∀ v, onSummand v → vertex G v ∧ active G v
  thirdLayer : ∀ s, miss G t s → middle G s → False
  fourthLayer : ∀ v s, onSummand v → miss G v s → s ≠ t → middle G s → high G s
  scalar : ∀ s, miss G u s → high G s → s ≠ t →
    ∃ z, z ≠ t ∧ onSummand z ∧ primitive t n z
  weights : ∀ z y, onSummand z → primitive t n z → miss G z y → high G y →
    y ≠ t → (∀ r, universal G r → r = t) → movedOrbit t y

structure Inputs : Prop where
  low : ∀ v s, deep G v → miss G v s → middle G s
  layers : ¬ heightAtMostFour G → ∃ t n u A, Layers G t n u A

theorem reverseMiss {p q : ℕ} (m : miss G p q) : miss G q p := by
  refine ⟨m.2.1, m.1, Ne.symm m.2.2.1, ?_⟩
  unfold edge
  rw [Nat.mul_comm q p]
  exact m.2.2.2

theorem main_of_inputs [Finite G] [Group.IsSolvable G] (i : Inputs G) : Claim G := by
  intro unique
  by_contra hh
  obtain ⟨t,n,u,A,l⟩ := i.layers hh
  have ut : universal G t := by
    refine ⟨l.first.1, fun s m => l.thirdLayer s m ?_⟩
    exact i.low t s (Or.inl l.first.2) m
  have only : ∀ r, universal G r → r = t := fun r ur => unique r t ur ut
  have get : ∀ v, A v → v ≠ t → ∃ s, miss G v s ∧ high G s ∧ s ≠ t := by
    intro v av vt
    obtain ⟨vv,_,mv⟩ := l.action v av
    have gap : ¬ ∀ s, ¬ miss G v s := fun all => vt (only v ⟨vv, all⟩)
    obtain ⟨s, h⟩ := not_forall.mp gap
    have m := not_not.mp h
    have st : s ≠ t := by
      rintro rfl
      exact ut.2 v (reverseMiss G m)
    exact ⟨s, m, l.fourthLayer v s av m st (i.low v s (Or.inr mv) m), st⟩
  obtain ⟨s,m,h,st⟩ := get u l.moving.2 l.moving.1
  obtain ⟨z,zt,az,pr⟩ := l.scalar s m h st
  obtain ⟨y,m',h',yt⟩ := get z az zt
  obtain ⟨P, Ω, inst, act, fin, nil, o, moved⟩ := l.weights z y az pr m' h' yt only
  exact moved (allFixed l.first.1.1 o)

/-- Both input fields can be satisfied together, here for every finite
    abelian group. The high-layer antecedent is false on this control. -/
theorem abelianInputs (A : Type) [CommGroup A] [Finite A] : Inputs A := by
  constructor
  · intro v s hv _
    rcases hv with ⟨hp, hd⟩ | ⟨g, _, h, _, hne⟩
    · have ht : derivedSeries (second A) 2 = ⊥ := by
        simp [derivedSeries_succ, commutator_eq_bot]
      rw [ht, Subgroup.card_bot] at hd
      exact (hp.not_dvd_one hd).elim
    · exact (hne (mul_comm g h)).elim
  · intro h
    exact (h (by unfold heightAtMostFour; infer_instance)).elim

end Lewis
