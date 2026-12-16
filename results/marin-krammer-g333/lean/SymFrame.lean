import DiscRec

/- Average the two lifts coefficientwise.
   Only covariance on the unit circle is needed. -/
namespace Marin.Paths
noncomputable section
set_option maxHeartbeats 900000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def symFrame (J X Y : M) := (2 : ℂ)⁻¹ • (X + J * Y * J)

lemma sym_one {J : M} (sq : J * J = 1) : symFrame J 1 1 = 1 := by
  rw [symFrame,mul_one,sq,← two_smul ℂ (1 : M),inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma sym_twist {J : M} (sq : J * J = 1) (X Y : M) :
    J * symFrame J Y X = symFrame J X Y * J := by
  simp only [symFrame,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul]
  rw [← mul_assoc J (J * X),← mul_assoc J J,sq,one_mul,
    mul_assoc (J * Y) J J,sq,mul_one,add_comm]

def EntryDeriv (U : ℝ → M) (X : M) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => U s i j) (X i j) t

omit [DecidableEq ι] in
lemma EntryDeriv.reflect {U : ℝ → M} {X t} (d : EntryDeriv U X t) (J : M) :
    EntryDeriv (fun s => J * U s * J) (J * X * J) t := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.sum fun k _ =>
    (HasDerivAt.sum fun l _ => (d l k).const_mul (J i l)).mul_const (J k j)

omit [DecidableEq ι] in
theorem sym_deriv {U V : ℝ → M} {J A A' H X Y : M} {t}
    (eq : J * A' = A * J) (comm : H * J = J * H)
    (u : EntryDeriv U (A * X - X * H) t) (v : EntryDeriv V (A' * Y - Y * H) t) :
    EntryDeriv (fun s => symFrame J (U s) (V s))
      (A * symFrame J X Y - symFrame J X Y * H) t := by
  have h : A * symFrame J X Y - symFrame J X Y * H =
      symFrame J (A * X - X * H) (A' * Y - Y * H) := by
    simp only [symFrame,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,mul_add,add_mul,mul_sub,sub_mul]
    rw [← mul_assoc J A',eq,mul_assoc (J * Y) J H,← comm]
    simp only [mul_assoc]
    congr 1
    abel
  rw [h]
  intro i j
  exact ((u i j).add (v.reflect J i j)).const_mul ((2:ℂ)⁻¹)

#print axioms sym_deriv
end
end Marin.Paths
