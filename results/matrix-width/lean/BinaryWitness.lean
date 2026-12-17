import Challenge
namespace Width
open Moments Matrix
variable {n : ℕ} {g : Poly ℂ}

/-- The condition P(n) as stated without a nonzero-square clause. -/
def PowerWitness (n : ℕ) (g : Poly ℂ) : Prop :=
  Noncentral n g ∧ ∀ A : Mat ℂ n, InImage g A → ∃ c, prod A A = scalar c

theorem binary_iff (gen : Generic ℂ n) :
    Binary ℂ n ↔ ∃ g, PowerWitness n g := by
  constructor
  · rintro ⟨g,a,b,_⟩
    exact ⟨g,a,b⟩
  · rintro ⟨g,a,b⟩
    exact ⟨g,a,b,square_witness gen a⟩

private lemma scalar_m (c : ℂ) :
    Matrix.of (scalar (n:=n) c) = c • (1 : M ℂ n) := by
  ext i j
  simp [scalar, Width.diag, Matrix.one_apply]

theorem at_zero (p : Poly ℂ) :
    ∃ c : ℂ, ev (n:=n) 0 p = c • (1 : M ℂ n) := by
  induction p with
  | const c => exact ⟨c,scalar_m c⟩
  | var i => exact ⟨0,by rw [zero_smul]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,?_⟩
    change ev (n:=n) 0 p + ev 0 q = _
    rw [ha,hb,add_smul]
  | mul p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a*b,?_⟩
    unfold ev at *
    rw [eval,prod_eq_mul,Equiv.apply_symm_apply,ha,hb,Matrix.smul_mul,
      one_mul,smul_smul]

theorem PowerWitness.properties (w : PowerWitness n g) (hn : 2 ≤ n) (gen : Generic ℂ n) :
    (∀ x : Subst ℂ n, trace (ev x g) = 0) ∧ ev (n:=n) 0 g = 0 ∧ Even n ∧
    (∃ A : Mat ℂ n, InImage g A ∧ prod A A ≠ scalar 0) := by
  obtain ⟨z,d,hd⟩ := gc gen w.1 w.2
  have tr0 (x : Subst ℂ n) : trace (ev x g) = 0 := by
    have t := z _ ⟨x,rfl⟩
    rw [tr,sum_eq_finset] at t
    exact t
  refine ⟨tr0,?_,⟨d,by omega⟩,square_witness gen w.1⟩
  obtain ⟨c,he⟩ := at_zero (n:=n) g
  have t := tr0 0
  rw [he,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at t
  have hc := (mul_eq_zero.mp t).resolve_right (Nat.cast_ne_zero.mpr (by omega))
  rw [he,hc,zero_smul]

/-- Brešar–Šemrl Question 4.4 fails wherever the obstruction applies.
The nonscalar value excludes both identities and central polynomials. -/
theorem PowerWitness.question44 (w : PowerWitness n g) (hn : 8 ≤ n) (gen : Generic ℂ n) :
    Noncentral n g ∧ ev (n:=n) 0 g = 0 ∧
    ∃ T : Mat ℂ n, tr T = 0 ∧ ¬ Can g T 3 := by
  refine ⟨w.1, (w.properties (by omega) gen).2.1,?_⟩
  exact shifted_obstruction hn (gc gen w.1 w.2).1 w.2
    (fun x => ⟨0,x,by rw [zero_smul,zero_add]⟩)

#print axioms PowerWitness.properties
#print axioms PowerWitness.question44
end Width
