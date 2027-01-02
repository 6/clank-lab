import Common.Chart
import Common.Components

/-! Kinetic and angular identities in the chart used for integration. -/
noncomputable section
namespace SixSeven.Triple
open NBody
open scoped RealInnerProductSpace

variable {n : ℕ} (t : Triple n)

lemma split_sum {E : Type*} [AddCommMonoid E] (f : Fin n → E) :
    ∑ l, f l = (f t.i + f t.j + f t.k) + ∑ l : t.Exterior, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype t.Outside,add_comm]
  congr 1
  rw [← Finset.sum_subtype ({t.i,t.j,t.k} : Finset (Fin n))
    (show ∀ x, x ∈ ({t.i,t.j,t.k} : Finset (Fin n)) ↔ ¬t.Outside x by
      simp [Outside]; grind) f]
  simp [t.hij,t.hik,t.hjk,add_assoc]

lemma card_merged : Fintype.card t.Merged + 2 = n := by
  have h := t.split_sum (fun _ => (1 : ℕ))
  simp at h
  unfold Merged
  rw [Fintype.card_option]
  omega

variable [Setting] {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

lemma kinetic_merged (u : Config (Fin n)) :
    kinetic m (t.collapse hm u) = kinetic (t.mass hm) (t.merged hm u) := by
  rw [kinetic, kinetic, t.split_sum,Fintype.sum_option]
  congr 1
  · simp only [collapse,true_or,or_true,ite_true,mass,merged,my,mx,massesAt,PairMass.total]
    ring
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp [mass,merged,collapse,l.2.1,l.2.2.1,l.2.2.2]

lemma kinetic_chart (z : t.Model) :
    kinetic m ((t.chart hm).symm z).2 =
      kinetic (t.mass hm) z.2.2.2 + ‖z.1.2‖^2 / (2*(t.mx hm).μ) +
        ‖z.2.1.2‖^2 / (2*(t.my hm).μ) := by
  obtain ⟨w,rfl⟩ := (t.chart hm).surjective z
  rw [LinearEquiv.symm_apply_apply]
  have h := t.kinetic_canonical hm w.2
  rw [kinetic_merged] at h
  exact (sub_eq_iff_eq_add'.mp h).trans (add_assoc _ _ _).symm

lemma pair_bilinear (p : PairMass) (a b c d : ℝ) :
    p.a*a*c + p.b*b*d = p.total * (a + p.l*(b-a)) * (c + p.l*(d-c)) +
      (b-a)*(p.μ*(d-c)) := by
  have hp := p.total_pos.ne'
  unfold PairMass.l PairMass.μ
  field_simp
  unfold PairMass.total
  ring

lemma pair_wedge (p : PairMass) (q r u v a b : Space) :
    p.a*wedge q u a b + p.b*wedge r v a b =
      p.total*wedge (p.center q r) (p.center u v) a b +
      wedge (r-q) (p.μ • (v-u)) a b := by
  simp only [wedge,PairMass.center,inner_add_left,real_inner_smul_left,inner_sub_left]
  linarith only [pair_bilinear p ⟪q,a⟫ ⟪r,a⟫ ⟪u,b⟫ ⟪v,b⟫,
    pair_bilinear p ⟪q,b⟫ ⟪r,b⟫ ⟪u,a⟫ ⟪v,a⟫]

lemma spin_merged (q u : Config (Fin n)) (a b : Space) :
    totalSpin m q u a b =
      totalSpin (t.mass hm) (t.merged hm q) (t.merged hm u) a b +
      wedge (t.x q) (t.px hm u) a b + wedge (t.y hm q) (t.p hm u) a b := by
  rw [totalSpin, totalSpin, t.split_sum, Fintype.sum_option]
  have hx := pair_wedge (t.mx hm) (q t.i) (q t.j) (u t.i) (u t.j) a b
  have hy := pair_wedge (t.my hm) (t.g hm q) (q t.k) (t.g hm u) (u t.k) a b
  change m t.i * _ + m t.j * _ = (t.mx hm).total*wedge (t.g hm q) (t.g hm u) a b +
    wedge (t.x q) (t.px hm u) a b at hx
  change (t.mx hm).total * _ + m t.k * _ = (t.my hm).total*wedge (t.cm hm q) (t.cm hm u) a b +
    wedge (t.y hm q) (t.p hm u) a b at hy
  simp only [mass,merged]
  linarith only [hx,hy]

lemma spin_form (q u : Config (Fin n)) (a b : Space) :
    form (t.spin hm q u) a b =
      wedge (t.x q) (t.px hm u) a b + wedge (t.y hm q) (t.p hm u) a b := by
  rw [← form_minor,← form_minor]
  simp only [form,spin,minor,mul_add,Finset.sum_add_distrib]
  simp only [mul_comm]

lemma merged_bound {q u : Config (Fin n)} {H B : ℝ}
    (h : ∀ i j, |t.spin hm q u i j| ≤ B) (a b : Space) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hs : |totalSpin m q u a b| ≤ H) :
    |totalSpin (t.mass hm) (t.merged hm q) (t.merged hm u) a b| ≤
      H + Setting.d * (Setting.d * B) := by
  rw [t.spin_merged hm,add_assoc,← t.spin_form hm] at hs
  have hf := form_bound h a b ha hb
  rw [abs_le] at hs hf ⊢
  constructor <;> linarith

end SixSeven.Triple
