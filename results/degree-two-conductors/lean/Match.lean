import Moderate
import Rounding

namespace KPR
open Filter Topology
noncomputable section

variable {h B y : ℝ} {χ : Phase}

theorem Path.stay (i : Bool) (z : ℂ) : Path h B y χ i z i z 1 0 := by
  have a : Path h B y χ i z i (z+h) 1 0 := Path.shift i z
  simpa using a.join a.back

theorem Path.translate (i : Bool) (z : ℂ) (m : ℕ) :
    Path h B y χ i z i (z + ↑m * h) 1 0 := by
  induction m with
  | zero => simpa using (Path.stay (h:=h) (B:=B) (y:=y) (χ:=χ) i z)
  | succ m ih =>
    simpa [add_mul,add_assoc] using ih.join (.shift _ _)

theorem Path.pair {i : Bool} {z w v p : ℂ} {k m : ℕ}
    (hp : p ≠ 0)
    (a : Path h B y χ i v false (z + ↑m * h - h) p k)
    (b : Path h B y χ i (v+h) false (w + ↑m * h) p k) :
    Path h B y χ false z false w 1 (k+k) := by
  have c := (a.back.join (.shift _ _)).join b
  have d : Path h B y χ false (z + ↑m * h - h) false (z + ↑m * h) 1 0 := by
    simpa using (Path.shift (h:=h) (B:=B) (y:=y) (χ:=χ) false (z + ↑m * h - h))
  simpa [hp] using (((Path.translate false z m).join d.back).join c).join
    (Path.translate false w m).back

def Matched (h : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ (pos : Bool) (χ : Phase), (∀ i b, ‖χ i b‖ = 1) →
    ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
    ∀ c C : ℝ, 0 < c → 0 < C →
    (∀ᶠ n in atTop, c * r n ≤ (cuspPoint h (j n)).im ∧ (cuspPoint h (j n)).im ≤ C * r n) →
    ∃ (w : ℕ → ℂ) (B : ℕ → ℝ) (k : ℕ → ℕ) (A : ℝ), 0 < A ∧
      (∀ n, 1 ≤ B n) ∧ Moderate B ∧
      (∀ᶠ n in atTop, let z := cuspPoint h (j n)
        ‖(w n - z) / (z.im : ℂ) - ↑(if pos then r n / z.im else -(r n / z.im))‖ ≤
          A * Real.sqrt z.im ∧ Path h (B n) z.im χ false z false (w n) 1 (k n)) ∧
      (∀ E : ℕ → ℝ, Moderate E →
        Tendsto (fun n => (k n : ℝ) * (E n * toll (cuspPoint h (j n)).im)) atTop (𝓝 0))

theorem Matched.direct (hh : 0 < h) (m : Matched h) : DirectReturns h := by
  intro t χ unit
  by_cases ht : t = 0
  · subst t
    refine ⟨id,cuspPoint h,fun _ => 1,fun _ => 0,tendsto_id,fun _ => le_rfl,
      Moderate.const zero_le_one,⟨1,one_pos,Eventually.of_forall fun n => ?_⟩,
      Eventually.of_forall fun n => Path.stay _ _,fun E _ => ?_⟩
    · simp [Real.sqrt_nonneg]
    simp
  obtain ⟨r,hr,lim,action⟩ := m
  obtain ⟨j,hj,D,c,C,hd,hc,hC,rounded⟩ := cuspCenter_rounding hh (abs_pos.mpr ht) hr lim
  obtain ⟨w,B,k,A,ha,one,mb,near,cheap⟩ :=
    action (decide (0 < t)) χ unit j hj c C hc hC (rounded.mono fun _ e => e.2)
  refine ⟨j,w,B,k,hj,one,mb,⟨A+D,by positivity,?_⟩,near.mono fun _ e => e.2,cheap⟩
  filter_upwards [rounded,near] with n hn hw
  let z := cuspPoint h (j n)
  let s := if decide (0 < t) then r n / z.im else -(r n / z.im)
  have err : ‖(s : ℂ) - ↑t‖ ≤ D * Real.sqrt z.im := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hn1 := hn.1
    change |r n / z.im - (abs t)| ≤ D * Real.sqrt z.im at hn1
    by_cases hpos : 0 < t
    · simpa [s,hpos,abs_of_pos hpos] using hn1
    have hneg := lt_of_le_of_ne (le_of_not_gt hpos) ht
    rw [abs_of_neg hneg] at hn1
    simp only [s,hpos,decide_false,Bool.false_eq_true,ite_false]
    rw [show -(r n / z.im) - t = -(r n / z.im - -t) by ring,abs_neg]
    exact hn1
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (s : ℂ) _).trans (add_le_add hw.1 err)

#print axioms Path.pair
#print axioms Matched.direct
end
end KPR
