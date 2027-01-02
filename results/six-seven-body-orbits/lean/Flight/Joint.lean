import Flight.Transport

/-! # The four incident-edge alternatives in the dyadic cover -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set Metric
open scoped Classical
variable [Setting] {n : ℕ} {ι : Type} [Fintype ι]
    {m : Option ι → ℝ} {θ : Bool → ℝ} {B v z U V R S x y : ℝ} {p : Snapshot ι}
    {a : FullPhase (Option ι) × Space} {i j k : ι} {b c : Bool}

structure WedgeBin (v x R : ℝ) : Prop where
  mem : R ∈ mesh v
  low : v^(-0.35:ℝ) ≤ 4*R
  hi : x ≤ R

omit [Setting] in
lemma wedge_bin (h : Base v) (hx : v^(-0.35:ℝ) ≤ x) (hy : v^(-0.35:ℝ) ≤ y)
    (hp : x*y ≤ v^(1.02:ℝ)) : ∃ R, WedgeBin v x R ∧ R ≤ 2*x := by
  have hl := (h.upper (h.up (-60)) (by norm_num : (-60:ℝ) ≤ -0.35)).2.trans hx
  have hs := (Real.rpow_pos_of_pos h.pos _).trans_le hy
  have hu : x ≤ v^3 := (le_div_iff₀ hs).mpr hp |>.trans
    (h.le (h.ud (h.up 1.02) (show Down v y (-0.35) from hy)) (h.dn h.low 3) (by norm_num))
  obtain ⟨R,hr,hr',hr''⟩ := mesh_covers h.pos hl hu
  have := Real.rpow_pos_of_pos h.pos (-0.35)
  exact ⟨R,⟨hr,by linarith,hr''⟩,by linarith⟩

omit [Setting] in
lemma bins (h : Base v) (hx : v^(-0.35:ℝ) ≤ x) (hy : v^(-0.35:ℝ) ≤ y)
    (hp : x*y ≤ v^(1.02:ℝ)) :
    ∃ R S, WedgeBin v x R ∧ WedgeBin v y S ∧ (4*R)*(4*S) ≤ v^(1.021:ℝ) := by
  obtain ⟨R,hr,hr'⟩ := wedge_bin h hx hy hp
  obtain ⟨S,hs,hs'⟩ := wedge_bin h hy hx (by rwa [mul_comm])
  have hr₀ := (Real.rpow_pos_of_pos h.pos _).trans_le (hx.trans hr.hi)
  have hs₀ := (Real.rpow_pos_of_pos h.pos _).trans_le hy
  refine ⟨R,S,hr,hs,?_⟩
  have he : (2:ℝ)^6*v^(1.02:ℝ) ≤ v^(1.021:ℝ) :=
    h.le (h.um (h.un h.two 6) (h.up 1.02)) (h.down _) (by norm_num)
  nlinarith only [he,hp,mul_le_mul hr' hs' ((Real.rpow_nonneg h.pos.le _).trans (hy.trans hs.hi))
    (by linarith)]

lemma WedgeBin.ok (h : WedgeBin v x R) (g : WedgeBin v y S)
    {X Y : Space} (hu : Length v X U) (hv : Length v Y V)
    (hp : (4*R)*(4*S) ≤ v^(1.021:ℝ)) : pairOK v U V (4*R) (4*S) :=
  ⟨hu.lo,hu.hi,hv.lo,hv.hi,h.low,g.low,hp⟩

namespace Clear
variable (h : Clear n m B θ v z p a)
include h

lemma lower_o (hij : i ≠ j) : v^(-0.35:ℝ) ≤ p.J (.inl i) (.inl j) :=
  (h.bin.upper (h.bin.up (-0.35)) (show -0.35 ≤ -delta n by
    linarith [(exponents n h.bin.lo).1])).2.trans (h.ordinary_large hij).le

lemma lower_f (i : ι) (b : Bool) : v^(-0.35:ℝ) ≤ p.J (.inl i) (.inr b) :=
  (h.bin.upper (h.bin.up (-0.35)) (show -0.35 ≤ beta n z by
    linarith [(exponents n h.bin.lo).2.2.1])).2.trans (h.target_large i b).le

lemma ordinary_bin (hu : Length v (sep a (some i) (some j)) U)
    (hr : WedgeBin v (p.J (.inl i) (.inl j)) R) :
    Annulus U (width v) (4*R) (sep a (some i) (some j)) (vel a (some i) (some j)) := by
  refine ⟨hu.left,hu.right,h.speed i j,fun e f he hf => (h.ow i j e f he hf).trans ?_⟩
  linarith [hr.hi,hr.low,Real.rpow_pos_of_pos h.bin.pos (-0.35)]

lemma target_bin (hu : Length v (sep a none (some i)) U)
    (hr : WedgeBin v (p.J (.inl i) (.inr b)) R) :
    shot none (some i) (θ b) (radius v z) (width v) U (4*R) a := by
  have hb := (exponents n h.bin.lo).2.2.1
  have hp : 1 ≤ v^(beta n z) := h.bin.le h.bin.u1 (h.bin.down _) (by linarith)
  exact h.fire hu (by linarith [hr.hi,h.target_large i b])

lemma two_o (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    v^(1.02:ℝ) < p.J (.inl i) (.inl j)*p.J (.inl i) (.inl k) := by
  by_contra! hp
  obtain ⟨U,hu⟩ := h.length (show some i ≠ some j from fun e => hij (Option.some.inj e))
  obtain ⟨V,hv⟩ := h.length (show some i ≠ some k from fun e => hik (Option.some.inj e))
  obtain ⟨R,S,hr,hs,he⟩ := bins h.bin.toBase (h.lower_o hij) (h.lower_o hik) hp
  exact h.no (some i) (some j) (some k) true true .twoO hu.mem hv.mem hr.mem hs.mem
    ⟨by simp [tripleOK,hij,hik,hjk], hr.ok hs hu hv he,
      ⟨h.frame,h.ordinary_bin hu hr,h.ordinary_bin hv hs⟩,mem_closedBall_zero_iff.mpr h.ball⟩

lemma mixed (hij : i ≠ j) (b : Bool) :
    v^(1.02:ℝ) < p.J (.inl i) (.inl j)*p.J (.inl i) (.inr b) := by
  by_contra! hp
  obtain ⟨U,hu⟩ := h.length (show some i ≠ some j from fun e => hij (Option.some.inj e))
  obtain ⟨V,hv⟩ := h.length (show none ≠ some i by simp)
  obtain ⟨R,S,hr,hs,he⟩ := bins h.bin.toBase (h.lower_o hij) (h.lower_f i b) hp
  exact h.no (some i) (some j) none b b .mixed hu.mem hv.mem hr.mem hs.mem
    ⟨by simp [tripleOK,hij],hr.ok hs hu hv he,⟨h.frame,(norm_sub_rev _ _).le.trans hv.right,
      h.ordinary_bin hu hr⟩,h.target_bin hv hs⟩

lemma shared (hij : i ≠ j) (b : Bool) :
    v^(1.02:ℝ) < p.J (.inl i) (.inr b)*p.J (.inl j) (.inr b) := by
  by_contra! hp
  obtain ⟨U,hu⟩ := h.length (show none ≠ some i by simp)
  obtain ⟨V,hv⟩ := h.length (show none ≠ some j by simp)
  obtain ⟨R,S,hr,hs,he⟩ := bins h.bin.toBase (h.lower_f i b) (h.lower_f j b) hp
  rcases le_total U V with hl|hl
  · exact h.no none (some i) (some j) b b .shared hu.mem hv.mem hr.mem hs.mem
      ⟨by simp [tripleOK,hij],hr.ok hs hu hv he,hl,h.frame,h.target_bin hu hr,h.target_bin hv hs⟩
  · exact h.no none (some j) (some i) b b .shared hv.mem hu.mem hs.mem hr.mem
      ⟨by simp [tripleOK,hij.symm],hs.ok hr hv hu (by rwa [mul_comm]),hl,
        h.frame,h.target_bin hv hs,h.target_bin hu hr⟩

lemma opposite (hbc : b ≠ c) (hi : 1 ≤ ‖p.x (.inl i)-p.center‖) :
    v^(1.02:ℝ) < p.J (.inl i) (.inr b)*p.J (.inl i) (.inr c) := by
  by_contra! hp
  obtain ⟨U,hu⟩ := h.length (show none ≠ some i by simp)
  obtain ⟨R,S,hr,hs,he⟩ := bins h.bin.toBase (h.lower_f i b) (h.lower_f i c) hp
  have hl := (h.far i hi).trans hu.right
  rcases le_total (4*R) (4*S) with hh|hh
  · exact h.no none (some i) none b c .opposite hu.mem hu.mem hr.mem hs.mem
      ⟨by simp,h.signs _ _ hbc,hl,(Real.rpow_pos_of_pos h.bin.pos _).trans_le hr.low,hh,he,
        h.frame,h.target_bin hu hr,h.target_bin hu hs⟩
  · exact h.no none (some i) none c b .opposite hu.mem hu.mem hs.mem hr.mem
      ⟨by simp,h.signs _ _ hbc.symm,hl,(Real.rpow_pos_of_pos h.bin.pos _).trans_le hs.low,hh,
        by rwa [mul_comm],h.frame,h.target_bin hu hs,h.target_bin hu hr⟩

theorem safe : p.Safe (v^(-delta n)) (v^(beta n z)) (v^(0.04:ℝ)) (v^(0.42:ℝ)) (speedCut v) (v^(1.02:ℝ)) := by
  constructor
  · rintro (i|b) (j|c) hl ho <;> simp [ordinaryEdge,exterior] at ho
    exact h.ordinary_large (fun e => hl.1 (congrArg Sum.inl e))
  · rintro (i|b) (j|c) hl ho <;> simp [ordinaryEdge,exterior,link] at ho hl
    · exact h.target_large _ _
    · rw [p.flip]; exact h.target_large _ _
  · rintro (i|b) (j|c) hl ho <;> simp [ordinaryEdge,exterior] at ho
    exact h.slow_large (fun e => hl.1 (congrArg Sum.inl e))
  · rintro (i|b) (j|c) (k|e) hl hu hj hg <;> simp [link,exterior] at hl hu hj hg
    · exact h.two_o hl hu hj
    · exact h.mixed hl _
    · rw [mul_comm]; exact h.mixed hu _
    · exact h.opposite hj hg
    · rw [p.flip (.inr b) (.inl j),p.flip (.inr b) (.inl k)]
      exact h.shared hj _

end Clear

theorem Transport.covers (h : Transport n m B θ v z p a) (hb : ¬p.Safe (v^(-delta n)) (v^(beta n z)) (v^(0.04:ℝ)) (v^(0.42:ℝ)) (speedCut v) (v^(1.02:ℝ))) :
    a ∈ outer n m B θ v z := by
  by_contra hh
  exact hb (Clear.safe (show Clear n m B θ v z p a from ⟨h,hh⟩))

end SixSeven.Flight.Twin
