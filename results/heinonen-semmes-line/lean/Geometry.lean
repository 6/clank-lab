import Dimension

open MeasureTheory Metric
namespace LineCase
universe u

variable {X : Type u} [MetricSpace X]
variable {f : X → ℝ} {c a x y : X} {t r h : ℝ}

/-- The chain region of a center in its own closed projected slab. -/
def Region (f : X → ℝ) (c : X) (r h : ℝ) (x : X) : Prop :=
  Relation.ReflTransGen (fun u v => dist u v < h ∧ dist (f v) (f c) ≤ r) c x

/-- The component of a point in a slab whose projected center is fixed independently. -/
def SlabComponent (f : X → ℝ) (t r h : ℝ) (a x : X) : Prop :=
  dist (f a) t ≤ r ∧
    Relation.ReflTransGen (fun u v => dist u v < h ∧ dist (f v) t ≤ r) a x

/-- The open-ball cover condition with its constants specified. -/
def OpenBallCover (f : X → ℝ) (C : ℝ) (M : ℕ) : Prop :=
  ∀ t r : ℝ, 0 < r → ∃ S : Finset X, S.card ≤ M ∧
    ∀ x, dist (f x) t < r → ∃ z ∈ S, dist x z < C * r

theorem region_center : Region f c r h c := Relation.ReflTransGen.refl

theorem region_iff_slabComponent (hr : 0 ≤ r) :
    Region f c r h x ↔ SlabComponent f (f c) r h c x := by
  exact ⟨fun hx => ⟨by simpa, hx⟩, And.right⟩

private theorem chain_mem_slab
    (ha : dist (f a) t ≤ r)
    (hx : Relation.ReflTransGen (fun u v => dist u v < h ∧ dist (f v) t ≤ r) a x) :
    dist (f x) t ≤ r := by
  cases hx with
  | refl => exact ha
  | tail _ hstep => exact hstep.2

theorem SlabComponent.mem_slab (hx : SlabComponent f t r h a x) : dist (f x) t ≤ r :=
  chain_mem_slab hx.1 hx.2

theorem Region.mem_slab (hr : 0 ≤ r) (hx : Region f c r h x) :
    dist (f x) (f c) ≤ r :=
  ((region_iff_slabComponent hr).mp hx).mem_slab

theorem SlabComponent.refl (ha : dist (f a) t ≤ r) : SlabComponent f t r h a a :=
  ⟨ha, Relation.ReflTransGen.refl⟩

theorem SlabComponent.step (hx : SlabComponent f t r h a x)
    (hxy : dist x y < h) (hy : dist (f y) t ≤ r) : SlabComponent f t r h a y :=
  ⟨hx.1, hx.2.tail ⟨hxy, hy⟩⟩

theorem SlabComponent.symm (hx : SlabComponent f t r h a x) : SlabComponent f t r h x a := by
  obtain ⟨ha, hax⟩ := hx
  induction hax with
  | refl => exact SlabComponent.refl ha
  | @tail z y hz hzy ih =>
    refine ⟨hzy.2, ih.2.head ?_⟩
    exact ⟨by simpa [dist_comm] using hzy.1, chain_mem_slab ha hz⟩

theorem SlabComponent.trans (hx : SlabComponent f t r h a x)
    (hy : SlabComponent f t r h x y) : SlabComponent f t r h a y :=
  ⟨hx.1, hx.2.trans hy.2⟩

theorem SlabComponent.eq_of_mem (hx : SlabComponent f t r h a x) :
    SlabComponent f t r h a = SlabComponent f t r h x := by
  funext y
  exact propext ⟨hx.symm.trans, hx.trans⟩

theorem SlabComponent.separated (hx : SlabComponent f t r h a x)
    (hy : dist (f y) t ≤ r) (hy' : ¬ SlabComponent f t r h a y) : h ≤ dist x y :=
  le_of_not_gt (fun hxy => hy' (hx.step hxy hy))

theorem SlabComponent.isClosed (hf : Continuous f) (hh : 0 < h) :
    IsClosed {x | SlabComponent f t r h a x} := by
  let U : Set X := {x | SlabComponent f t r h a x}
  let S : Set X := f ⁻¹' closedBall t r
  have hS : IsClosed S := isClosed_closedBall.preimage hf
  change IsClosed U
  apply isOpen_compl_iff.mp
  rw [Metric.isOpen_iff]
  intro x hx
  by_cases hxS : x ∈ S
  · refine ⟨h, hh, ?_⟩
    intro y hy hyU
    exact hx ((show SlabComponent f t r h a y from hyU).step hy hxS)
  · obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl x hxS
    exact ⟨d, hd, fun y hy hyU =>
      hball hy (show SlabComponent f t r h a y from hyU).mem_slab⟩

theorem Region.step (hx : Region f c r h x)
    (hxy : dist x y < h) (hy : dist (f y) (f c) ≤ r) : Region f c r h y :=
  Relation.ReflTransGen.tail hx ⟨hxy, hy⟩

theorem Region.separated (hx : Region f c r h x)
    (hy : dist (f y) (f c) ≤ r) (hy' : ¬ Region f c r h y) : h ≤ dist x y :=
  le_of_not_gt (fun hxy => hy' (hx.step hxy hy))

theorem Region.isClosed (hf : Continuous f) (hr : 0 ≤ r) (hh : 0 < h) :
    IsClosed {x | Region f c r h x} := by
  have heq : {x | Region f c r h x} = {x | SlabComponent f (f c) r h c x} :=
    Set.ext fun _ => region_iff_slabComponent hr
  rw [heq]
  exact SlabComponent.isClosed hf hh

theorem SlabComponent.ball_subset (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hx : SlabComponent f t r h a x) {d : ℝ}
    (hd : d ≤ h) (hm : dist (f x) t + d ≤ r) :
    ball x d ⊆ {y | SlabComponent f t r h a y} := by
  intro y hy
  have hxy : dist x y < d := by simpa [mem_ball, dist_comm] using hy
  refine hx.step (hxy.trans_le hd) ?_
  calc
    dist (f y) t ≤ dist (f y) (f x) + dist (f x) t := dist_triangle ..
    _ ≤ dist (f x) t + d := by
      have hl := hf y x
      rw [dist_comm y x] at hl
      linarith
    _ ≤ r := hm

theorem Region.ball_subset (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {d : ℝ} (hdr : d ≤ r) (hdh : d ≤ h) : ball c d ⊆ {x | Region f c r h x} := by
  intro x hx
  exact region_center.step (by simpa [dist_comm] using (mem_ball.mp hx).trans_le hdh)
    ((hf x c).trans ((mem_ball.mp hx).le.trans hdr))

theorem Region.mono {r' h' : ℝ} (hr : r ≤ r') (hh : h ≤ h')
    (hx : Region f c r h x) : Region f c r' h' x :=
  Relation.ReflTransGen.mono
    (fun _ _ hstep => ⟨hstep.1.trans_le hh, hstep.2.trans hr⟩) _ _ hx

theorem SlabComponent.subset_region {r' h' : ℝ}
    (ha : Region f c r' h' a) (hr : dist (f a) (f c) + r ≤ r')
    (hh : h ≤ h') :
    {x | SlabComponent f (f a) r h a x} ⊆ {x | Region f c r' h' x} := by
  intro x hx
  exact Relation.ReflTransGen.trans ha
    (Relation.ReflTransGen.mono (fun _ z hstep => ⟨hstep.1.trans_le hh, by
      have hz := dist_triangle (f z) (f a) (f c)
      linarith [hstep.2]⟩) _ _ (show SlabComponent f (f a) r h a x from hx).2)

theorem Region.subset_region {r' h' : ℝ} (ha : Region f c r' h' a)
    (hr : dist (f a) (f c) + r ≤ r') (hh : h ≤ h') :
    {x | Region f a r h x} ⊆ {x | Region f c r' h' x} := by
  intro x hx
  exact Relation.ReflTransGen.trans ha
    (Relation.ReflTransGen.mono (fun _ z hstep => ⟨hstep.1.trans_le hh, by
      have hz := dist_triangle (f z) (f a) (f c)
      linarith [hstep.2]⟩) _ _ hx)

theorem wideRegion_nesting (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {s S : ℝ} (hs : 0 < S) (hscale : 2 * s ≤ S) (hac : dist a c ≤ 2 * s) :
    {x | Region f a (16*s) (4*s) x} ⊆ {x | Region f c (16*S) (4*S) x} := by
  have hl := hf a c
  have ha : Region f c (16*S) (4*S) a :=
    region_center.step (by rw [dist_comm]; linarith) (by linarith)
  exact Region.subset_region ha (by linarith) (by linarith)

/-- Any narrow component with a witness in the wide ball lies in the wide region. -/
theorem narrowComponent_subset_wide {s b : ℝ}
    (hs : 0 < s) (hb : b ≤ 4) (hac : dist a c < 4*s) :
    {x | SlabComponent f (f c) (b*s) (b*s) a x} ⊆
      {x | Region f c (16*s) (4*s) x} := by
  intro x hx
  change SlabComponent f (f c) (b*s) (b*s) a x at hx
  have hh := mul_le_mul_of_nonneg_right hb hs.le
  have hr : b*s ≤ 16*s := by linarith
  exact Relation.ReflTransGen.trans
    (region_center.step (by simpa [dist_comm] using hac) (hx.1.trans hr))
    (Relation.ReflTransGen.mono
      (fun _ _ hstep => ⟨hstep.1.trans_le hh, hstep.2.trans hr⟩) _ _ hx.2)

private theorem first_passage (ha : dist (f a) t ≤ r) {d : ℝ} (hd : 0 ≤ d) (hh : 0 < h)
    (hx : Relation.ReflTransGen (fun u v => dist u v < h ∧ dist (f v) t ≤ r) a x)
    (hreach : d ≤ dist a x) :
    ∃ y : X, dist (f y) t ≤ r ∧ d ≤ dist a y ∧ dist a y < d + h := by
  induction hx with
  | refl =>
    refine ⟨a, ha, hreach, ?_⟩
    simpa only [dist_self] using add_pos_of_nonneg_of_pos hd hh
  | @tail z y _ hzy ih =>
    by_cases hz : d ≤ dist a z
    · exact ih hz
    · exact ⟨y, hzy.2, hreach, by
        have ht := dist_triangle a z y
        linarith [hzy.1]⟩

/-- First passages through regularly spaced radii must use distinct cover balls. -/
theorem SlabComponent.dist_lt_of_cover {C : ℝ} {M : ℕ}
    (hcover : OpenBallCover f C M) (hC : 1 ≤ C) (hr : 0 < r) (hh : 0 < h)
    (hx : SlabComponent f t r h a x) :
    dist a x < (M : ℝ) * (4*C*r + h) := by
  classical
  let L := 4*C*r + h
  have hL : 0 < L := by dsimp [L]; positivity
  by_contra! hd
  change (M : ℝ) * L ≤ dist a x at hd
  obtain ⟨S, hS, hs⟩ := hcover t (2*r) (by positivity)
  have crosses (i : Fin (M+1)) :
      ∃ y : X, dist (f y) t ≤ r ∧ (i.val : ℝ)*L ≤ dist a y ∧
        dist a y < (i.val : ℝ)*L + h := by
    apply first_passage hx.1 (by positivity) hh hx.2
    have hi : (i.val : ℝ) ≤ M := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact (mul_le_mul_of_nonneg_right hi hL.le).trans hd
  choose p hp using crosses
  have covers (i : Fin (M+1)) : ∃ z ∈ S, dist (p i) z < C*(2*r) :=
    hs (p i) (by linarith [(hp i).1])
  choose z hz hzdist using covers
  have hdistinct {i j : Fin (M+1)} (hij : i < j) (heq : z i = z j) : False := by
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hgap := mul_le_mul_of_nonneg_right hij' hL.le
    have hu := (hp i).2.2
    have hv := (hp j).2.1
    have hd1 := hzdist i
    have hd2 := hzdist j
    rw [← heq, dist_comm (p j) (z i)] at hd2
    have ht := dist_triangle a (p i) (p j)
    have ht' := dist_triangle (p i) (z i) (p j)
    dsimp [L] at hgap hu hv
    nlinarith
  let g : Fin (M+1) → S := fun i => ⟨z i, hz i⟩
  have hg : Function.Injective g := by
    intro i j hij
    have heq : z i = z j := congrArg Subtype.val hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hdistinct h heq).elim
    · exact h
    · exact (hdistinct h heq.symm).elim
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  omega

/-- A common diameter constant for wide and narrow chain components. -/
def regionDiameterConstant (C : ℝ) (M : ℕ) : ℝ := M * (64*C + 4) + 4

theorem regionDiameterConstant_pos {C : ℝ} {M : ℕ} (hC : 1 ≤ C) :
    0 < regionDiameterConstant C M := by
  unfold regionDiameterConstant
  positivity

theorem wideComponent_dist_le {C : ℝ} {M : ℕ} {s : ℝ}
    (hcover : OpenBallCover f C M) (hC : 1 ≤ C) (hs : 0 < s)
    (hx : SlabComponent f t (16*s) (4*s) a x)
    (hy : SlabComponent f t (16*s) (4*s) a y) :
    dist x y ≤ regionDiameterConstant C M * s := by
  have hd := (hx.symm.trans hy).dist_lt_of_cover hcover hC (by positivity) (by positivity)
  apply hd.le.trans
  unfold regionDiameterConstant
  nlinarith

theorem wideRegion_dist_le {C : ℝ} {M : ℕ} {s : ℝ}
    (hcover : OpenBallCover f C M) (hC : 1 ≤ C) (hs : 0 < s)
    (hx : Region f c (16*s) (4*s) x) (hy : Region f c (16*s) (4*s) y) :
    dist x y ≤ regionDiameterConstant C M * s :=
  wideComponent_dist_le hcover hC hs
    ((region_iff_slabComponent (by positivity)).mp hx)
    ((region_iff_slabComponent (by positivity)).mp hy)

theorem narrowComponent_dist_le {C : ℝ} {M : ℕ} {b s : ℝ}
    (hcover : OpenBallCover f C M) (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s)
    (hx : SlabComponent f t (b*s) (b*s) a x)
    (hy : SlabComponent f t (b*s) (b*s) a y) :
    dist x y ≤ regionDiameterConstant C M * b * s := by
  have hs' : 0 < b*s := mul_pos hb hs
  have widen {z : X} (hz : SlabComponent f t (b*s) (b*s) a z) :
      SlabComponent f t (16*(b*s)) (4*(b*s)) a z := by
    refine ⟨hz.1.trans (by linarith), Relation.ReflTransGen.mono ?_ _ _ hz.2⟩
    intro u v huv
    exact ⟨huv.1.trans_le (by linarith), huv.2.trans (by linarith)⟩
  simpa only [mul_assoc] using wideComponent_dist_le hcover hC hs' (widen hx) (widen hy)

theorem narrowRegion_dist_le {C : ℝ} {M : ℕ} {b s : ℝ}
    (hcover : OpenBallCover f C M) (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s)
    (hx : Region f c (b*s) (b*s) x) (hy : Region f c (b*s) (b*s) y) :
    dist x y ≤ regionDiameterConstant C M * b * s :=
  narrowComponent_dist_le hcover hC hb hs
    ((region_iff_slabComponent (by positivity)).mp hx)
    ((region_iff_slabComponent (by positivity)).mp hy)


variable [MeasurableSpace X] {μ : Measure X}

/-- The one-dimensional growth bounds with their constant specified. -/
def OneGrowth (μ : Measure X) (A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ (x : X) (r : ℝ), 0 < r → (∃ a b : X, r < dist a b) →
    ENNReal.ofReal (r / A) ≤ μ (ball x r) ∧ μ (ball x r) ≤ ENNReal.ofReal (A * r)

theorem growth_one_iff : Growth μ 1 ↔ ∃ A, OneGrowth μ A := by
  simp [Growth, OneGrowth]

variable [BorelSpace X]

/-- Packing by disjoint balls of radius `ε*s/3` and a single projected interval. -/
theorem finset_card_le_packing {A W K ε s : ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hg : OneGrowth μ A) (hm : CoverMass μ f 1 W) (hW : 0 ≤ W)
    (hK : 0 ≤ K) (hε : 0 < ε) (hs : 0 < s)
    (hdiam : ∃ a b : X, ε*s/3 < dist a b)
    (c : X) (T : Finset X) (hball : ∀ x ∈ T, dist x c ≤ K*s)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε*s ≤ dist x y) :
    (T.card : ℝ) ≤ A*W*(3*K + ε)/ε := by
  let ρ := ε*s/3
  let R := K*s + ρ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 < A := zero_lt_one.trans_le hg.1
  have hdisj : Set.PairwiseDisjoint (T : Set X) (fun x => ball x ρ) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hzx hzy => ?_
    have ht := dist_triangle x z y
    have hd := hsep x hx y hy hxy
    have hz1 := mem_ball.mp hzx
    have hz2 := mem_ball.mp hzy
    rw [dist_comm z x] at hz1
    dsimp [ρ] at hz1 hz2 hρ
    linarith
  have hsub : (⋃ x ∈ T, ball x ρ) ⊆ f ⁻¹' closedBall (f c) R := by
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hxT, hzx⟩ := Set.mem_iUnion.mp hx
    change dist (f z) (f c) ≤ R
    calc
      dist (f z) (f c) ≤ dist z c := hf z c
      _ ≤ dist z x + dist x c := dist_triangle ..
      _ ≤ R := by dsimp [R]; linarith [mem_ball.mp hzx, hball x hxT]
  have hupper : (∑ x ∈ T, μ (ball x ρ)) ≤ ENNReal.ofReal (W*R) := by
    rw [← measure_biUnion_finset (μ := μ) hdisj (fun _ _ => isOpen_ball.measurableSet)]
    exact (measure_mono hsub).trans (by simpa using hm (f c) R hR)
  have hlower : (∑ _x ∈ T, ENNReal.ofReal (ρ/A)) ≤ ∑ x ∈ T, μ (ball x ρ) :=
    Finset.sum_le_sum (fun x _ => (hg.2 x ρ hρ hdiam).1)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at hlower
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW hR.le)).mp (hlower.trans hupper)
  simp only [Finset.sum_const, nsmul_eq_mul] at hreal
  rw [← mul_div_assoc, div_le_iff₀ hA] at hreal
  dsimp [R, ρ] at hreal
  apply (le_div_iff₀ hε).2
  apply (mul_le_mul_iff_right₀ hs).1
  nlinarith only [hreal]

/-- One integer bounds all finite separated sets at the indicated scales. -/
theorem uniform_packing {A W K ε : ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hg : OneGrowth μ A) (hm : CoverMass μ f 1 W) (hW : 0 ≤ W)
    (hK : 0 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ P : ℕ, ∀ (s : ℝ), 0 < s → (∃ a b : X, s ≤ dist a b) →
      ∀ (c : X) (T : Finset X), (∀ x ∈ T, dist x c ≤ K*s) →
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε*s ≤ dist x y) → T.card ≤ P := by
  obtain ⟨P, hP⟩ := exists_nat_ge (A*W*(3*K + ε)/ε)
  refine ⟨P, fun s hs hdiam c T hball hsep => ?_⟩
  have hsmall : ∃ a b : X, ε*s/3 < dist a b := by
    obtain ⟨a,b,hab⟩ := hdiam
    have hεs := mul_le_mul_of_nonneg_right hε₁ hs.le
    exact ⟨a,b,by linarith⟩
  exact_mod_cast (finset_card_le_packing hf hg hm hW hK hε hs hsmall c T hball hsep).trans hP

end LineCase
