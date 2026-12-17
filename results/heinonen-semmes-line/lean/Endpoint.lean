import Selection
import Local
import Geometry
import Default
import Pair
import Scaffold
import Chains
/- Realize the frame hypotheses and conclude. -/
open Finset MeasureTheory Metric
open scoped Classical
namespace LineCase
noncomputable section
universe u
variable {X : Type u} [MetricSpace X] [MeasurableSpace X]
variable {μ : Measure X} {F : Finset X} {P : ℕ} {K δ B : ℝ} {f : X → ℝ}
variable {D : Frame X f F P K}

variable [BorelSpace X] {A W C b s e : ℝ} {M : ℕ}

private theorem makeEvent
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (cov : OpenBallCover f C M) (hC : 1 ≤ C)
    (hK : K = regionDiameterConstant C M) (hk : 4 ≤ K)
    (hs : 0 < s) (hA : 1 ≤ A) (hW : 1 ≤ W)
    (hb : 0 < b) (hb1 : b < 1) (hb2 : K*b < 1/2)
    (hd : 0 < δ) (hdb : δ < b/32) (hdm : δ < b/(64*A*W))
    (he : 0 < e) (he' : 2*e < δ/10)
    (growth : LocalGrowthAt μ A s) (cover : CoverMass μ f 1 W)
    (c z : X) (hlo : s/2 ≤ dist c z) (hhi : dist c z < 3*s)
    (gap : dist (f c) (f z) < 3*e*s) :
    ∃ E : Event μ f (Region f c (16*s) (4*s)) c s δ K (2*A/δ),
      ∀ x y, dist x c < e*s → dist y z < e*s → |E.p x - E.p y| = 1 := by
  let U := {x | Region f c (16*s) (4*s) x}
  let L (a : X) := {x | SlabComponent f (f c) (b*s) (b*s) a x}
  have p := mul_pos he hs
  have eb := mul_lt_mul_of_pos_right (show 4*e < b by linarith) hs
  have hc : c ∈ L c := SlabComponent.refl (by rw [dist_self]; positivity)
  have hz : z ∈ L z := SlabComponent.refl (by rw [dist_comm]; linarith)
  have part (a : X) (ha : dist a c < 4*s) : SlabPart (LocalSlab f U (f c) (b*s)) (L a) (b*s) := by
    constructor
    · intro x hx
      have hh := SlabComponent.mem_slab hx
      rw [Real.dist_eq, abs_le] at hh
      exact ⟨narrowComponent_subset_wide hs (by linarith) ha hx, by linarith, by linarith⟩
    · rintro x hx y ⟨_,h1,h2⟩ hy
      exact SlabComponent.separated hx (by rw [Real.dist_eq, abs_le]; constructor <;> linarith) hy
  have disj : Disjoint (L c) (L z) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h := narrowComponent_dist_le cov hC hb hs hc
      (SlabComponent.trans hx (SlabComponent.symm hy))
    rw [← hK] at h
    linarith [mul_lt_mul_of_pos_right hb2 hs]
  have thick := localSlab_thick_of_wide (U := U) (c := c) lip hs hb1
    (fun _ hx _ h1 h2 => Region.step hx h1 (by rwa [Real.dist_eq]))
  obtain ⟨q,j,H⟩ := local_marked_pair c z lip hs hA hW hb hb1 hd hdb hdm
    (by positivity : 0 < 2*e) he' growth cover thick
    (part c (by rw [dist_self]; positivity)) (part z (by rw [dist_comm]; linarith))
    disj hc hz (by linarith)
  have fee (x y : X) (hx : x ∈ U) (hy : y ∈ U) (hdist : dist x y < δ*s) :
      Remote μ f x y (δ*s) ((3*K+4)*s) (2*A/δ) (s * (q x - q y)) := by
    rcases H.charge_pair hx hy hdist with h | ⟨T,hm,ht,hfar,hfee⟩
    · exact ⟨∅,MeasurableSet.empty,Set.empty_subset _, by simp, by simp [h]⟩
    have cont : Continuous f := Metric.continuous_iff.mpr fun x _ h =>
      ⟨_,h,fun y hy => (lip y x).trans_lt hy⟩
    refine ⟨T ∩ f ⁻¹' Set.uIcc (f x) (f y), hm.inter (cont.measurable isClosed_Icc.measurableSet),
      Set.inter_subset_right, fun a ha => ⟨hfar _ ha.1,?_⟩,?_⟩
    · have hu := wideRegion_dist_le cov hC hs hx (ht ha.1)
      rw [← hK] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hs.le)
    · rw [abs_mul, abs_of_pos hs]; exact hfee
  refine ⟨⟨q,j,fun x => abs_le.mpr ⟨by linarith [(H.bounds x).1],(H.bounds x).2⟩,
    by rcases H.jump with h|h <;> simp [h],
    fun x h => H.left x (by linarith [mul_lt_mul_of_pos_right hb1 hs]),
    fun x h => H.right x (by linarith [mul_lt_mul_of_pos_right hb1 hs]), fee⟩, ?_⟩
  intro x y hx hy
  have dx := (lip x c).trans_lt hx
  have dy := (dist_triangle (f y) (f z) (f c)).trans
    (add_le_add (lip y z) (dist_comm (f z) (f c)).le)
  have mx : x ∈ L c := SlabComponent.step hc (by rw [dist_comm]; linarith) (by linarith)
  have my : y ∈ L z := SlabComponent.step hz (by rw [dist_comm]; linarith) (by linarith)
  rw [Real.dist_eq] at dx dy
  change |q x - q y| = 1
  rcases H.central with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rw [h1 x mx (by linarith), h2 y my (by linarith)] <;> norm_num


private theorem defaults (D : Frame X f F P K) (hg : OneGrowth μ A)
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hm : CoverMass μ f 1 W) (hd : 0 < δ) (hd' : δ ≤ 1)
    (diam : ∀ i, ∃ a b : X, D.s i ≤ dist a b) :
    Nonempty (Defaults D μ (2*A/δ)) := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hg.1
  have fin (i : ℕ) (c : X) : μ (ball c (D.s i)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((measure_mono ?_).trans (hm (f c) _ (D.pos i)))
    intro z hz
    exact mem_closedBall.mpr ((lip z c).trans (mem_ball.mp hz).le)
  have ml (i : ℕ) (c : X) : D.s i / (2*A) ≤ μ.real (ball c (D.s i)) := by
    obtain ⟨a,b,h⟩ := diam i
    have hp := D.pos i
    have hh := (hg.2 c (D.s i/2) (by positivity) ⟨a,b,by linarith⟩).1
    have hh' := ENNReal.toReal_mono (fin i c)
      (hh.trans (measure_mono (ball_subset_ball (by linarith : D.s i/2 ≤ D.s i))))
    rw [ENNReal.toReal_ofReal (by positivity), div_div] at hh'
    exact hh'
  choose q bound left right fee using fun i c =>
    defaultProfile lip c (D.s i) A (D.pos i) ha (fin i c) (ml i c)
  refine ⟨⟨q,bound,left,right,fun i c x y => (fee i c x y).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_div_self (by positivity) hd hd') measureReal_nonneg

private theorem normalized_profiles (hg : Growth μ 1) (hf : Regular f)
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y) : Profiles f := by
  rcases subsingleton_or_nontrivial X with h|h
  · refine ⟨1,1,1,1,one_pos,one_pos,one_pos,fun _ => ⟨fun _ _ => 0, fun x _ y _ => ?_⟩⟩
    rw [Subsingleton.elim x y]
    simp
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨w,hw,hm⟩ := projected le_rfl hg hf x y hxy
  let W := max w 1
  have hW : 1 ≤ W := le_max_right _ _
  have hw' : 0 < W := by linarith
  have cov : CoverMass μ f 1 W := by
    intro t r hr
    exact (hm t r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  obtain ⟨A,ga⟩ := growth_one_iff.mp hg
  have ha : 0 < A := zero_lt_one.trans_le ga.1
  obtain ⟨C,M,hC,_,hc⟩ := hf
  let K := regionDiameterConstant C M
  have hk : 4 ≤ K := by
    unfold K regionDiameterConstant
    have : 0 < C := by linarith
    exact le_add_of_nonneg_left (by positivity)
  have hk' : 0 < K := by linarith
  obtain ⟨b,hb,hb'⟩ := exists_between (by positivity : (0:ℝ) < min 1 ((1/2)/K))
  obtain ⟨hb1,hb2⟩ := lt_min_iff.mp hb'
  obtain ⟨d,hd,hd'⟩ := exists_between (by positivity : (0:ℝ) < min (b/32) (b/(64*A*W)))
  obtain ⟨hdb,hdm⟩ := lt_min_iff.mp hd'
  obtain ⟨e,he,hed⟩ := exists_between (by positivity : (0:ℝ) < d/20)
  have he' : e ≤ 1/16 := by linarith
  obtain ⟨P,pack⟩ := uniform_packing lip ga cov hw'.le (by positivity : 0 ≤ 2*K+2)
    he (by linarith)
  apply profiles_from_frames (P := P) (n := (P+1)*(P+1)) hk (by linarith) hd
    (by positivity : 0 ≤ 2*A/d) lip hw' (slabMass hw' cov) he
  intro F hF
  let U (s : ℝ) (c : X) := Region f c (16*s) (4*s)
  obtain ⟨D,hu,sub,net,diam⟩ := scaffold (f := f) (P := P) hF e he he' hk U
    (fun r hr c z h x hx => wideRegion_nesting lip hr
      (by linarith : 2*(r/2) ≤ r) (by linarith : dist c z ≤ 2*(r/2)) hx)
    (fun r hr c x h => Region.step region_center (by rwa [dist_comm]) (by linarith [lip x c]))
    (fun r hr c x y h hx hy => le_of_not_gt fun hn =>
      hy (Region.step hx (by linarith) (by linarith [lip y x, dist_triangle (f y) (f x) (f c), dist_comm x y])))
    (fun _ hr _ _ hx => wideRegion_dist_le hc hC hr hx region_center)
    (fun r hr diam x S h1 h2 => pack r hr diam x S
      (fun c h => by rw [dist_comm]; exact h1 c h) h2)
  refine ⟨D,defaults D ga lip cov hd (by linarith) diam,
    pairs D μ d (2*A/d) e hk he he' lip sub net ?_⟩
  intro i c _ z _ lo hi gap
  rw [hu]
  apply makeEvent lip hc hC rfl hk (D.pos i) ga.1 hW hb hb1
    ((lt_div_iff₀' hk').mp hb2) hd hdb hdm he (by linarith) _ cov c z lo hi gap
  obtain ⟨a,b,h⟩ := diam i
  exact fun x r hr hr' => ga.2 x r hr ⟨a,b,hr'.trans_le h⟩

theorem profiles (hg : Growth μ 1) (hf : Regular f) : Profiles f := by
  obtain ⟨g,hg',lip,shorter⟩ := normalize hf
  obtain ⟨n,t,a,b,ht,ha,hb,H⟩ := normalized_profiles hg hg' lip
  refine ⟨n,t,a,b,ht,ha,hb,fun S => ?_⟩
  obtain ⟨p,hp⟩ := H S
  exact ⟨p, fun x hx y hy => ⟨(hp x hx y hy).1,
    fun h => (hp x hx y hy).2 ((shorter x y).trans_lt h)⟩⟩

theorem heinonen_semmes_line : Claim.{u} :=
  main_of_inputs ⟨fun _ _ _ _ _ _ _ => dimension, chains, fun _ _ _ _ _ _ => profiles⟩


end
end LineCase
