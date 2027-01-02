import Flight.Initial
import Flight.Necessary

/-! # Necessity of the departure alternatives, with asymptotic correction -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set
open scoped Classical
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (d : Triple n) (hm : ∀ i, 0 < m i)
    {c C M T b B : ℝ}

def correctedState (q u : Config (Fin n)) :=
  snapshot d hm q (scatter (d.my hm) (d.y hm q, d.p hm u)) u

theorem alternatives (hα : α = 1) (hM : 0 < M) (hT : 0 ≤ T)
    (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ v in atTop, ∀ x ∈ Ending m M T, x ∉ BoundedEnding hm M T →
      ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), (q 0,u 0) = x → Regular m q u (Icc 0 τ) →
      ∀ t ∈ Icc 0 τ, outgoing hm c C v d (q t,u t) →
      ∀ z : ℝ, 0.40 ≤ z → z ≤ 1 → b*v^z ≤ ‖d.p hm (u t)‖ → ‖d.p hm (u t)‖ ≤ B*v^z →
        badEdges d v z (correctedState d hm (q t) (u t)) := by
  obtain ⟨f,hf,hC',he⟩ := Fixed.exists_fixed d hm hT (amplitude_pos d hm hC)
    (by positivity : 0 < c/2)
  filter_upwards [f.valid hα,initial_bounds d hm hα hc hC,speed_bin d hm hb hB,
    outgoing_cone d hm hα hc hC] with v hv hi hw hcone x hx hex τ q u h₀ hr t ht ho z hz hz' hlo hhi
  obtain ⟨hl,hs,hu,hq⟩ := hi _ _ (hr.free t ht) ho
  obtain ⟨hl',hh'⟩ := hw z _ hlo hhi
  obtain ⟨hw',hs',hp⟩ := hcone _ (hr.free t ht) ho
  obtain ⟨Y,U,V,hY,hU,hE,hV,hP⟩ := path_of_cone hα hw' hs' hp
  have hμ := (d.my hm).μ_pos
  have hU' : U 0 = d.y hm (u t) := by
    rw [hU,initialU,Triple.p,inv_smul_smul₀ hμ.ne']
  intro hsafe
  apply necessary hm hM hx hex h₀ hr ht d (f.plan v z) hf
  intro q' u' hq' hu'
  let p : Scene d hm := ⟨q',u',Y,U,V,hE,by rw [hq',hY],by rw [hu',hU'],hV⟩
  refine ⟨p,rfl,rfl,hv z p ⟨hz,hz',?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_⟩
  · simpa only [Scene.w,p,hU'] using hl'
  · simpa only [Scene.w,p,hU'] using hh'
  · simpa only [Scene.r,p,hY] using hl
  · simpa only [Scene.r,p,hY] using hs
  · simpa only [p,hu',hC'] using hu
  · simpa only [p,hq',hC'] using hq
  · have hen : d.e hm (q t) (u t) ≤ -(c*v^2) := ho.2.2.2.2.2.2.2.1
    dsimp only [p]
    rw [hu',hq',he]
    linarith only [hen]
  · simp only [correctedState,snapshot,initialU,hP,inv_smul_smul₀ hμ.ne'] at hsafe
    simpa only [Network.start,Scene.net,p,hq',hu',hU'] using hsafe

end SixSeven.Flight
