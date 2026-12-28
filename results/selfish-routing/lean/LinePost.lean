import PanelPost
import StampRamp
import DonorRow
import OwnLines

/-! Apply the rectangular transfer to each signed line in the
event sum. Endpoints use the actual finite offset mass at the
post-step level. No change of measure or limiting estimate yet. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Finset Schedule DyadLaw

variable (d : Data) (w : DyadLaw.Sample) (i : Fin d.g.m) (z : ℤ)

def massLine (l : ℕ) := d.keyMass (d.speedIndex w) (i,l) z

variable {d : Data} (a : Scale d) (F : Profile d.g.m → Profile d.g.m)
    (w : DyadLaw.Sample) (x : Fin d.g.m → ℕ) (i : Fin d.g.m) (z : ℤ) (r : ℝ) (p : ℕ)

def Scale.linePanel : Panel d.g.m :=
  d.T.panel (n := n d.N) (a.baseRow w x i z) (pred i) i

def Scale.lineCost :=
  let A := a.linePanel w x i z
  let M := d.massLine w i z
  A.top F M d.donor + A.bottom F M p + (A.crossing F M p d.donor +
    log (d.δ/(8*r)) * A.drop F (d.eventWeight (d.speedIndex w) i z) p
      (a.parentLevel w x i z))

variable {F w x i z r p}

theorem Scale.line_post (hF : Charges d.g F)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hc : 1 < d.clip*d.C.ν) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) (hp : p ∈ PinMass.levels r d.C.τ)
    (i : Fin d.g.m) (z : ℤ) :
    log (d.δ/(8*r)) * (d.siteWeight w i x z * a.signedLine F w x i z) ≤
      d.siteWeight w i x z * a.lineCost F w x i z r p := by
  by_cases hn : d.siteWeight w i x z = 0
  · simp [hn]
  obtain ⟨hs,hy,_,_⟩ := siteWeight_ne hn
  obtain ⟨h₁,h₂,h₃⟩ := d.donor_pin hτ hr hp
  obtain ⟨he,h₄,h₅⟩ := a.parent_bounds hχ hx hn
  have hlast := d.eventWeight_zero (d.speedIndex w) i z (d.C.L+1) hc hχ
    (hy.2.trans (sub_le_self _ (by positivity))) (Nat.le_succ _)
  have h := d.T.panel_post (a.baseRow_has hw hx i z) (pred_adjacent hs)
    (w := d.eventWeight (d.speedIndex w) i z) (d := d.massLine w i z) hF
    h₁ h₂ h₄ h₅ he (fun _ => rfl) hlast (fun _ => d.keyMass_nn ..)
    d.hd h₃ (by change d.C.τ ≤ r/2; linarith [d.sizes.ht]) d.donor_size.2.le hr
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (siteWeight_nn _ _ _ _)
  let A := a.linePanel w x i z
  let M := d.massLine w i z
  let H := log (d.δ/(8*r))
  let D := A.drop F (d.eventWeight (d.speedIndex w) i z) p (a.parentLevel w x i z)
  change H * (a.signedLine F w x i z - D) ≤
    A.top F M d.donor + A.bottom F M p + A.crossing F M p d.donor at h
  rw [mul_sub] at h
  exact (sub_le_iff_le_add.mp h).trans_eq (add_assoc ..)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.line_post
