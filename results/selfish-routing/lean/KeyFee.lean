import EdgeCharge
import StampOwn

/-! At a fixed event the emitting site uses the strict test. The
mass of the individual offset is paid by the law of its pre-level. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Finset Schedule DyadLaw Margins
variable {d : Data} (a : Scale d) {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ}
    {e : Keys.Label d.g.m} {r : ℝ} {z : ℤ}

local notation "N" => k d.N (Sigma.fst w)
local notation "j" => d.speedIndex w

theorem Scale.fine_fee (hf : fineClock d.C) (i : Fin d.g.m) :
    a.params.ν*a.params.U ≤ a.params.τ/4 := by
  have hm : (1:ℝ) ≤ d.g.m := by exact_mod_cast (show 1 ≤ d.g.m by have := i.isLt; omega)
  have hb : 4 * (d.C.ν * (d.C.L * d.C.τ)) ≤
      (10 * (d.g.m:ℝ) + 1) * d.C.ν * (d.C.L * d.C.τ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hm]) hf.1.le)
        (mul_nonneg (Nat.cast_nonneg _) d.sizes.ht.le)
  rw [← a.params.cap_eq]
  change d.C.ν * (d.C.L * d.C.τ) ≤ d.C.τ / 4
  linarith only [hb,hf.2]

theorem Scale.event_level (hf : fineClock d.C) (he : e ∈ E d.C x)
    (hz : z = d.stamp (j) x e)
    (hr : d.runningFrom r (N) (j) (block d.C.D (N) e.1) z) :
    (a.frozen (N) (j) e.1 z).level e.1 (x e.1) = e.2 - 1 := by
  subst z
  have h := beforeKey_self (d.B w) he hf.1 hf.2 d.sizes.toRegular
  have eq : beforeKey d.C (d.B w) x e = a.baseRow w x e.1 (d.stamp (j) x e) :=
    a.row_from hf he hr (d.B w).z (d.q w.1)
  obtain ⟨hi,hl,_⟩ := ((memE ..).mp he).1
  rw [eq,Scale.baseRow,LevelWeights.Params.row,ite_eq_right (not_lt.mpr (show d.T.D ≤ e.1.val from hi))] at h
  refine Nat.cast_injective (R := ℝ) (mul_right_cancel₀ d.sizes.ht.ne' ?_)
  rw [Nat.cast_sub (by omega : 1 ≤ e.2),Nat.cast_one,sub_mul,one_mul]
  exact h

theorem Scale.event_fee (hf : fineClock d.C) (hg : a.regular) (hc : 2*a.c ≤ r)
    (he : e ∈ E d.C x) (hz : z = d.stamp (j) x e)
    (hr : d.runningFrom r (N) (j) (block d.C.D (N) e.1) z)
    (hu : 0 < x e.1 ∧ x e.1 < 2*d.clip)
    (hp : a.ξ ≤ a.params.p (e.2-1)) :
    d.P.μ (x e.1) ≤ a.params.edgeFee * a.params.p (e.2-1) *
      ((a.frozen (N) (j) e.1 z).law a e.1).μ (e.2-1) := by
  obtain ⟨hi,hl,hL⟩ := ((memE ..).mp he).1
  have hb : d.inBlock (N) (block d.C.D (N) e.1) e.1 := ⟨hi,rfl⟩
  obtain ⟨⟨u,hu'⟩,ht,hc'⟩ := hr.cut a hb hc
  have hlow : 2 ≤ e.2-1 := by
    by_contra! h
    rw [show e.2-1 = 1 by omega,LevelWeights.Params.p,Nat.cast_one,one_mul] at hp
    change a.params.ξ ≤ a.params.τ at hp
    linarith only [hp, a.params.tiny, a.params.ht]
  have hcap : e.2-1 < a.params.L := by change e.2-1 < d.C.L; omega
  have hpu : a.params.p (e.2-1) ≤ a.params.U :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap.le) a.params.ht.le).trans_eq
      a.params.cap_eq
  have hx : d.C.X (x e.1) =
      WidthMass.edge (d.timeAt (j) z e.1) d.C.τ d.C.ν (e.2-1+1) := by
    rw [WidthMass.edge,show e.2-1+1 = e.2 by omega,timeAt,hz,stamp_eq,
      keyTime,add_sub_cancel_right,y,add_sub_cancel_right]
  change _ ≤ _ * LawCell.μ a.params d.clip ((a.frozen (N) (j) e.1 z).level e.1) (e.2-1)
  rw [Scale.frozen,a.atKey_eq _ hb,show winTies e.1 e.1 = false by simp [winTies]]
  exact a.params.edge_charge hg.1 hu' ht hc' hp hpu hlow hcap
    (a.fine_fee hf e.1) hu.1 hu.2 hx

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.event_level
#print axioms Traffic.V2.Dyadic.Data.Scale.event_fee
