import NearTime
import KeyFee
import EdgeSum
import PairRestore

/-! Pay a site on the frozen row. The test H is any nonnegative
function of that row. It can include an independent draw at a pin. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Function DyadLaw Margins TripleLaw Schedule
open scoped Classical
variable {d : Data} (a : Scale d) (w : DyadLaw.Sample) (i : Fin d.g.m)
    {r : ℝ} {x : Fin d.g.m → ℕ} {u : ℕ}

theorem refresh_mem (hx : x ∈ d.offsets.S) (hu : u ∈ d.P.S) :
    update x i u ∈ d.offsets.S :=
  (mem_product.mp (d.P.swap_mem i (x,u) (mem_product.mpr ⟨hx,hu⟩))).1

theorem Maps.row_update (f : Maps d) (x : Fin d.g.m → ℕ) (u : ℕ) :
    f.row (update x i u) = update (f.row x) i (f.level i u) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [row]
  simp only [row,update_of_ne h]

local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w
local notation "B" => block d.C.D (N) i
local notation "F" => a.frozen (N) (V) i
local notation "Z" => d.nearKeys r (N) (V) (B)

theorem Scale.edge_average (hf : fineClock d.C) (hg : a.regular) (hc : 2*a.c ≤ r)
    (G : (Fin d.g.m → ℕ) → ℕ → ℝ) (H : ℤ → (Fin d.g.m → ℕ) → ℝ)
    (hn : ∀ z ∈ (Z), ∀ y, a.params.Ready d.T.D y → 0 ≤ H z y)
    (h : ∀ x ∈ d.offsets.S, ∀ l ∈ Icc 2 d.C.L, 0 < G x l →
      let z := d.stamp (V) x (i,l)
      (i,l) ∈ E d.C x ∧ d.runningFrom r (N) (V) (B) z ∧
      (0 < x i ∧ x i < 2*d.clip) ∧ a.ξ ≤ a.params.p (l-1) ∧
      a.params.p (l-1) * G x l ≤ H z (((F) z).row x)) :
    d.offsets.avg (fun x => ∑ l ∈ Icc 2 d.C.L, G x l) ≤
    a.params.edgeFee * ∑ z ∈ (Z), (prod (((F) z).law a)).avg (H z) := by
  let R (z : ℤ) (x : Fin d.g.m → ℕ) := H z (((F) z).row x)
  have hr (z : ℤ) : (prod (((F) z).law a)).avg (H z) = d.offsets.avg (R z) :=
    (((F) z).transform a (H z)).symm
  simp_rw [hr]
  rw [← d.offsets.linear,← d.offsets.scale]
  unfold offsets
  rw [d.P.refresh i,d.P.refresh i (fun x => a.params.edgeFee * ∑ z ∈ (Z), R z x)]
  apply d.offsets.mono
  intro x hx
  let W (l u : ℕ) := G (update x i u) l
  let U (z : ℤ) (q : ℕ) := a.params.edgeFee * H z (update (((F) z).row x) i q)
  have hur (z : ℤ) :
      (((F) z).law a i).avg (U z) =
      d.P.avg (fun u => a.params.edgeFee * R z (update x i u)) := by
    rw [← Maps.avg]
    simp only [U,R,Maps.row_update]
  rw [d.P.linear _ (fun l u => G (update x i u) l)]
  refine (a.edge_sum w i (Z) W U ?_ ?_).trans_eq ?_
  · intro z hz q hq hq'
    exact mul_nonneg a.params.edgeFee_pos.le
      (hn _ hz _ ((((F) z).valid a hx).update i hq hq'))
  · intro l hl u hu hp
    let v := update x i u
    let e : Keys.Label d.g.m := (i,l)
    let z := d.keyAt (V) e u
    have heq : z = d.stamp (V) v e := by simp [z,v,e,stamp,keyAt]
    have h₀ := h v (refresh_mem i hx hu) l hl hp
    dsimp only at h₀
    rw [← heq] at h₀
    obtain ⟨he,hz,hclip,hp',hb⟩ := h₀
    refine ⟨mem_filter.mpr ⟨mem_image.mpr ⟨(e,u),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_univ _,hl⟩,hu⟩,rfl⟩,hz⟩,?_⟩
    have hu' : v i = u := update_self ..
    have hμ : d.P.μ u ≤ a.params.edgeFee * a.params.p (l-1) *
        (((F) z).law a i).μ (l-1) := by
      rw [← hu']
      exact a.event_fee hf hg hc he heq hz hclip hp'
    have hl' : ((F) z).level i u = l-1 := by
      rw [← hu']
      exact a.event_level hf he heq hz
    have he' : ((F) z).row v = update (((F) z).row x) i (l-1) := by
      rw [show v = update x i u from rfl,Maps.row_update,hl']
    rw [he'] at hb
    have hnn := (((F) z).law a i).prob (l-1) (show l-1 ∈ range (d.C.L+1) from
      mem_range.mpr (by have := (mem_Icc.mp hl).2; omega))
    refine (mul_le_mul_of_nonneg_right hμ hp.le).trans ?_
    exact le_trans (by dsimp only [W,v,z,e]; exact le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb a.params.edgeFee_pos.le) hnn)
  · simp_rw [hur,Law.scale]
    rw [d.P.linear _ (fun z u => R z (update x i u)),mul_sum]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.edge_average
