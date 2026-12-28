import PinRow
import BlockTime
import RowLimit

/-! Bound prices even when there is interference. No clearance
hypothesis is used here. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule DyadLaw Function SwapScore Curl
noncomputable section
variable (d : Data) {K J L : ℕ} {t c a : ℝ} {Y : Prices d.g.m}
    {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {b : Keys.Label d.g.m}

theorem at_event (hw : w ∈ d.Q.S) (hs : d.screens K J) (hx : d.good x)
    (hb : b ∈ E d.C x) :
    let p := beforeKey d.C (d.B w) x b
    let S := d.charged K x
    d.Row K J S p ∧ d.Row K J S (p + bump b.1 d.C.τ) := by
  intro p S
  let B := d.B w
  have hz : B.z ∈ Set.Icc (1/4:ℝ) (1/2) := ⟨(ranges d.hd hw).2.1,(ranges d.hd hw).2.2.le⟩
  have hmem : b ∈ steps d.C B x := by
    rw [← List.mem_toFinset, steps, Keys.listed]
    exact hb
  obtain ⟨U,V,e⟩ := List.mem_iff_append.mp hmem
  have hn : (steps d.C B x).Nodup := Keys.nodup ..
  rw [e] at hn
  have h (l : ℕ) (hl : l ≤ (steps d.C B x).length) :
      d.Row K J S (SwapScore.finish d.C.τ (start d.C B) ((sites d.C B x).take l)) := by
    rw [after d.C B x hl]
    exact d.row hs hx B hz (d.prefix_mem w hw) hl
  have h₁ := h U.length (by rw [e]; simp)
  have h₂ := h (U.length+1) (by rw [e]; simp)
  have ep : p = SwapScore.finish d.C.τ (start d.C B) (U.map Prod.fst) := by
    change beforeKey d.C B x b = _
    rw [← before_eq_beforeKey _ hb, e, PairGain.before_eq _ _ _ hn]
  rw [ep]
  rw [sites, ← List.map_take, e, List.take_left] at h₁
  have et : (U ++ b :: V).take (U.length+1) = U ++ [b] := by
    simpa using (List.take_left (l₁ := U ++ [b]) (l₂ := V))
  rw [sites, ← List.map_take, e, et, List.map_append, finish_append] at h₂
  exact ⟨h₁,h₂⟩

theorem event_limit (hw : w ∈ d.Q.S) (hs : d.screens K J) (hx : d.good x)
    (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t) (hb : b ∈ E d.C x) (i : Fin d.g.m) :
    |delta b.1 d.C.τ (fun p => Y.price p i) (beforeKey d.C (d.B w) x b)| ≤
    2 * d.priceLimit K L t := by
  obtain ⟨hp,hq⟩ := d.at_event hw hs hx hb
  exact hp.delta_le d ht r _ _ hq

theorem pin_limit (hw : w ∈ d.Q.S) (hs : d.screens K J)
    (ht : Tests d.g Y) (r : d.MarginsOK K J L c a t) (hb : b ∈ E d.C x)
    {e : Keys.Label d.g.m} (he : e.1 ≠ b.1)
    (hg : ∃ u, d.good (update x e.1 u))
    (hl : 1 ≤ e.2) (hu : e.2 ≤ d.C.L) (hcap : e.2*d.C.τ ≤ d.b) :
    |delta b.1 d.C.τ (fun p => Y.price p e.1) (pinRow d.C (d.B w) x b e)| ≤
    2 * d.priceLimit K L t := by
  obtain ⟨u,hx⟩ := hg
  have hb' : b ∈ E d.C (update x e.1 u) := by
    rw [memE, y, update_of_ne he.symm]
    exact (memE ..).mp hb
  obtain ⟨hp,hq⟩ := d.at_event hw hs hx hb'
  have hvl := d.sizes.grid e.2 hl hu
  have hlow : d.T.τ ≤ (e.2:ℝ)*d.C.τ :=
    le_mul_of_one_le_left d.sizes.ht.le (by exact_mod_cast hl)
  rw [← pinRow_update (d.B w) he u]
  refine (hp.pin d hvl hlow hcap e.1).delta_le d ht r _ _ ?_
  have hq' := hq.pin d hvl hlow hcap e.1
  have hh (p : Profile d.g.m) (v : ℝ) :
      update p e.1 v + bump b.1 d.C.τ = update (p + bump b.1 d.C.τ) e.1 v := by
    funext i
    by_cases hi : i = e.1
    · simp [hi, bump, he]
    · rw [Pi.add_apply, update_of_ne hi, update_of_ne hi, Pi.add_apply]
  rw [hh]
  exact hq'

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.at_event
#print axioms Traffic.V2.Dyadic.Data.event_limit
#print axioms Traffic.V2.Dyadic.Data.pin_limit
