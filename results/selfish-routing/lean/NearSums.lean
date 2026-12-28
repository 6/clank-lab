import NearBudget
import NearCatch

/-! Average the two nearby costs. Interchange the sums only after
reindexing the emitter relative to the affected site. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open DyadLaw Finset TripleLaw
variable {d : Data} {a : Scale d} {K J L W : ℕ} {c b t v r A : ℝ}
    {Y : Prices d.g.m} {w : DyadLaw.Sample}

local notation "N" => k d.N (Sigma.fst w)
local notation "V" => d.speedIndex w

theorem Scale.near_sum (a : Scale d) (Y : Prices d.g.m) (K J : ℕ) (r : ℝ)
    (hw : w ∈ d.Q.S) (γ : ℝ)
    (G : Fin d.g.m → Fin d.g.m → (Fin d.g.m → ℕ) → ℝ)
    (h : ∀ B, d.fits (N) B → ∀ u < (N), ∀ l < (N),
      d.offsets.avg (G (d.atSlot (N) B u) (d.atSlot (N) B l)) ≤
        γ * ∑ z ∈ d.nearKeys r (N) (V) B,
          (prod ((a.frozen (N) (V) (d.atSlot (N) B l) z).law a)).avg
            (a.nearTest Y K J (N) B (d.B w).z l u)) :
    d.offsets.avg (fun x => d.nearPairs w (fun i j => G i j x)) ≤
      γ * ∑ B ∈ range (2^w.1), a.nearBlock K r Y J w B := by
  let e := d.atSlot (N)
  let R B u l := G (e B u) (e B l)
  let T B u l z := (prod ((a.frozen (N) (V) (e B l) z).law a)).avg
    (a.nearTest Y K J (N) B (d.B w).z l u)
  let S := nearSlots (N) (d.q w.1)
  unfold nearPairs
  rw [Law.linear _ _ (fun B x => ∑ u ∈ range (N), ∑ l ∈ S u, R B u l x),mul_sum]
  refine sum_le_sum fun B hB => ?_
  have hb := block_fit (d := d) (mem.mp hw).1 (mem_range.mp hB)
  let Z := d.nearKeys r (N) (V) B
  change _ ≤ γ * ∑ z ∈ Z, ∑ u ∈ range (N), ∑ l ∈ S u, T B u l z
  rw [Law.linear _ _ (fun u x => ∑ l ∈ S u, R B u l x),sum_comm (s := Z),mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [Law.linear _ _ (R B u),sum_comm (s := Z),mul_sum]
  exact sum_le_sum fun l hl =>
    h B hb u (mem_range.mp hu) l (mem_range.mp (mem_filter.mp hl).1)

theorem Scale.Near.sent (H : a.Near K J r A) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v) :
    d.draw.dist.avg (fun u => d.nearCost Y u.1 u.2) ≤
      a.nearBudget K L W t v r a.params.edgeFee := by
  apply H.budget ht m bw (d.nearCost Y) a.params.edgeFee_pos.le
  intro w hw
  change d.offsets.avg (fun x => d.nearCost Y w x) ≤ _
  simp_rw [d.sent_sum Y w _ hw]
  exact a.near_sum Y K J r hw _ (fun i j x => ∑ q ∈ Icc 2 d.C.L, d.sent Y w i j x q)
    fun _ h _ hu _ hl => h.avg_sent hl hu H ht hw

theorem Scale.Near.caught (H : a.Near K J r A) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v) :
    d.draw.dist.avg (fun u => d.pinNear Y u.1 u.2 H.step) ≤
      a.nearBudget K L W t v r (a.params.edgeFee*d.pinFactor r) := by
  apply H.budget ht m bw (fun w x => d.pinNear Y w x H.step)
    (mul_nonneg a.params.edgeFee_pos.le (pinFactor_pos H.toReplay.pos).le)
  intro w hw
  simp_rw [d.caught_sum Y w _ H.step hw]
  exact a.near_sum Y K J r hw _ (fun i j x => ∑ q ∈ Icc 2 d.C.L, d.caught Y w i j x H.step q)
    fun _ h _ hu _ hl => h.avg_caught hl hu H ht hw

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.near_sum
#print axioms Traffic.V2.Dyadic.Data.Scale.Near.sent
#print axioms Traffic.V2.Dyadic.Data.Scale.Near.caught
