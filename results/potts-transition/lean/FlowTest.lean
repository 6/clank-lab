import FlowCap

/- A single finite flow specification for both tests. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
variable {d q N : Nat} {t : Odds}

def Transport (N : Nat) (bs rs : List (V d)) (j : Fin q) : Prop :=
  let W := bs.length * strength d
  let F := W * (2*d)
  ∃ w : Edge d → Rat,
    5 * dot (edges d N) w w ≤ ↑(32 * W * strength d : Nat) ∧
    ∀ s : V d → Fin q,
      (rs.length : Rat) * (dot (edges d N) w (diff N (lamp j s)) + ↑(source N bs j s)) =
      ↑(F * marksAt N rs j rs.length s : Nat)

def Test (t : Odds) (n N : Nat) (bs : List (V d)) (j : Fin q) : Prop :=
  bs ≠ [] → ∃ rs : List (V d),
    2*(t.u+t.v)^(bs.length*strength d*(2*d))*100000000 ≤ rs.length ∧
    Separated n N rs ∧ Transport N bs rs j

theorem slack {W : Nat} (hd : 1000000000 ≤ d) (hw : strength d ≤ W) :
    32 * W * strength d + 10 + 10 * (2*d) ≤ 10 * (W * (d/150)) := by
  unfold strength at *
  have h := Nat.mul_le_mul_left W (show 32*(d/500) + 20000 ≤ 10*(d/150) by omega)
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm W 32,Nat.mul_left_comm W 10] at h
  omega

private theorem clip {L S M : Nat} {x : Rat} (hl : 0 < L)
    (he : (L : Rat)*(x+S) = M) (ht : 0 < S - M/L) :
    x + ↑(S - M/L : Nat) ≤ 1 := by
  have ho : M < L*(M/L+1) := Nat.lt_mul_div_succ M hl
  have ha := Rat.natCast_le_natCast.mpr (Nat.le_of_lt ho)
  rw [Rat.natCast_mul,Rat.natCast_add] at ha
  have hb := Rat.le_of_mul_le_mul_left (Rat.le_trans (show (L : Rat)*(x+S) ≤ M by
    rw [he]; exact Rat.le_refl) ha) (Rat.natCast_pos.mpr hl)
  have hc := congrArg (fun k : Nat => (k : Rat))
    (Nat.sub_add_cancel (show M/L ≤ S by omega))
  rw [Rat.natCast_add] at hc
  grind

theorem compensated (hd : 1000000000 ≤ d) (hq : 0 < q) (ha : AtRisk d q t)
    {n : Nat} (hn : 0 < n) (hs : 1000 * hit d q t n < mass d q t n (wired n))
    (hN : 0 < N) {bs : List (V d)} {j : Fin q} (test : Test t n N bs j) :
    Compensated d q t N hq bs j := by
  intro hbs
  obtain ⟨rs,hl,hsep,w,hw,he⟩ := test hbs
  refine ⟨rs,hl,Conditioning.past hq hn hs rs hsep j,?_⟩
  let W := bs.length * strength d
  let F := W * (2*d)
  let J := W*(d/150)-2*d
  have h := slack hd (show strength d ≤ W from
    Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr hbs))
  have hJ : 32*W*strength d + 10 ≤ 10*J := by unfold J; omega
  apply moment_of_cap hN hq ha (F := F) (J := J) (j := j) _ (by change J + 2*d ≤ W*(d/150); unfold J; omega)
  · apply cap_of_flow w
    · have H := Rat.natCast_le_natCast.mpr hJ
      rw [Rat.natCast_add,Rat.natCast_mul 10 J] at H
      grind
    · intro s ht
      have hA : 0 < t.u+t.v := Nat.add_pos_left t.hu _
      have hL : 0 < rs.length := Nat.lt_of_lt_of_le
        (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hA)) (by decide)) hl
      exact clip hL (he s) ht
  · intro s
    apply Nat.le_trans (Nat.sub_le _ _)
    unfold F W source
    rw [Nat.mul_assoc]
    have hsum := Pressure.sumMono bs (f := fun x => strength d * colourCount N s x j)
      (g := fun _ => strength d * (2*d))
      (fun x _ => Nat.mul_le_mul_left _ (count_le N s x j))
    rwa [List.map_const',List.sum_replicate_nat] at hsum

structure Inputs (d q : Nat) : Prop where
  single : ∀ t : Odds, AtRisk d q t → q*t.v^(2*d) ≤ (t.u+t.v)^(2*d) →
    ∀ n, 0 < n → ∃ N, 0 < N ∧ ∀ x ∈ cube d N, ∀ j : Fin q, Test t n N [x] j
  packs : ∀ t, AtRisk d q t → WorstRow d q t → ∀ n, 0 < n →
    ∀ k c, ∃ N ≥ c, 0 < N ∧ ∀ xs bs, Leaves (zero d) k xs → Pack xs bs →
      ∀ j : Fin q, Test t n N bs j

theorem main_of_inputs (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (h : Inputs d q) : Claim d q := by
  apply SourceTest.main_of_inputs hd hq
  constructor
  · intro t ha hb
    obtain ⟨n,hn,hs⟩ := ha.1
    obtain ⟨N,hN,hh⟩ := h.single t ha hb n hn
    exact ⟨N,hN,fun x hx j => compensated hd (by omega) ha hn hs hN (hh x hx j)⟩
  · intro t ha hr k c
    obtain ⟨n,hn,hs⟩ := ha.1
    obtain ⟨N,hc,hN,hh⟩ := h.packs t ha hr n hn k c
    exact ⟨N,hc,fun xs bs hx hb =>
      compensated hd (by omega) ha hn hs hN (hh xs bs hx hb _)⟩

#print axioms main_of_inputs
end Potts.FlowTest
