import Griggs.Flow

/-!
# Hall's Marriage Theorem, Uniform NMP Flows, 3-Layer Menger, and Rank-3 Padding

All four combinatorial workhorses are proved from first principles using `Griggs.Flow`:
1. `hall_marriage`: Hall's Marriage Theorem on `BipGraph a b`.
2. `uniform_nmp_flow`: Exact integer uniform NMP flow (`∑_v w u v = b`, `∑_u w u v = a`),
   proved via Hall's Marriage Theorem on the `b × a` blow-up.
3. `menger_three_layer`: Menger's vertex-disjoint paths theorem on a 3-layer graph
   `L_0 → L_1 → L_3`.
4. `rank3_pad_bottom` and `rank3_contract_01_eq`: padding the smaller outer level of a rank-3
   poset with ghosts and contracting equal outer/middle levels `r_0 = r_1` to rank 2.
-/

namespace Griggs

open Classical

/-! ## Indexing helpers for block-partitioned networks on `Fin N` -/

/-- Extract the local index `Fin len` if `x : Fin N` lies in `[lo, lo + len)`. -/
def getIdx {N : Nat} (lo len : Nat) (x : Fin N) : Option (Fin len) :=
  if h : lo ≤ x.val ∧ x.val < lo + len then some ⟨x.val - lo, by omega⟩ else none

theorem getIdx_of_val {N : Nat} (lo len : Nat) (x : Fin N) (i : Fin len)
    (hx : x.val = lo + i.val) :
    getIdx lo len x = some i := by
  unfold getIdx
  split
  · exact congrArg some (Fin.ext (by dsimp; omega))
  · next hn => exfalso; exact hn ⟨by omega, by omega⟩

theorem getIdx_none {N : Nat} (lo len : Nat) (x : Fin N)
    (h : ¬ (lo ≤ x.val ∧ x.val < lo + len)) :
    getIdx lo len x = none := by
  unfold getIdx
  split
  · next hp => exfalso; exact h hp
  · rfl

theorem getIdx_eq_some_iff {N : Nat} (lo len : Nat) (hhi : lo + len ≤ N) (x : Fin N) (i : Fin len) :
    getIdx lo len x = some i ↔ x = ⟨lo + i.val, by omega⟩ := by
  constructor
  · intro h
    unfold getIdx at h
    split at h
    · injection h with hi
      have hv : x.val - lo = i.val := congrArg Fin.val hi
      exact Fin.ext (by dsimp; omega)
    · cases h
  · intro h; exact getIdx_of_val lo len x i (by rw [h])

/-- Sum of a function supported on block `[lo, lo + len)` equals the sum over `Fin len`. -/
theorem sumFin_block {N : Nat} (lo len : Nat) (hhi : lo + len ≤ N) (g : Fin N → Nat)
    (hzero : ∀ z : Fin N, ¬ (lo ≤ z.val ∧ z.val < lo + len) → g z = 0) :
    sumFin g = sumFin (fun i : Fin len => g ⟨lo + i.val, by omega⟩) := by
  let emb : Fin len → Fin N := fun i => ⟨lo + i.val, by omega⟩
  have hinj : ∀ i₁ i₂, emb i₁ = emb i₂ → i₁ = i₂ := fun _ _ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  rw [sumFin_injection emb hinj g]
  apply sumFin_congr; intro z
  by_cases hz : lo ≤ z.val ∧ z.val < lo + len
  · have hex : ∃ i : Fin len, emb i = z := ⟨⟨z.val - lo, by omega⟩, Fin.ext (by dsimp [emb]; omega)⟩
    simp [hex]
  · have hnex : ¬ ∃ i : Fin len, emb i = z := by
      rintro ⟨i, rfl⟩; exact hz ⟨by dsimp [emb]; omega, by dsimp [emb]; omega⟩
    simp [hnex, hzero z hz]

/-- Sum over a sub-block is at most the full sum. -/
theorem sumFin_block_le {N : Nat} (lo len : Nat) (hhi : lo + len ≤ N) (g : Fin N → Nat) :
    sumFin (fun i : Fin len => g ⟨lo + i.val, by omega⟩) ≤ sumFin g := by
  let emb : Fin len → Fin N := fun i => ⟨lo + i.val, by omega⟩
  have hinj : ∀ i₁ i₂, emb i₁ = emb i₂ → i₁ = i₂ := fun _ _ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  rw [sumFin_injection emb hinj g]
  apply sumFin_le; intro z; split <;> omega

/-- Extract the unique index `y` with `f y = 1` when `sumFin f = 1`. -/
theorem exists_unique_of_sumFin_eq_one {n : Nat} (f : Fin n → Nat) (h : sumFin f = 1) :
    ∃ y : Fin n, f y = 1 ∧ ∀ z : Fin n, z ≠ y → f z = 0 := by
  have hpos : 0 < sumFin f := by omega
  rcases (sumFin_pos_iff f).mp hpos with ⟨y, hy⟩
  have hle : f y ≤ 1 := by have := sumFin_single_le f y; omega
  have hfy : f y = 1 := by omega
  refine ⟨y, hfy, ?_⟩
  intro z hzy
  have hu := sumFin_update f y 0
  have hrest0 : sumFin (fun w => if w = y then 0 else f w) = 0 := by omega
  have hz := (sumFin_eq_zero_iff _).mp hrest0 z
  simp only [hzy, ite_false] at hz
  exact hz

/-- If `∀ i, f i ≤ c` and `sumFin f = n * c`, then `∀ i, f i = c`. -/
theorem eq_of_le_and_sumFin_eq_mul {n c : Nat} (f : Fin n → Nat)
    (hle : ∀ i, f i ≤ c) (hsum : sumFin f = n * c) : ∀ i, f i = c := by
  intro i
  apply Classical.byContradiction; intro hne
  have hlt : f i < c := by have := hle i; omega
  have hu1 := sumFin_update f i 0
  have hu2 := sumFin_update (fun _ : Fin n => c) i 0
  rw [sumFin_const] at hu2
  have hrest : sumFin (fun j => if j = i then 0 else f j) ≤
               sumFin (fun j : Fin n => if j = i then 0 else c) :=
    sumFin_le _ _ (fun j => by by_cases h : j = i <;> simp [h, hle j])
  omega

/-! ## Part 1: Hall's Marriage Theorem -/

/-- **Hall's Marriage Theorem:** If `|S| ≤ |Γ(S)|` for every `S ⊆ Fin a`, then `E` admits an
    injective matching `M : Fin a → Fin b` with `∀ u, E u (M u)`. -/
theorem hall_marriage {a b : Nat} (E : BipGraph a b)
    (hHall : ∀ S : Fin a → Prop, cardPred a S ≤ cardPred b (bipNbhd E S)) :
    ∃ M : Fin a → Fin b, (∀ u₁ u₂, M u₁ = M u₂ → u₁ = u₂) ∧ ∀ u, E u (M u) := by
  let N := 2 + a + b
  let s : Fin N := ⟨0, by omega⟩
  let t : Fin N := ⟨1, by omega⟩
  let L : Fin a → Fin N := fun u => ⟨2 + u.val, by omega⟩
  let R : Fin b → Fin N := fun v => ⟨2 + a + v.val, by omega⟩
  let big := a + 1
  let cap : Fin N → Fin N → Nat := fun p q =>
    if p = s then match getIdx 2 a q with | some _ => 1 | none => 0
    else if q = t then match getIdx (2 + a) b p with | some _ => 1 | none => 0
    else match getIdx 2 a p, getIdx (2 + a) b q with
      | some u, some v => if E u v then big else 0
      | _, _ => 0
  have hst : s ≠ t := fun h => by have := congrArg Fin.val h; dsimp [s, t] at this; omega
  have hLs : ∀ u, L u ≠ s := fun u h => by have := congrArg Fin.val h; dsimp [L, s] at this; omega
  have hLt : ∀ u, L u ≠ t := fun u h => by have := congrArg Fin.val h; dsimp [L, t] at this; omega
  have hRs : ∀ v, R v ≠ s := fun v h => by have := congrArg Fin.val h; dsimp [R, s] at this; omega
  have hRt : ∀ v, R v ≠ t := fun v h => by have := congrArg Fin.val h; dsimp [R, t] at this; omega
  have hcap_sL : ∀ u, cap s (L u) = 1 := fun u => by
    dsimp [cap]; simp [getIdx_of_val 2 a (L u) u rfl]
  have hcap_LR : ∀ u v, cap (L u) (R v) = if E u v then big else 0 := fun u v => by
    dsimp [cap]; simp [hLs u, hRt v, getIdx_of_val 2 a (L u) u rfl, getIdx_of_val (2 + a) b (R v) v rfl]
  have hcap_Rt : ∀ v, cap (R v) t = 1 := fun v => by
    dsimp [cap]; simp [hRs v, getIdx_of_val (2 + a) b (R v) v rfl]
  have hcap_s : ∀ w : Fin N, cap w s = 0 := fun w => by
    dsimp [cap]
    by_cases hws : w = s
    · subst hws; simp [getIdx_none 2 a s (by dsimp [s]; omega)]
    · simp only [hws, ite_false, getIdx_none (2 + a) b s (by dsimp [s]; omega)]
      rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
      cases getIdx 2 a w <;> rfl
  rcases max_flow_min_cut s t hst cap hcap_s with ⟨fl, Cut, hCs, hCt, hval_eq⟩
  -- Cut capacity ≥ a:
  have hcut_ge : a ≤ sumFin (fun p => if Cut p then sumFin (fun q => if ¬ Cut q then cap p q else 0) else 0) := by
    let fCut : Fin N → Nat := fun p => if Cut p then sumFin (fun q => if ¬ Cut q then cap p q else 0) else 0
    by_cases hcross : ∃ (u : Fin a) (v : Fin b), E u v ∧ Cut (L u) ∧ ¬ Cut (R v)
    · rcases hcross with ⟨u, v, huv, hcu, hcv⟩
      have h1 := sumFin_single_le fCut (L u)
      dsimp [fCut] at h1; simp only [hcu, ite_true] at h1
      have h2 := sumFin_single_le (fun q => if ¬ Cut q then cap (L u) q else 0) (R v)
      simp only [hcv, not_false_eq_true, ite_true, hcap_LR, huv] at h2
      omega
    · let S : Fin a → Prop := fun u => Cut (L u)
      have hnbhd_in : ∀ v : Fin b, bipNbhd E S v → Cut (R v) := by
        intro v ⟨u, hu, huv⟩
        exact Classical.byContradiction (fun hnv => hcross ⟨u, v, huv, hu, hnv⟩)
      have h1_s : cardPred a (fun u => ¬ S u) ≤ fCut s := by
        dsimp [fCut]; simp only [hCs, ite_true]
        have hle := sumFin_block_le 2 a (by omega) (fun q => if ¬ Cut q then cap s q else 0)
        have heq : cardPred a (fun u => ¬ S u) = sumFin (fun u => if ¬ Cut (L u) then cap s (L u) else 0) := by
          unfold cardPred; apply sumFin_congr; intro u
          by_cases hu : ¬ Cut (L u) <;> simp [S, hu, hcap_sL]
        have hle' : sumFin (fun u => if ¬ Cut (L u) then cap s (L u) else 0) ≤
                    sumFin (fun q => if ¬ Cut q then cap s q else 0) := hle
        omega
      have h2_R : cardPred b (fun v => Cut (R v)) ≤ sumFin (fun v => fCut (R v)) := by
        unfold cardPred; apply sumFin_le; intro v
        by_cases hv : Cut (R v)
        · simp only [hv, ite_true]; dsimp [fCut]; simp only [hv, ite_true]
          have h := sumFin_single_le (fun q => if ¬ Cut q then cap (R v) q else 0) t
          simp only [hCt, not_false_eq_true, ite_true, hcap_Rt] at h; exact h
        · simp [hv]
      have hdisj : fCut s + sumFin (fun v => fCut (R v)) ≤ sumFin fCut := by
        have hu := sumFin_update fCut s 0
        have hle := sumFin_block_le (2 + a) b (by omega) (fun p => if p = s then 0 else fCut p)
        have heq : sumFin (fun v => (if R v = s then 0 else fCut (R v))) = sumFin (fun v => fCut (R v)) :=
          sumFin_congr _ _ (fun v => by simp [hRs v])
        have hle' : sumFin (fun v => fCut (R v)) ≤ sumFin (fun p => if p = s then 0 else fCut p) := heq ▸ hle
        omega
      have hhall := hHall S
      have hmono := cardPred_mono (bipNbhd E S) (fun v => Cut (R v)) hnbhd_in
      have hcompl := cardPred_compl S
      have htot : cardPred a (fun u => ¬ S u) + cardPred b (fun v => Cut (R v)) ≤ sumFin fCut := by omega
      exact Nat.le_trans (by omega) htot
  -- Flow value ≤ a:
  have hval_le : sumFin (fun q => fl.f s q) ≤ a := by
    have h1 : sumFin (fun q => fl.f s q) ≤ sumFin (fun q => cap s q) :=
      sumFin_le _ _ (fun q => fl.le_cap s q)
    have h2 : sumFin (fun q => cap s q) = a := by
      rw [sumFin_block 2 a (by omega) (fun q => cap s q) (fun q hq => by
        dsimp [cap]; simp [getIdx_none 2 a q hq])]
      rw [sumFin_congr _ (fun _ => 1) (fun u => hcap_sL u), sumFin_const, Nat.mul_one]
    omega
  have hval_a : sumFin (fun q => fl.f s q) = a := by omega
  have hsum_sL : sumFin (fun u => fl.f s (L u)) = a := by
    rw [← sumFin_block 2 a (by omega) (fun q => fl.f s q) (fun q hq => by
      have h0 : cap s q = 0 := by dsimp [cap]; simp [getIdx_none 2 a q hq]
      have := fl.le_cap s q; omega)]
    exact hval_a
  have hfu1 : ∀ u : Fin a, fl.f s (L u) = 1 :=
    eq_of_le_and_sumFin_eq_mul _ (fun u => by have := fl.le_cap s (L u); rw [hcap_sL] at this; exact this)
      (by rw [hsum_sL, Nat.mul_one])
  -- Each `L u` sends 1 to a unique `R (M u)` with `E u (M u)`:
  have hex_v : ∀ u : Fin a, ∃ v : Fin b, fl.f (L u) (R v) = 1 ∧ E u v := by
    intro u
    have hin : sumFin (fun p => fl.f p (L u)) = 1 := by
      rw [sumFin_eq_single _ s (fun p hp => by
        have h0 : cap p (L u) = 0 := by
          dsimp [cap]; simp [hp, hLt u, getIdx_none (2 + a) b (L u) (by dsimp [L]; omega)]
        have := fl.le_cap p (L u); omega)]
      exact hfu1 u
    have hout : sumFin (fun v => fl.f (L u) (R v)) = 1 := by
      rw [← sumFin_block (2 + a) b (by omega) (fun q => fl.f (L u) q) (fun q hq => by
        have h0 : cap (L u) q = 0 := by
          dsimp [cap]
          by_cases hqt : q = t
          · subst hqt; simp [hLs u, getIdx_none (2 + a) b (L u) (by dsimp [L]; omega)]
          · simp [hLs u, hqt, getIdx_none (2 + a) b q hq]
        have := fl.le_cap (L u) q; omega)]
      rw [fl.cons (L u) (hLs u) (hLt u), hin]
    rcases exists_unique_of_sumFin_eq_one _ hout with ⟨v, hv1, _⟩
    have huv : E u v := by
      have hle := fl.le_cap (L u) (R v); rw [hcap_LR] at hle
      apply Classical.byContradiction; intro hne; simp [hne] at hle; omega
    exact ⟨v, hv1, huv⟩
  let M : Fin a → Fin b := fun u => Classical.choose (hex_v u)
  have hM_spec : ∀ u, fl.f (L u) (R (M u)) = 1 ∧ E u (M u) := fun u => Classical.choose_spec (hex_v u)
  refine ⟨M, ?_, fun u => (hM_spec u).2⟩
  intro u₁ u₂ heq
  apply Classical.byContradiction; intro hne
  have hLv_ne : L u₁ ≠ L u₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [L] at this; omega))
  have hin_le : sumFin (fun p => fl.f p (R (M u₁))) ≤ 1 := by
    rw [← fl.cons (R (M u₁)) (hRs _) (hRt _)]
    rw [sumFin_eq_single _ t (fun q hq => by
      have h0 : cap (R (M u₁)) q = 0 := by
        dsimp [cap]; simp [hRs _, hq, getIdx_none 2 a (R (M u₁)) (by dsimp [R]; omega)]
      have := fl.le_cap (R (M u₁)) q; omega)]
    have := fl.le_cap (R (M u₁)) t; rw [hcap_Rt] at this; exact this
  have hu := sumFin_update (fun p => fl.f p (R (M u₁))) (L u₁) 0
  have h2 := sumFin_single_le (fun p => if p = L u₁ then 0 else fl.f p (R (M u₁))) (L u₂)
  simp only [hLv_ne.symm, ite_false] at h2
  have hf1 := (hM_spec u₁).1
  have hf2 : fl.f (L u₂) (R (M u₁)) = 1 := heq ▸ (hM_spec u₂).1
  omega

/-! ## Part 2: Uniform NMP Flow (Lemma 1 proved in Lean via Hall on the `b × a` blow-up) -/

private theorem div_lt_of_lt_mul_right {x a b : Nat} (h : x < a * b) : x / b < a :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

private def pairToFin {a b : Nat} (u : Fin a) (v : Fin b) : Fin (a * b) :=
  ⟨u.val * b + v.val, by
    have h1 : (u.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b u.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

private theorem pairToFin_div {a b : Nat} (hb : 0 < b) (u : Fin a) (v : Fin b) :
    (pairToFin u v).val / b = u.val := by
  dsimp [pairToFin]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt v.isLt, Nat.zero_add]

private theorem pairToFin_inj {a b : Nat} {u₁ u₂ : Fin a} {v₁ v₂ : Fin b}
    (h : pairToFin u₁ v₁ = pairToFin u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) v₁.isLt
  have h1 := pairToFin_div hb u₁ v₁
  have h2 := pairToFin_div hb u₂ v₂
  have hv := congrArg Fin.val h
  have hu : u₁ = u₂ := Fin.ext (by rw [← h1, hv, h2])
  subst hu
  dsimp [pairToFin] at hv
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- **Uniform NMP Flow (`lem:uniform`):** Every bipartite graph `E : BipGraph a b` (`0 < a`, `0 < b`)
    with `BipHasNMP E` admits an exact integer uniform flow `w : Fin a → Fin b → Nat` supported
    on `E` with row sums `b` and column sums `a`. -/
theorem uniform_nmp_flow {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (E : BipGraph a b) (hNMP : BipHasNMP E) :
    ∃ w : Fin a → Fin b → Nat,
      (∀ u v, 0 < w u v → E u v) ∧
      (∀ u, sumFin (fun v => w u v) = b) ∧
      (∀ v, sumFin (fun u => w u v) = a) := by
  let projL : Fin (a * b) → Fin a := fun p => ⟨p.val / b, div_lt_of_lt_mul_right p.isLt⟩
  let projR : Fin (b * a) → Fin b := fun q => ⟨q.val / a, div_lt_of_lt_mul_right q.isLt⟩
  let E_blow : BipGraph (a * b) (b * a) := fun p q => E (projL p) (projR q)
  have hprojL_pair : ∀ u i, projL (pairToFin u i) = u := fun u i => Fin.ext (pairToFin_div hb u i)
  have hprojR_pair : ∀ v j, projR (pairToFin v j) = v := fun v j => Fin.ext (pairToFin_div ha v j)
  have hHall_blow : ∀ X : Fin (a * b) → Prop,
      cardPred (a * b) X ≤ cardPred (b * a) (bipNbhd E_blow X) := by
    intro X
    let S : Fin a → Prop := fun u => ∃ i : Fin b, X (pairToFin u i)
    have hX_le : cardPred (a * b) X ≤ b * cardPred a S := by
      rw [← sumFin_cardPred_fiber projL X]
      unfold cardPred; rw [← sumFin_mul_left]
      apply sumFin_le; intro u
      by_cases hu : S u
      · simp only [hu, ite_true, Nat.mul_one]
        have hsub : cardPred (a * b) (fun p => X p ∧ projL p = u) ≤
            cardPred (a * b) (fun p => ∃ i : Fin b, True ∧ pairToFin u i = p) := by
          apply cardPred_mono; intro p ⟨_, hp⟩
          have h1 : p.val / b = u.val := congrArg Fin.val hp
          refine ⟨⟨p.val % b, Nat.mod_lt _ hb⟩, trivial, Fin.ext ?_⟩
          dsimp [pairToFin]
          have hd := Nat.div_add_mod p.val b; rw [Nat.mul_comm b] at hd; rw [h1] at hd; omega
        rw [cardPred_image_inj (pairToFin u) (fun _ _ h => (pairToFin_inj h).2) (fun _ => True),
            cardPred_true b] at hsub
        exact hsub
      · simp only [hu, ite_false, Nat.mul_zero]
        have h0 : cardPred (a * b) (fun p => X p ∧ projL p = u) = 0 :=
          (cardPred_eq_zero_iff _).mpr (fun p ⟨hxp, hpu⟩ => by
            have h1 : p.val / b = u.val := congrArg Fin.val hpu
            have hpeq : pairToFin u ⟨p.val % b, Nat.mod_lt _ hb⟩ = p := by
              apply Fin.ext; dsimp [pairToFin]
              have hd := Nat.div_add_mod p.val b; rw [Nat.mul_comm b] at hd; rw [h1] at hd; omega
            exact hu ⟨⟨p.val % b, Nat.mod_lt _ hb⟩, hpeq.symm ▸ hxp⟩)
        exact Nat.le_of_eq h0
    have hG_ge : a * cardPred b (bipNbhd E S) ≤ cardPred (b * a) (bipNbhd E_blow X) := by
      rw [← sumFin_cardPred_fiber projR (bipNbhd E_blow X)]
      unfold cardPred; rw [← sumFin_mul_left]
      apply sumFin_le; intro v
      by_cases hv : bipNbhd E S v
      · simp only [hv, ite_true, Nat.mul_one]
        rcases hv with ⟨u, ⟨i, hxi⟩, huv⟩
        have hsub : cardPred (b * a) (fun q => ∃ j : Fin a, True ∧ pairToFin v j = q) ≤
            cardPred (b * a) (fun q => bipNbhd E_blow X q ∧ projR q = v) := by
          apply cardPred_mono; rintro q ⟨j, _, rfl⟩
          refine ⟨⟨pairToFin u i, hxi, ?_⟩, hprojR_pair v j⟩
          dsimp [E_blow]; rw [hprojL_pair u i, hprojR_pair v j]; exact huv
        rw [cardPred_image_inj (pairToFin v) (fun _ _ h => (pairToFin_inj h).2) (fun _ => True),
            cardPred_true a] at hsub
        exact hsub
      · simp [hv]
    have hnmp := hNMP S
    omega
  rcases hall_marriage E_blow hHall_blow with ⟨M, hMinj, hMedge⟩
  let M' : Fin (a * b) → Fin (a * b) := fun p => (M p).cast (Nat.mul_comm b a)
  have hM'inj : ∀ p₁ p₂, M' p₁ = M' p₂ → p₁ = p₂ := fun p₁ p₂ h =>
    hMinj p₁ p₂ (Fin.ext (by have := congrArg Fin.val h; exact this))
  have hM'surj := inj_imp_surj_fin M' hM'inj
  let w : Fin a → Fin b → Nat := fun u v =>
    cardPred b (fun i : Fin b => projR (M (pairToFin u i)) = v)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro u v hpos
    rcases (cardPred_pos_iff _).mp hpos with ⟨i, hi⟩
    have hedge := hMedge (pairToFin u i)
    dsimp [E_blow] at hedge
    rw [hprojL_pair u i, hi] at hedge; exact hedge
  · intro u
    have h := sumFin_cardPred_fiber (fun i : Fin b => projR (M (pairToFin u i))) (fun _ => True)
    rw [cardPred_true b] at h
    have h2 : sumFin (fun v => w u v) = sumFin (fun v => cardPred b (fun i => True ∧ projR (M (pairToFin u i)) = v)) :=
      sumFin_congr _ _ (fun v => cardPred_congr _ _ (fun i => by simp))
    exact h2.trans h
  · intro v
    have hsum_u : sumFin (fun u => w u v) = cardPred (a * b) (fun p => projR (M p) = v) := by
      rw [← sumFin_cardPred_fiber projL (fun p => projR (M p) = v)]
      apply sumFin_congr; intro u
      have him := cardPred_image_inj (pairToFin u) (fun _ _ h => (pairToFin_inj h).2)
            (fun i => projR (M (pairToFin u i)) = v)
      have hcongr : cardPred (a * b) (fun p => ∃ i, projR (M (pairToFin u i)) = v ∧ pairToFin u i = p) =
                    cardPred (a * b) (fun p => projR (M p) = v ∧ projL p = u) := by
        apply cardPred_congr; intro p
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, hprojL_pair u i⟩
        · rintro ⟨hmp, hpu⟩
          have h1 : p.val / b = u.val := congrArg Fin.val hpu
          let i : Fin b := ⟨p.val % b, Nat.mod_lt _ hb⟩
          have hpeq : pairToFin u i = p := by
            apply Fin.ext; dsimp [pairToFin, i]
            have hd := Nat.div_add_mod p.val b; rw [Nat.mul_comm b] at hd; rw [h1] at hd; omega
          exact ⟨i, hpeq.symm ▸ hmp, hpeq⟩
      exact him.symm.trans hcongr
    rw [hsum_u, ← cardPred_image_inj M hMinj (fun p => projR (M p) = v)]
    have hEq_im : cardPred (b * a) (fun q => ∃ p, projR (M p) = v ∧ M p = q) =
                  cardPred (b * a) (fun q => projR q = v) := by
      apply cardPred_congr; intro q
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hq
        rcases hM'surj (q.cast (Nat.mul_comm b a)) with ⟨p, hp⟩
        have hMp : M p = q := Fin.ext (by have := congrArg Fin.val hp; exact this)
        exact ⟨p, hMp.symm ▸ hq, hMp⟩
    rw [hEq_im]
    have him2 := cardPred_image_inj (pairToFin (b := a) v) (fun j₁ j₂ h => (pairToFin_inj h).2) (fun _ => True)
    rw [cardPred_true a] at him2
    refine Eq.trans ?_ him2
    apply cardPred_congr; intro q
    constructor
    · intro hq
      have h1 : q.val / a = v.val := congrArg Fin.val hq
      refine ⟨⟨q.val % a, Nat.mod_lt _ ha⟩, trivial, Fin.ext ?_⟩
      dsimp [pairToFin]
      have hd := Nat.div_add_mod q.val a; rw [Nat.mul_comm a] at hd; rw [h1] at hd; omega
    · rintro ⟨j, _, rfl⟩; exact hprojR_pair v j

/-- **Uniform NMP Flow Biconditional (`lem:uniform`):** A bipartite graph `E : BipGraph a b`
    with `0 < a` and `0 < b` has NMP (`BipHasNMP E`) if and only if there exists a non-negative
    integer flow `w : Fin a → Fin b → Nat` supported on `E` with row sums `b` and column sums `a`. -/
theorem uniform_nmp_flow_iff {a b : Nat} (ha : 0 < a) (hb : 0 < b) (E : BipGraph a b) :
    BipHasNMP E ↔
      ∃ w : Fin a → Fin b → Nat,
        (∀ u v, 0 < w u v → E u v) ∧
        (∀ u, sumFin (fun v => w u v) = b) ∧
        (∀ v, sumFin (fun u => w u v) = a) := by
  constructor
  · exact uniform_nmp_flow ha hb E
  · rintro ⟨w, hsupp, hrow, hcol⟩ S
    have hL : b * cardPred a S = sumFin (fun u => if S u then sumFin (fun v => w u v) else 0) := by
      unfold cardPred
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro u
      by_cases hu : S u
      · simp only [hu, ite_true, Nat.mul_one, hrow u]
      · simp only [hu, ite_false, Nat.mul_zero]
    have hR : a * cardPred b (bipNbhd E S) =
        sumFin (fun v => if bipNbhd E S v then sumFin (fun u => w u v) else 0) := by
      unfold cardPred
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro v
      by_cases hv : bipNbhd E S v
      · simp only [hv, ite_true, Nat.mul_one, hcol v]
      · simp only [hv, ite_false, Nat.mul_zero]
    rw [hL, hR]
    have h1 : sumFin (fun u => if S u then sumFin (fun v => w u v) else 0) =
        sumFin (fun u => sumFin (fun v => if S u then w u v else 0)) := by
      apply sumFin_congr; intro u
      by_cases hu : S u
      · simp only [hu, ite_true]
      · simp only [hu, ite_false, sumFin_zero]
    have h2 : sumFin (fun v => if bipNbhd E S v then sumFin (fun u => w u v) else 0) =
        sumFin (fun v => sumFin (fun u => if bipNbhd E S v then w u v else 0)) := by
      apply sumFin_congr; intro v
      by_cases hv : bipNbhd E S v
      · simp only [hv, ite_true]
      · simp only [hv, ite_false, sumFin_zero]
    rw [h1, h2, sumFin_swap (fun u v => if S u then w u v else 0)]
    apply sumFin_le; intro v
    apply sumFin_le; intro u
    by_cases hu : S u
    · simp only [hu, ite_true]
      by_cases hv : bipNbhd E S v
      · simp only [hv, ite_true]; exact Nat.le_refl _
      · simp only [hv, ite_false]
        by_cases hw : 0 < w u v
        · exact False.elim (hv ⟨u, hu, hsupp u v hw⟩)
        · omega
    · simp only [hu, ite_false]; exact Nat.zero_le _

/-! ## Part 3: Three-Layer Menger's Theorem -/

/-- **Three-Layer Menger's Theorem:** Given bipartite graphs `E01 : BipGraph r0 r1` and
    `E13 : BipGraph r1 r0`, if for every `A, B ⊆ Fin r0` with `|A| + |B| > r0` we have
    `|Γ_{01}(A) ∩ Γ_{13}(B)| ≥ |A| + |B| - r0`, then there exist `r0` vertex-disjoint paths
    `x → uOf x → yOf x` (`x ∈ Fin r0`). -/
theorem menger_three_layer {r0 r1 : Nat}
    (E01 : BipGraph r0 r1) (E13 : BipGraph r1 r0)
    (hMenger : ∀ (A B : Fin r0 → Prop),
      r0 < cardPred r0 A + cardPred r0 B →
      cardPred r0 A + cardPred r0 B - r0 ≤
      cardPred r1 (fun u => bipNbhd E01 A u ∧ (∃ y, B y ∧ E13 u y))) :
    ∃ (uOf : Fin r0 → Fin r1) (yOf : Fin r0 → Fin r0),
      (∀ x₁ x₂, uOf x₁ = uOf x₂ → x₁ = x₂) ∧
      (∀ x₁ x₂, yOf x₁ = yOf x₂ → x₁ = x₂) ∧
      (∀ x, E01 x (uOf x) ∧ E13 (uOf x) (yOf x)) := by
  let off0 := 2
  let off1i := 2 + r0
  let off1o := 2 + r0 + r1
  let off3 := 2 + r0 + r1 + r1
  let N := 2 + r0 + r1 + r1 + r0
  let s : Fin N := ⟨0, by omega⟩
  let t : Fin N := ⟨1, by omega⟩
  let V0 : Fin r0 → Fin N := fun x => ⟨off0 + x.val, by omega⟩
  let Vin : Fin r1 → Fin N := fun u => ⟨off1i + u.val, by omega⟩
  let Vout : Fin r1 → Fin N := fun u => ⟨off1o + u.val, by omega⟩
  let V3 : Fin r0 → Fin N := fun y => ⟨off3 + y.val, by omega⟩
  let big := r0 + 1
  let cap : Fin N → Fin N → Nat := fun p q =>
    if p = s then match getIdx off0 r0 q with | some _ => 1 | none => 0
    else if q = t then match getIdx off3 r0 p with | some _ => 1 | none => 0
    else match getIdx off0 r0 p, getIdx off1i r1 q with
      | some x, some u => if E01 x u then big else 0
      | _, _ =>
        match getIdx off1i r1 p, getIdx off1o r1 q with
        | some u₁, some u₂ => if u₁ = u₂ then 1 else 0
        | _, _ =>
          match getIdx off1o r1 p, getIdx off3 r0 q with
          | some u, some y => if E13 u y then big else 0
          | _, _ => 0
  have hst : s ≠ t := fun h => by have := congrArg Fin.val h; dsimp [s, t] at this; omega
  have h0s : ∀ x, V0 x ≠ s := fun x h => by have := congrArg Fin.val h; dsimp [V0, s, off0] at this; omega
  have h0t : ∀ x, V0 x ≠ t := fun x h => by have := congrArg Fin.val h; dsimp [V0, t, off0] at this; omega
  have his : ∀ u, Vin u ≠ s := fun u h => by have := congrArg Fin.val h; dsimp [Vin, s, off1i] at this; omega
  have hit : ∀ u, Vin u ≠ t := fun u h => by have := congrArg Fin.val h; dsimp [Vin, t, off1i] at this; omega
  have hos : ∀ u, Vout u ≠ s := fun u h => by have := congrArg Fin.val h; dsimp [Vout, s, off1o] at this; omega
  have hot : ∀ u, Vout u ≠ t := fun u h => by have := congrArg Fin.val h; dsimp [Vout, t, off1o] at this; omega
  have h3s : ∀ y, V3 y ≠ s := fun y h => by have := congrArg Fin.val h; dsimp [V3, s, off3] at this; omega
  have h3t : ∀ y, V3 y ≠ t := fun y h => by have := congrArg Fin.val h; dsimp [V3, t, off3] at this; omega
  have hcap_s0 : ∀ x, cap s (V0 x) = 1 := fun x => by
    dsimp [cap]; simp [getIdx_of_val off0 r0 (V0 x) x rfl]
  have hcap_01 : ∀ x u, cap (V0 x) (Vin u) = if E01 x u then big else 0 := fun x u => by
    dsimp [cap]; simp [h0s x, hit u, getIdx_of_val off0 r0 (V0 x) x rfl, getIdx_of_val off1i r1 (Vin u) u rfl]
  have hcap_io : ∀ u, cap (Vin u) (Vout u) = 1 := fun u => by
    dsimp [cap]
    simp [his u, hot u, getIdx_none off0 r0 (Vin u) (by dsimp [Vin, off0, off1i]; omega),
          getIdx_of_val off1i r1 (Vin u) u rfl, getIdx_of_val off1o r1 (Vout u) u rfl]
  have hcap_13 : ∀ u y, cap (Vout u) (V3 y) = if E13 u y then big else 0 := fun u y => by
    dsimp [cap]
    simp [hos u, h3t y, getIdx_none off0 r0 (Vout u) (by dsimp [Vout, off0, off1o]; omega),
          getIdx_none off1i r1 (Vout u) (by dsimp [Vout, off1i, off1o]; omega),
          getIdx_of_val off1o r1 (Vout u) u rfl, getIdx_of_val off3 r0 (V3 y) y rfl]
  have hcap_3t : ∀ y, cap (V3 y) t = 1 := fun y => by
    dsimp [cap]; simp [h3s y, getIdx_of_val off3 r0 (V3 y) y rfl]
  have hcap_s : ∀ w : Fin N, cap w s = 0 := fun w => by
    dsimp [cap]
    by_cases hws : w = s
    · subst hws; simp [getIdx_none off0 r0 s (by dsimp [s, off0]; omega)]
    · simp only [hws, ite_false,
                 getIdx_none off1i r1 s (by dsimp [s, off1i]; omega),
                 getIdx_none off1o r1 s (by dsimp [s, off1o]; omega),
                 getIdx_none off3 r0 s (by dsimp [s, off3]; omega)]
      rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
      cases getIdx off0 r0 w <;> cases getIdx off1i r1 w <;> cases getIdx off1o r1 w <;> rfl
  rcases max_flow_min_cut s t hst cap hcap_s with ⟨fl, Cut, hCs, hCt, hval_eq⟩
  -- Cut capacity ≥ r0:
  have hcut_ge : r0 ≤ sumFin (fun p => if Cut p then sumFin (fun q => if ¬ Cut q then cap p q else 0) else 0) := by
    let fCut : Fin N → Nat := fun p => if Cut p then sumFin (fun q => if ¬ Cut q then cap p q else 0) else 0
    by_cases hcross01 : ∃ x u, E01 x u ∧ Cut (V0 x) ∧ ¬ Cut (Vin u)
    · rcases hcross01 with ⟨x, u, hxu, hcx, hcu⟩
      have h1 := sumFin_single_le fCut (V0 x)
      dsimp [fCut] at h1; simp only [hcx, ite_true] at h1
      have h2 := sumFin_single_le (fun q => if ¬ Cut q then cap (V0 x) q else 0) (Vin u)
      simp only [hcu, not_false_eq_true, ite_true, hcap_01, hxu] at h2; omega
    · by_cases hcross13 : ∃ u y, E13 u y ∧ Cut (Vout u) ∧ ¬ Cut (V3 y)
      · rcases hcross13 with ⟨u, y, huy, hcu, hcy⟩
        have h1 := sumFin_single_le fCut (Vout u)
        dsimp [fCut] at h1; simp only [hcu, ite_true] at h1
        have h2 := sumFin_single_le (fun q => if ¬ Cut q then cap (Vout u) q else 0) (V3 y)
        simp only [hcy, not_false_eq_true, ite_true, hcap_13, huy] at h2; omega
      · let A : Fin r0 → Prop := fun x => Cut (V0 x)
        let B : Fin r0 → Prop := fun y => ¬ Cut (V3 y)
        let Mid : Fin r1 → Prop := fun u => Cut (Vin u) ∧ ¬ Cut (Vout u)
        have hMid_sub : ∀ u, (bipNbhd E01 A u ∧ ∃ y, B y ∧ E13 u y) → Mid u := by
          intro u ⟨⟨x, hx, hxu⟩, ⟨y, hy, huy⟩⟩
          exact ⟨Classical.byContradiction (fun hnu => hcross01 ⟨x, u, hxu, hx, hnu⟩),
                 fun huo => hcross13 ⟨u, y, huy, huo, hy⟩⟩
        have h1_s : cardPred r0 (fun x => ¬ A x) ≤ fCut s := by
          dsimp [fCut]; simp only [hCs, ite_true]
          have hle := sumFin_block_le off0 r0 (by omega) (fun q => if ¬ Cut q then cap s q else 0)
          have heq : cardPred r0 (fun x => ¬ A x) = sumFin (fun x => if ¬ Cut (V0 x) then cap s (V0 x) else 0) := by
            unfold cardPred; apply sumFin_congr; intro x; by_cases hx : ¬ Cut (V0 x) <;> simp [A, hx, hcap_s0]
          have hle' : sumFin (fun x => if ¬ Cut (V0 x) then cap s (V0 x) else 0) ≤
                      sumFin (fun q => if ¬ Cut q then cap s q else 0) := hle
          omega
        have h2_in : cardPred r1 Mid ≤ sumFin (fun u => fCut (Vin u)) := by
          unfold cardPred; apply sumFin_le; intro u
          by_cases hu : Mid u
          · simp only [hu, ite_true]; dsimp [fCut]; simp only [hu.1, ite_true]
            have h := sumFin_single_le (fun q => if ¬ Cut q then cap (Vin u) q else 0) (Vout u)
            simp only [hu.2, not_false_eq_true, ite_true, hcap_io] at h; exact h
          · simp [hu]
        have h3_3 : cardPred r0 (fun y => ¬ B y) ≤ sumFin (fun y => fCut (V3 y)) := by
          unfold cardPred; apply sumFin_le; intro y
          by_cases hy : ¬ B y
          · have hcy : Cut (V3 y) := Classical.byContradiction (fun hn => hy hn)
            simp only [hy]; dsimp [fCut]; simp only [hcy, ite_true]
            have h := sumFin_single_le (fun q => if ¬ Cut q then cap (V3 y) q else 0) t
            have h' : (if ¬ Cut t then cap (V3 y) t else 0) = 1 := by simp [hCt, hcap_3t]
            omega
          · simp [hy]
        have hdisj : fCut s + sumFin (fun u => fCut (Vin u)) + sumFin (fun y => fCut (V3 y)) ≤ sumFin fCut := by
          have hinj_in : ∀ u₁ u₂, Vin u₁ = Vin u₂ → u₁ = u₂ := fun _ _ h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [Vin] at this; omega)
          have hinj_3 : ∀ y₁ y₂, V3 y₁ = V3 y₂ → y₁ = y₂ := fun _ _ h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [V3] at this; omega)
          rw [sumFin_injection Vin hinj_in fCut, sumFin_injection V3 hinj_3 fCut]
          have hs_eq : fCut s = sumFin (fun p => if p = s then fCut p else 0) := by
            rw [sumFin_eq_single _ s (fun p hp => by simp [hp])]; simp
          rw [hs_eq, ← sumFin_add, ← sumFin_add]
          apply sumFin_le; intro p
          by_cases hps : p = s
          · subst hps
            have hn1 : ¬ ∃ u, Vin u = s := fun ⟨u, h⟩ => his u h
            have hn2 : ¬ ∃ y, V3 y = s := fun ⟨y, h⟩ => h3s y h
            simp [hn1, hn2]
          · by_cases hpin : ∃ u, Vin u = p
            · rcases hpin with ⟨u, rfl⟩
              have hn2 : ¬ ∃ y, V3 y = Vin u := fun ⟨y, h⟩ => by
                have := congrArg Fin.val h; dsimp [V3, Vin, off3, off1i] at this; omega
              simp [hps, hn2]
            · by_cases hp3 : ∃ y, V3 y = p <;> simp [hps, hpin, hp3]
        have hcA := cardPred_compl A
        have hcB := cardPred_compl B
        have htot : cardPred r0 (fun x => ¬ A x) + cardPred r1 Mid + cardPred r0 (fun y => ¬ B y) ≤ sumFin fCut := by omega
        by_cases hAB : r0 < cardPred r0 A + cardPred r0 B
        · have hm := hMenger A B hAB
          have hmono := cardPred_mono _ _ hMid_sub
          exact Nat.le_trans (by omega) htot
        · exact Nat.le_trans (by omega) htot
  -- Flow value = r0:
  have hval_le : sumFin (fun q => fl.f s q) ≤ r0 := by
    have h1 : sumFin (fun q => fl.f s q) ≤ sumFin (fun q => cap s q) :=
      sumFin_le _ _ (fun q => fl.le_cap s q)
    have h2 : sumFin (fun q => cap s q) = r0 := by
      rw [sumFin_block off0 r0 (by omega) (fun q => cap s q) (fun q hq => by
        dsimp [cap]; simp [getIdx_none off0 r0 q hq])]
      rw [sumFin_congr _ (fun _ => 1) (fun x => hcap_s0 x), sumFin_const, Nat.mul_one]
    omega
  have hval_r0 : sumFin (fun q => fl.f s q) = r0 := by omega
  have hsum_s0 : sumFin (fun x => fl.f s (V0 x)) = r0 := by
    rw [← sumFin_block off0 r0 (by omega) (fun q => fl.f s q) (fun q hq => by
      have h0 : cap s q = 0 := by dsimp [cap]; simp [getIdx_none off0 r0 q hq]
      have := fl.le_cap s q; omega)]
    exact hval_r0
  have hfx1 : ∀ x : Fin r0, fl.f s (V0 x) = 1 :=
    eq_of_le_and_sumFin_eq_mul _ (fun x => by have := fl.le_cap s (V0 x); rw [hcap_s0] at this; exact this)
      (by rw [hsum_s0, Nat.mul_one])
  -- Extract `uOf : Fin r0 → Fin r1`
  have hex_u : ∀ x : Fin r0, ∃ u : Fin r1, fl.f (V0 x) (Vin u) = 1 ∧ E01 x u := by
    intro x
    have hin : sumFin (fun p => fl.f p (V0 x)) = 1 := by
      rw [sumFin_eq_single _ s (fun p hp => by
        have h0 : cap p (V0 x) = 0 := by
          dsimp [cap]; simp [hp, h0t x,
            getIdx_none off1i r1 (V0 x) (by dsimp [V0, off0, off1i]; omega),
            getIdx_none off1o r1 (V0 x) (by dsimp [V0, off0, off1o]; omega),
            getIdx_none off3 r0 (V0 x) (by dsimp [V0, off0, off3]; omega)]
        have := fl.le_cap p (V0 x); omega)]
      exact hfx1 x
    have hout : sumFin (fun u => fl.f (V0 x) (Vin u)) = 1 := by
      rw [← sumFin_block off1i r1 (by omega) (fun q => fl.f (V0 x) q) (fun q hq => by
        have h0 : cap (V0 x) q = 0 := by
          dsimp [cap]
          by_cases hqt : q = t
          · subst hqt; simp [h0s x, getIdx_none off3 r0 (V0 x) (by dsimp [V0, off0, off3]; omega)]
          · simp [h0s x, hqt, getIdx_none off1i r1 q hq,
                  getIdx_none off1i r1 (V0 x) (by dsimp [V0, off0, off1i]; omega),
                  getIdx_none off1o r1 (V0 x) (by dsimp [V0, off0, off1o]; omega)]
        have := fl.le_cap (V0 x) q; omega)]
      rw [fl.cons (V0 x) (h0s x) (h0t x), hin]
    rcases exists_unique_of_sumFin_eq_one _ hout with ⟨u, hu1, _⟩
    have hxu : E01 x u := by
      have hle := fl.le_cap (V0 x) (Vin u); rw [hcap_01] at hle
      apply Classical.byContradiction; intro hne; simp [hne] at hle; omega
    exact ⟨u, hu1, hxu⟩
  let uOf : Fin r0 → Fin r1 := fun x => Classical.choose (hex_u x)
  have hu_spec : ∀ x, fl.f (V0 x) (Vin (uOf x)) = 1 ∧ E01 x (uOf x) := fun x => Classical.choose_spec (hex_u x)
  have hVin_out : ∀ u, sumFin (fun q => fl.f (Vin u) q) = fl.f (Vin u) (Vout u) := by
    intro u
    rw [sumFin_eq_single _ (Vout u) (fun q hq => by
      have h0 : cap (Vin u) q = 0 := by
        dsimp [cap]
        by_cases hqt : q = t
        · subst hqt; simp [his u, getIdx_none off3 r0 (Vin u) (by dsimp [Vin, off1i, off3]; omega)]
        · simp only [his u, hqt, ite_false,
                     getIdx_none off0 r0 (Vin u) (by dsimp [Vin, off0, off1i]; omega),
                     getIdx_of_val off1i r1 (Vin u) u rfl,
                     getIdx_none off1o r1 (Vin u) (by dsimp [Vin, off1i, off1o]; omega)]
          cases hgi : getIdx off1o r1 q with
          | none => rfl
          | some u2 =>
            have hneq : u ≠ u2 := fun heq => by
              subst heq; exact hq ((getIdx_eq_some_iff off1o r1 (by omega) q u).mp hgi)
            simp [hneq]
      have := fl.le_cap (Vin u) q; omega)]
  have hVin_in_le : ∀ u, sumFin (fun p => fl.f p (Vin u)) ≤ 1 := by
    intro u; rw [← fl.cons (Vin u) (his u) (hit u), hVin_out u]
    have := fl.le_cap (Vin u) (Vout u); rw [hcap_io] at this; exact this
  have hu_inj : ∀ x₁ x₂, uOf x₁ = uOf x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    apply Classical.byContradiction; intro hne
    have hvne : V0 x₁ ≠ V0 x₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [V0] at this; omega))
    have hin := hVin_in_le (uOf x₁)
    have hu := sumFin_update (fun p => fl.f p (Vin (uOf x₁))) (V0 x₁) 0
    have h2 := sumFin_single_le (fun p => if p = V0 x₁ then 0 else fl.f p (Vin (uOf x₁))) (V0 x₂)
    simp only [hvne.symm, ite_false] at h2
    have hf1 := (hu_spec x₁).1
    have hf2 : fl.f (V0 x₂) (Vin (uOf x₁)) = 1 := heq ▸ (hu_spec x₂).1
    omega
  -- Extract `yOf : Fin r0 → Fin r0`
  have hex_y : ∀ x : Fin r0, ∃ y : Fin r0, fl.f (Vout (uOf x)) (V3 y) = 1 ∧ E13 (uOf x) y := by
    intro x
    have hio1 : fl.f (Vin (uOf x)) (Vout (uOf x)) = 1 := by
      have h1 := sumFin_single_le (fun p => fl.f p (Vin (uOf x))) (V0 x)
      rw [(hu_spec x).1] at h1
      have h2 := hVin_in_le (uOf x)
      have h3 := fl.cons (Vin (uOf x)) (his _) (hit _)
      rw [hVin_out (uOf x)] at h3; omega
    have hin : sumFin (fun p => fl.f p (Vout (uOf x))) = 1 := by
      rw [sumFin_eq_single _ (Vin (uOf x)) (fun p hp => by
        have h0 : cap p (Vout (uOf x)) = 0 := by
          dsimp [cap]
          by_cases hps : p = s
          · subst hps; simp [getIdx_none off0 r0 (Vout (uOf x)) (by dsimp [Vout, off0, off1o]; omega)]
          · simp only [hps, hot _, ite_false,
                       getIdx_none off1i r1 (Vout (uOf x)) (by dsimp [Vout, off1i, off1o]; omega),
                       getIdx_of_val off1o r1 (Vout (uOf x)) (uOf x) rfl,
                       getIdx_none off3 r0 (Vout (uOf x)) (by dsimp [Vout, off1o, off3]; omega)]
            cases hgp : getIdx off1i r1 p with
            | none =>
              cases getIdx off0 r0 p <;> cases getIdx off1o r1 p <;> rfl
            | some u1 =>
              have hneq : u1 ≠ uOf x := fun heq => by
                exact hp ((getIdx_eq_some_iff off1i r1 (by omega) p (uOf x)).mp (heq ▸ hgp))
              cases getIdx off0 r0 p <;> simp [hneq]
        have := fl.le_cap p (Vout (uOf x)); omega)]
      exact hio1
    have hout : sumFin (fun y => fl.f (Vout (uOf x)) (V3 y)) = 1 := by
      rw [← sumFin_block off3 r0 (by omega) (fun q => fl.f (Vout (uOf x)) q) (fun q hq => by
        have h0 : cap (Vout (uOf x)) q = 0 := by
          dsimp [cap]
          by_cases hqt : q = t
          · subst hqt; simp [hos _, getIdx_none off3 r0 (Vout (uOf x)) (by dsimp [Vout, off1o, off3]; omega)]
          · simp [hos _, hqt,
                  getIdx_none off0 r0 (Vout (uOf x)) (by dsimp [Vout, off0, off1o]; omega),
                  getIdx_none off1i r1 (Vout (uOf x)) (by dsimp [Vout, off1i, off1o]; omega),
                  getIdx_none off3 r0 q hq]
        have := fl.le_cap (Vout (uOf x)) q; omega)]
      rw [fl.cons (Vout (uOf x)) (hos _) (hot _), hin]
    rcases exists_unique_of_sumFin_eq_one _ hout with ⟨y, hy1, _⟩
    have huy : E13 (uOf x) y := by
      have hle := fl.le_cap (Vout (uOf x)) (V3 y); rw [hcap_13] at hle
      apply Classical.byContradiction; intro hne; simp [hne] at hle; omega
    exact ⟨y, hy1, huy⟩
  let yOf : Fin r0 → Fin r0 := fun x => Classical.choose (hex_y x)
  have hy_spec : ∀ x, fl.f (Vout (uOf x)) (V3 (yOf x)) = 1 ∧ E13 (uOf x) (yOf x) :=
    fun x => Classical.choose_spec (hex_y x)
  have hy_inj : ∀ x₁ x₂, yOf x₁ = yOf x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    apply Classical.byContradiction; intro hne
    have hune : uOf x₁ ≠ uOf x₂ := fun h => hne (hu_inj _ _ h)
    have hvne : Vout (uOf x₁) ≠ Vout (uOf x₂) := fun h =>
      hune (Fin.ext (by have := congrArg Fin.val h; dsimp [Vout] at this; omega))
    have hin_le : sumFin (fun p => fl.f p (V3 (yOf x₁))) ≤ 1 := by
      rw [← fl.cons (V3 (yOf x₁)) (h3s _) (h3t _)]
      rw [sumFin_eq_single _ t (fun q hq => by
        have h0 : cap (V3 (yOf x₁)) q = 0 := by
          dsimp [cap]; simp [h3s _, hq,
            getIdx_none off0 r0 (V3 (yOf x₁)) (by dsimp [V3, off0, off3]; omega),
            getIdx_none off1i r1 (V3 (yOf x₁)) (by dsimp [V3, off1i, off3]; omega),
            getIdx_none off1o r1 (V3 (yOf x₁)) (by dsimp [V3, off1o, off3]; omega)]
        have := fl.le_cap (V3 (yOf x₁)) q; omega)]
      have := fl.le_cap (V3 (yOf x₁)) t; rw [hcap_3t] at this; exact this
    have hu := sumFin_update (fun p => fl.f p (V3 (yOf x₁))) (Vout (uOf x₁)) 0
    have h2 := sumFin_single_le (fun p => if p = Vout (uOf x₁) then 0 else fl.f p (V3 (yOf x₁))) (Vout (uOf x₂))
    simp only [hvne.symm, ite_false] at h2
    have hf1 := (hy_spec x₁).1
    have hf2 : fl.f (Vout (uOf x₂)) (V3 (yOf x₁)) = 1 := heq ▸ (hy_spec x₂).1
    omega
  exact ⟨uOf, yOf, hu_inj, hy_inj, fun x => ⟨(hu_spec x).2, (hy_spec x).2⟩⟩


end Griggs
