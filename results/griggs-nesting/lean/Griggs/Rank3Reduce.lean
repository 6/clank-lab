import Griggs.Hall

/-!
# Rank-3 Reductions: Outer-Level Padding, Equal-Level Contraction, and Monotone Profiles

Proves three structural reductions for rank-3 NMP posets:
1. `rank3_pad_bottom`: padding `L_0` up to `r_3` (`r_0 ≤ r_3 ≤ r_1, r_2`) with ghosts
   preserves NMP and transfers any nesting back to `P`.
2. `rank3_contract_01_eq`: contracting equal adjacent levels `r_0 = r_1` reduces `P`
   to a rank-2 poset (settled by `WangRank2Hyp`).
3. `rank3_monotone_nested`: a monotone rank-3 NMP poset (`r_0 ≤ r_1 ≤ r_2 ≤ r_3`) is
   nested directly by composing three saturating matchings via `hall_marriage`.
-/

namespace Griggs

open Classical

/-! ## Helper: `rank3Vec` equality lemmas -/

private theorem rank3Vec_eq_of_ne_zero {r0 r1 r2 r3 s0 : Nat} (k : Fin 4) (hk : k.val ≠ 0) :
    rank3Vec s0 r1 r2 r3 k = rank3Vec r0 r1 r2 r3 k := by
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 => exact (hk rfl).elim
  | 1 | 2 | 3 => rfl

private theorem rank2_eq_rank3_succ {r0 r2 r3 : Nat} (k : Fin 3) :
    rank2Vec r0 r2 r3 k = rank3Vec r0 r0 r2 r3 ⟨k.val + 1, by omega⟩ := by
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 | 1 | 2 => rfl

/-! ## Part 1: Outer-Level Padding -/

/-- Padding the bottom level `L_0` of `P ∈ NM(r0, r1, r2, r3)` (`r0 ≤ r3 ≤ r1, r2`) up to `r3`
    with ghosts preserves NMP and transfers any nesting back to `P`. -/
theorem rank3_pad_bottom_to {r0 r1 r2 r3 : Nat} (s : Nat) (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr0s : r0 ≤ s) (hs1 : s ≤ r1) (hs2 : s ≤ r2) (hs3 : s ≤ r3)
    (hNest : ∀ Q : GradedPoset 3 (rank3Vec s r1 r2 r3), HasNMP Q → HasNesting Q) :
    HasNesting P := by
  let toP? : Elem (rank3Vec s r1 r2 r3) → Option (Elem (rank3Vec r0 r1 r2 r3))
    | ⟨⟨0, _⟩, x⟩ => if hx : x.val < r0 then some ⟨⟨0, by omega⟩, ⟨x.val, hx⟩⟩ else none
    | ⟨⟨1, _⟩, x⟩ => some ⟨⟨1, by omega⟩, x⟩
    | ⟨⟨2, _⟩, x⟩ => some ⟨⟨2, by omega⟩, x⟩
    | ⟨⟨3, _⟩, x⟩ => some ⟨⟨3, by omega⟩, x⟩
  let leQ : Elem (rank3Vec s r1 r2 r3) → Elem (rank3Vec s r1 r2 r3) → Prop := fun a b =>
    match toP? a, toP? b with
    | some pa, some pb => P.le pa pb
    | none, none => a = b
    | none, some pb => 0 < pb.1.val
    | some _, none => False
  have htoP_rank : ∀ a pa, toP? a = some pa → pa.1 = a.1 := by
    rintro ⟨⟨i, hi⟩, x⟩ pa h
    match i with
    | 0 =>
      dsimp [toP?] at h
      split at h
      · injection h with hpa; subst hpa; rfl
      · cases h
    | 1 | 2 | 3 => dsimp [toP?] at h; injection h with hpa; subst hpa; rfl
  have htoP_none_rank : ∀ a, toP? a = none → a.1 = ⟨0, by omega⟩ := by
    rintro ⟨⟨i, hi⟩, x⟩ h
    match i with
    | 0 => rfl
    | 1 | 2 | 3 => dsimp [toP?] at h; cases h
  have htoP_inj : ∀ a b p, toP? a = some p → toP? b = some p → a = b := by
    rintro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ p ha hb
    have hra := htoP_rank _ _ ha
    have hrb := htoP_rank _ _ hb
    have hi : ia = ib := congrArg Fin.val (hra.symm.trans hrb)
    subst hi
    match ia with
    | 0 =>
      dsimp [toP?] at ha hb
      split at ha
      · split at hb
        · have heq := (Option.some.inj ha).trans (Option.some.inj hb).symm
          have hval : xa.val = xb.val := by
            have := congrArg (fun e : Elem (rank3Vec r0 r1 r2 r3) => e.2.val) heq
            exact this
          exact congrArg (Sigma.mk (⟨0, hia⟩ : Fin 4)) (Fin.ext hval)
        · cases hb
      · cases ha
    | 1 | 2 | 3 =>
      dsimp [toP?] at ha hb
      have heq := (Option.some.inj ha).trans (Option.some.inj hb).symm
      cases heq; rfl
  let Q : GradedPoset 3 (rank3Vec s r1 r2 r3) := {
    pos := fun ⟨i, hi⟩ => match i with | 0 => by have h0 : 0 < r0 := P.pos 0; dsimp [rank3Vec]; omega | 1 => P.pos 1 | 2 => P.pos 2 | 3 => P.pos 3
    le := leQ
    le_refl := fun a => by
      dsimp [leQ]; cases h : toP? a with
      | none => rfl
      | some pa => exact P.le_refl pa
    le_antisymm := fun a b hab hba => by
      dsimp [leQ] at hab hba
      cases ha : toP? a <;> cases hb : toP? b <;> rw [ha, hb] at hab hba
      · exact hab
      · exact False.elim hba
      · exact False.elim hab
      · exact htoP_inj a b _ ha (P.le_antisymm _ _ hab hba ▸ hb)
    le_trans := fun a b c hab hbc => by
      dsimp [leQ] at hab hbc ⊢
      cases ha : toP? a <;> cases hb : toP? b <;> cases hc : toP? c <;>
        rw [ha, hb] at hab <;> rw [hb, hc] at hbc
      · exact hab.trans hbc
      · subst hab; exact hbc
      · exact False.elim hbc
      · rename_i pb pc
        have h1 := P.le_rank pb pc hbc; omega
      · exact False.elim hab
      · exact False.elim hab
      · exact False.elim hbc
      · exact P.le_trans _ _ _ hab hbc
    le_rank := fun a b hab => by
      dsimp [leQ] at hab
      cases ha : toP? a <;> cases hb : toP? b <;> rw [ha, hb] at hab
      · subst hab; exact Nat.le_refl _
      · have h1 : a.1.val = 0 := congrArg Fin.val (htoP_none_rank a ha); omega
      · exact False.elim hab
      · have h1 := htoP_rank a _ ha; have h2 := htoP_rank b _ hb
        have h3 := P.le_rank _ _ hab; rw [h1, h2] at h3; exact h3
    le_same_rank := fun a b hab hsr => by
      dsimp [leQ] at hab
      cases ha : toP? a <;> cases hb : toP? b <;> rw [ha, hb] at hab
      · exact hab
      · rename_i pb
        have h1 := htoP_none_rank a ha; have h2 := htoP_rank b pb hb
        have h3 : pb.1.val = 0 := by
          have := congrArg Fin.val (h2.trans (hsr.symm.trans h1)); exact this
        omega
      · exact False.elim hab
      · have h1 := htoP_rank a _ ha; have h2 := htoP_rank b _ hb
        have heq := P.le_same_rank _ _ hab (h1.trans (hsr.trans h2.symm))
        exact htoP_inj a b _ ha (heq ▸ hb)
  }
  -- Helper lemmas for `toP?`
  have htoP_pos : ∀ (k : Fin 4) (hk : k.val ≠ 0) (x : Fin (rank3Vec s r1 r2 r3 k)),
      toP? ⟨k, x⟩ = some ⟨k, x.cast (rank3Vec_eq_of_ne_zero k hk)⟩ := by
    intro ⟨k, hk⟩ hne x; match k with | 0 => exact (hne rfl).elim | 1 | 2 | 3 => rfl
  have htoP_zero_lt : ∀ (x : Fin s) (hx : x.val < r0),
      toP? ⟨⟨0, by omega⟩, x⟩ = some ⟨⟨0, by omega⟩, ⟨x.val, hx⟩⟩ := fun x hx => by
    simp only [toP?, hx, dite_true]
  have htoP_zero_ge : ∀ (x : Fin s), r0 ≤ x.val →
      toP? ⟨⟨0, by omega⟩, x⟩ = none := fun x hx => by
    have hnot : ¬ (x.val < r0) := by omega
    simp only [toP?, hnot, dite_false]
  -- Show `HasNMP Q`
  have hNMP_Q : HasNMP Q := by
    intro i j S
    by_cases hij : i = j
    · subst hij
      exact Nat.mul_le_mul_left _ (cardPred_mono S _ (fun x hx => ⟨x, hx, Or.inl (Q.le_refl _)⟩))
    · by_cases hi0 : i.val = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj0 : j.val ≠ 0 := fun h => hij (hieq.trans (Fin.ext h.symm))
        revert S; rw [hieq]; intro S
        by_cases hghost : ∃ x : Fin s, S x ∧ r0 ≤ x.val
        · rcases hghost with ⟨x, hxs, hgx⟩
          have hall : ∀ y : Fin (rank3Vec s r1 r2 r3 j), Q.nbhd ⟨0, by omega⟩ j S y := by
            intro y; refine ⟨x, hxs, Or.inl ?_⟩
            dsimp [Q, leQ]; rw [htoP_zero_ge x hgx, htoP_pos j hj0 y]; dsimp; omega
          rw [(cardPred_eq_n_iff _).mpr hall]
          have hle := Nat.mul_le_mul_left (rank3Vec s r1 r2 r3 j) (cardPred_le_n s S)
          rw [Nat.mul_comm (rank3Vec s r1 r2 r3 j) s] at hle
          exact hle
        · let S0 : Fin r0 → Prop := fun x => S ⟨x.val, Nat.lt_of_lt_of_le x.isLt hr0s⟩
          let emb : Fin r0 → Fin s := fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt hr0s⟩
          have hinj : ∀ x₁ x₂, emb x₁ = emb x₂ → x₁ = x₂ := fun _ _ h => Fin.ext (congrArg Fin.val h : _)
          have hcardS : cardPred s S = cardPred r0 S0 := by
            have him := cardPred_image_inj emb hinj S0
            refine Eq.trans ?_ him
            apply cardPred_congr; intro x
            constructor
            · intro hxs
              have hlt : x.val < r0 := Classical.byContradiction (fun hge => hghost ⟨x, hxs, by omega⟩)
              exact ⟨⟨x.val, hlt⟩, hxs, Fin.ext rfl⟩
            · rintro ⟨x0, hx0, rfl⟩; exact hx0
          have hej := rank3Vec_eq_of_ne_zero (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (s0 := s) j hj0
          have hnb_eq : cardPred (rank3Vec s r1 r2 r3 j) (Q.nbhd ⟨0, by omega⟩ j S) =
                        cardPred (rank3Vec r0 r1 r2 r3 j) (P.nbhd ⟨0, by omega⟩ j S0) := by
            let e : Fin (rank3Vec s r1 r2 r3 j) → Fin (rank3Vec r0 r1 r2 r3 j) := fun y => y.cast hej
            let eInv : Fin (rank3Vec r0 r1 r2 r3 j) → Fin (rank3Vec s r1 r2 r3 j) := fun y => y.cast hej.symm
            have hbi := sumFin_bijection e eInv (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
              (fun y => if P.nbhd ⟨0, by omega⟩ j S0 y then 1 else 0)
            refine Eq.trans ?_ hbi
            unfold cardPred; apply sumFin_congr; intro y
            have hiff : Q.nbhd ⟨0, by omega⟩ j S y ↔ P.nbhd ⟨0, by omega⟩ j S0 (e y) := by
              unfold GradedPoset.nbhd GradedPoset.comparable; simp only [Q, leQ]
              constructor
              · rintro ⟨x, hxs, h1 | h2⟩
                · have hlt : x.val < r0 := Classical.byContradiction (fun hge => hghost ⟨x, hxs, by omega⟩)
                  rw [htoP_zero_lt x hlt, htoP_pos j hj0 y] at h1
                  exact ⟨⟨x.val, hlt⟩, hxs, Or.inl h1⟩
                · have hlt : x.val < r0 := Classical.byContradiction (fun hge => hghost ⟨x, hxs, by omega⟩)
                  rw [htoP_zero_lt x hlt, htoP_pos j hj0 y] at h2
                  exact ⟨⟨x.val, hlt⟩, hxs, Or.inr h2⟩
              · rintro ⟨x0, hx0, h1 | h2⟩
                · refine ⟨emb x0, hx0, Or.inl ?_⟩
                  rw [htoP_zero_lt (emb x0) x0.isLt, htoP_pos j hj0 y]; exact h1
                · refine ⟨emb x0, hx0, Or.inr ?_⟩
                  rw [htoP_zero_lt (emb x0) x0.isLt, htoP_pos j hj0 y]; exact h2
            by_cases hq : Q.nbhd ⟨0, by omega⟩ j S y
            · have hp := hiff.mp hq; simp only [hq, hp, ite_true]
            · have hnp : ¬ P.nbhd ⟨0, by omega⟩ j S0 (e y) := fun h => hq (hiff.mpr h)
              simp only [hq, hnp, ite_false]
          have hP := hNMP ⟨0, by omega⟩ j S0
          change rank3Vec r0 r1 r2 r3 j * cardPred r0 S0 ≤ r0 * cardPred (rank3Vec r0 r1 r2 r3 j) (P.nbhd ⟨0, by omega⟩ j S0) at hP
          change rank3Vec s r1 r2 r3 j * cardPred s S ≤ s * cardPred (rank3Vec s r1 r2 r3 j) (Q.nbhd ⟨0, by omega⟩ j S)
          rw [hcardS, hnb_eq, hej]
          exact Nat.le_trans hP (Nat.mul_le_mul_right _ hr0s)
      · by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have hei := rank3Vec_eq_of_ne_zero (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (s0 := s) i hi0
          rw [hjeq]
          let S_P : Fin (rank3Vec r0 r1 r2 r3 i) → Prop := fun x => S (x.cast hei.symm)
          have hcardS : cardPred (rank3Vec s r1 r2 r3 i) S = cardPred (rank3Vec r0 r1 r2 r3 i) S_P := by
            have hbi := sumFin_bijection
              (fun x : Fin (rank3Vec s r1 r2 r3 i) => x.cast hei)
              (fun x : Fin (rank3Vec r0 r1 r2 r3 i) => x.cast hei.symm)
              (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
              (fun x => if S_P x then 1 else 0)
            refine Eq.trans ?_ hbi
            unfold cardPred; apply sumFin_congr; intro x
            change (if S x then 1 else 0) = (if S ((x.cast hei).cast hei.symm) then 1 else 0)
            have hcast : (x.cast hei).cast hei.symm = x := Fin.ext rfl
            rw [hcast]
          by_cases hemp : ∃ x, S x
          · rcases hemp with ⟨x0, hx0⟩
            let emb : Fin r0 → Fin s := fun y => ⟨y.val, Nat.lt_of_lt_of_le y.isLt hr0s⟩
            have hinj : ∀ y₁ y₂, emb y₁ = emb y₂ → y₁ = y₂ := fun _ _ h => Fin.ext (congrArg Fin.val h : _)
            have hnb_ge : cardPred r0 (P.nbhd i ⟨0, by omega⟩ S_P) + (s - r0) ≤
                          cardPred s (Q.nbhd i ⟨0, by omega⟩ S) := by
              have hreal : cardPred r0 (P.nbhd i ⟨0, by omega⟩ S_P) =
                           cardPred s (fun y => y.val < r0 ∧ Q.nbhd i ⟨0, by omega⟩ S y) := by
                have him := cardPred_image_inj emb hinj (P.nbhd i ⟨0, by omega⟩ S_P)
                refine Eq.trans him.symm ?_
                apply cardPred_congr; intro y
                constructor
                · rintro ⟨y0, ⟨x, hxs, h1 | h2⟩, rfl⟩
                  · refine ⟨y0.isLt, x.cast hei.symm, hxs, Or.inl ?_⟩
                    dsimp [Q, leQ]; rw [htoP_pos i hi0, htoP_zero_lt (emb y0) y0.isLt]
                    have hcc : (x.cast hei.symm).cast hei = x := Fin.ext rfl
                    rw [hcc]; exact h1
                  · refine ⟨y0.isLt, x.cast hei.symm, hxs, Or.inr ?_⟩
                    dsimp [Q, leQ]; rw [htoP_pos i hi0, htoP_zero_lt (emb y0) y0.isLt]
                    have hcc : (x.cast hei.symm).cast hei = x := Fin.ext rfl
                    rw [hcc]; exact h2
                · rintro ⟨hlt, x, hxs, h1 | h2⟩
                  · dsimp [Q, leQ] at h1; rw [htoP_pos i hi0 x, htoP_zero_lt y hlt] at h1
                    have hsp : S_P (x.cast hei) := by
                      change S ((x.cast hei).cast hei.symm)
                      have hcc : (x.cast hei).cast hei.symm = x := Fin.ext rfl; rw [hcc]; exact hxs
                    exact ⟨⟨y.val, hlt⟩, ⟨x.cast hei, hsp, Or.inl h1⟩, Fin.ext rfl⟩
                  · dsimp [Q, leQ] at h2; rw [htoP_pos i hi0 x, htoP_zero_lt y hlt] at h2
                    have hsp : S_P (x.cast hei) := by
                      change S ((x.cast hei).cast hei.symm)
                      have hcc : (x.cast hei).cast hei.symm = x := Fin.ext rfl; rw [hcc]; exact hxs
                    exact ⟨⟨y.val, hlt⟩, ⟨x.cast hei, hsp, Or.inr h2⟩, Fin.ext rfl⟩
              have hgh : cardPred s (fun y : Fin s => r0 ≤ y.val) = s - r0 := by
                have hc := cardPred_compl (fun y : Fin s => y.val < r0)
                have hr : cardPred s (fun y : Fin s => y.val < r0) = r0 := by
                  have him := cardPred_image_inj emb hinj (fun _ => True)
                  rw [cardPred_true r0] at him
                  refine Eq.trans ?_ him
                  apply cardPred_congr; intro y
                  constructor
                  · intro hlt; exact ⟨⟨y.val, hlt⟩, trivial, Fin.ext rfl⟩
                  · rintro ⟨y0, _, rfl⟩; exact y0.isLt
                have hcon : cardPred s (fun y : Fin s => r0 ≤ y.val) =
                            cardPred s (fun y : Fin s => ¬ (y.val < r0)) :=
                  cardPred_congr _ _ (fun y => by omega)
                omega
              have hgh_sub : ∀ y : Fin s, r0 ≤ y.val → Q.nbhd i ⟨0, by omega⟩ S y := by
                intro y hge; refine ⟨x0, hx0, Or.inr ?_⟩
                dsimp [Q, leQ]; rw [htoP_zero_ge y hge, htoP_pos i hi0 x0]; dsimp; omega
              have hunion := cardPred_union_disjoint
                (fun y : Fin s => y.val < r0 ∧ Q.nbhd i ⟨0, by omega⟩ S y)
                (fun y : Fin s => r0 ≤ y.val)
                (fun y ⟨⟨h1, _⟩, h2⟩ => by omega)
              have hle := cardPred_mono
                (fun y : Fin s => (y.val < r0 ∧ Q.nbhd i ⟨0, by omega⟩ S y) ∨ r0 ≤ y.val)
                (Q.nbhd i ⟨0, by omega⟩ S)
                (fun y h => h.elim (fun ⟨_, hq⟩ => hq) (fun hge => hgh_sub y hge))
              omega
            have hP := hNMP i ⟨0, by omega⟩ S_P
            change r0 * cardPred (rank3Vec r0 r1 r2 r3 i) S_P ≤
              rank3Vec r0 r1 r2 r3 i * cardPred r0 (P.nbhd i ⟨0, by omega⟩ S_P) at hP
            have hSle := cardPred_le_n (rank3Vec s r1 r2 r3 i) S
            have hsplit : s * cardPred (rank3Vec s r1 r2 r3 i) S =
                          r0 * cardPred (rank3Vec s r1 r2 r3 i) S +
                          (s - r0) * cardPred (rank3Vec s r1 r2 r3 i) S := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hr0s]
            have hmid1 : (s - r0) * cardPred (rank3Vec s r1 r2 r3 i) S ≤
                         rank3Vec s r1 r2 r3 i * (s - r0) := by
              have h1 := Nat.mul_le_mul_left (s - r0) hSle
              rw [Nat.mul_comm (s - r0) (rank3Vec s r1 r2 r3 i)] at h1; exact h1
            have hmid2 := Nat.mul_le_mul_left (rank3Vec s r1 r2 r3 i) hnb_ge
            rw [Nat.mul_add] at hmid2
            change s * cardPred (rank3Vec s r1 r2 r3 i) S ≤
              rank3Vec s r1 r2 r3 i * cardPred s (Q.nbhd i ⟨0, by omega⟩ S)
            have hP' : r0 * cardPred (rank3Vec s r1 r2 r3 i) S ≤
                       rank3Vec s r1 r2 r3 i * cardPred r0 (P.nbhd i ⟨0, by omega⟩ S_P) := by
              rw [hcardS, hei]; exact hP
            omega
          · have h0 : cardPred (rank3Vec s r1 r2 r3 i) S = 0 :=
              (cardPred_eq_zero_iff _).mpr (fun x hx => hemp ⟨x, hx⟩)
            rw [h0, Nat.mul_zero]; exact Nat.zero_le _
        · have hei := rank3Vec_eq_of_ne_zero (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (s0 := s) i hi0
          have hej := rank3Vec_eq_of_ne_zero (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (s0 := s) j hj0
          let S_P : Fin (rank3Vec r0 r1 r2 r3 i) → Prop := fun x => S (x.cast hei.symm)
          have hcardS : cardPred (rank3Vec s r1 r2 r3 i) S = cardPred (rank3Vec r0 r1 r2 r3 i) S_P := by
            have hbi := sumFin_bijection
              (fun x : Fin (rank3Vec s r1 r2 r3 i) => x.cast hei)
              (fun x : Fin (rank3Vec r0 r1 r2 r3 i) => x.cast hei.symm)
              (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
              (fun x => if S_P x then 1 else 0)
            refine Eq.trans ?_ hbi
            unfold cardPred; apply sumFin_congr; intro x
            change (if S x then 1 else 0) = (if S ((x.cast hei).cast hei.symm) then 1 else 0)
            have hcast : (x.cast hei).cast hei.symm = x := Fin.ext rfl
            rw [hcast]
          have hnb_eq : cardPred (rank3Vec s r1 r2 r3 j) (Q.nbhd i j S) =
                        cardPred (rank3Vec r0 r1 r2 r3 j) (P.nbhd i j S_P) := by
            have hbi := sumFin_bijection
              (fun y : Fin (rank3Vec s r1 r2 r3 j) => y.cast hej)
              (fun y : Fin (rank3Vec r0 r1 r2 r3 j) => y.cast hej.symm)
              (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
              (fun y => if P.nbhd i j S_P y then 1 else 0)
            refine Eq.trans ?_ hbi
            unfold cardPred; apply sumFin_congr; intro y
            have hiff : Q.nbhd i j S y ↔ P.nbhd i j S_P (y.cast hej) := by
              unfold GradedPoset.nbhd GradedPoset.comparable; simp only [Q, leQ]
              constructor
              · rintro ⟨x, hxs, h1 | h2⟩
                · rw [htoP_pos i hi0 x, htoP_pos j hj0 y] at h1
                  have hsp : S_P (x.cast hei) := by
                    change S ((x.cast hei).cast hei.symm); have hcc : (x.cast hei).cast hei.symm = x := Fin.ext rfl; rw [hcc]; exact hxs
                  exact ⟨x.cast hei, hsp, Or.inl h1⟩
                · rw [htoP_pos i hi0 x, htoP_pos j hj0 y] at h2
                  have hsp : S_P (x.cast hei) := by
                    change S ((x.cast hei).cast hei.symm); have hcc : (x.cast hei).cast hei.symm = x := Fin.ext rfl; rw [hcc]; exact hxs
                  exact ⟨x.cast hei, hsp, Or.inr h2⟩
              · rintro ⟨x, hxs, h1 | h2⟩
                · refine ⟨x.cast hei.symm, hxs, Or.inl ?_⟩
                  rw [htoP_pos i hi0, htoP_pos j hj0 y]
                  have hcc : (x.cast hei.symm).cast hei = x := Fin.ext rfl
                  rw [hcc]; exact h1
                · refine ⟨x.cast hei.symm, hxs, Or.inr ?_⟩
                  rw [htoP_pos i hi0, htoP_pos j hj0 y]
                  have hcc : (x.cast hei.symm).cast hei = x := Fin.ext rfl
                  rw [hcc]; exact h2
            by_cases hq : Q.nbhd i j S y
            · have hp := hiff.mp hq; simp only [hq, hp, ite_true]
            · have hnp : ¬ P.nbhd i j S_P (y.cast hej) := fun h => hq (hiff.mpr h)
              simp only [hq, hnp, ite_false]
          have hP := hNMP i j S_P
          have hP' : rank3Vec s r1 r2 r3 j * cardPred (rank3Vec r0 r1 r2 r3 i) S_P ≤
                     rank3Vec s r1 r2 r3 i * cardPred (rank3Vec r0 r1 r2 r3 j) (P.nbhd i j S_P) := by
            rw [hei, hej]; exact hP
          rw [hcardS, hnb_eq]; exact hP'
  -- Get a nesting of `Q` and delete ghosts!
  rcases hNest Q hNMP_Q with ⟨K, cidQ, hnonQ, hchQ, hnestQ⟩
  have hall4 : ∀ c : Fin K, chainRanks cidQ c 0 → ∀ j : Fin 4, chainRanks cidQ c j := by
    intro c hc0 j
    apply Classical.byContradiction; intro hnj
    have hsub : ∀ c' : Fin K, chainRanks cidQ c' j → chainRanks cidQ c' 0 := by
      intro c' hc'j
      have hlt : cardPred 4 (chainRanks cidQ c) < cardPred 4 (chainRanks cidQ c') := by
        apply Classical.byContradiction; intro hge
        exact hnj (hnestQ c' c (by change cardPred 4 _ ≤ cardPred 4 _; omega) j hc'j)
      exact hnestQ c c' (by change cardPred 4 _ ≤ cardPred 4 _; omega) 0 hc0
    have hcard_rank : ∀ i : Fin 4, cardPred K (fun c' => chainRanks cidQ c' i) = rank3Vec s r1 r2 r3 i := by
      intro i
      have hinj : ∀ x₁ x₂ : Fin (rank3Vec s r1 r2 r3 i), cidQ ⟨i, x₁⟩ = cidQ ⟨i, x₂⟩ → x₁ = x₂ := fun _ _ h =>
        Q.eq_of_same_rank_comparable (hchQ _ _ h)
      have him := cardPred_image_inj (fun x => cidQ ⟨i, x⟩) hinj (fun _ => True)
      rw [cardPred_true] at him
      refine Eq.trans ?_ him
      apply cardPred_congr; intro c'; unfold chainRanks; simp
    have hlt_card := cardPred_lt_of_strict_sub _ _ hsub c hc0 hnj
    rw [hcard_rank j, hcard_rank 0] at hlt_card
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 => dsimp [rank3Vec] at hlt_card; omega
    | 1 => dsimp [rank3Vec] at hlt_card; omega
    | 2 => dsimp [rank3Vec] at hlt_card; omega
    | 3 => dsimp [rank3Vec] at hlt_card; omega
  let embQ : Elem (rank3Vec r0 r1 r2 r3) → Elem (rank3Vec s r1 r2 r3)
    | ⟨⟨0, _⟩, x⟩ => ⟨⟨0, by omega⟩, ⟨x.val, Nat.lt_of_lt_of_le x.isLt hr0s⟩⟩
    | ⟨⟨1, _⟩, x⟩ => ⟨⟨1, by omega⟩, x⟩
    | ⟨⟨2, _⟩, x⟩ => ⟨⟨2, by omega⟩, x⟩
    | ⟨⟨3, _⟩, x⟩ => ⟨⟨3, by omega⟩, x⟩
  have htoP_embQ : ∀ a, toP? (embQ a) = some a := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i with
    | 0 => have hx : x.val < r0 := x.isLt; simp only [embQ, toP?, hx, dite_true]
    | 1 | 2 | 3 => rfl
  let cidP : Elem (rank3Vec r0 r1 r2 r3) → Fin K := fun a => cidQ (embQ a)
  refine ⟨K, cidP, ?_, ?_, ?_⟩
  · intro c
    rcases hnonQ c with ⟨⟨⟨i, hi⟩, x⟩, hxc⟩
    match i with
    | 0 =>
      rcases hall4 c ⟨x, hxc⟩ 1 with ⟨u, huc⟩
      exact ⟨⟨1, u⟩, huc⟩
    | 1 => exact ⟨⟨1, x⟩, hxc⟩
    | 2 => exact ⟨⟨2, x⟩, hxc⟩
    | 3 => exact ⟨⟨3, x⟩, hxc⟩
  · intro a b hab
    have hcmp := hchQ (embQ a) (embQ b) hab
    have hrefl : ∀ u v, Q.le (embQ u) (embQ v) → P.le u v := fun u v h => by
      dsimp [Q, leQ] at h; rw [htoP_embQ u, htoP_embQ v] at h; exact h
    rcases hcmp with h1 | h2
    · exact Or.inl (hrefl a b h1)
    · exact Or.inr (hrefl b a h2)
  · have hrank_rel : ∀ c (i : Fin 4), i.val ≠ 0 → (chainRanks cidP c i ↔ chainRanks cidQ c i) := by
      intro c ⟨i, hi⟩ hne; match i with | 0 => exact (hne rfl).elim | 1 | 2 | 3 => exact Iff.rfl
    have h0_imp : ∀ c, chainRanks cidP c 0 → chainRanks cidQ c 0 :=
      fun c ⟨x, hx⟩ => ⟨⟨x.val, Nat.lt_of_lt_of_le x.isLt hr0s⟩, hx⟩
    have hghost_123 : ∀ c, chainRanks cidQ c 0 → ¬ chainRanks cidP c 0 →
        (∀ i : Fin 4, chainRanks cidP c i ↔ i.val ≠ 0) := by
      intro c hcQ hncP i
      by_cases hi0 : i.val = 0
      · have hieq : i = 0 := Fin.ext hi0
        rw [hieq]; exact ⟨fun h => (hncP h).elim, fun h => (h rfl).elim⟩
      · exact ⟨fun _ => hi0, fun _ => (hrank_rel c i hi0).mpr (hall4 c hcQ i)⟩
    have hcard_123 : ∀ c, (∀ i : Fin 4, chainRanks cidP c i ↔ i.val ≠ 0) →
        cardPred 4 (chainRanks cidP c) = 3 := by
      intro c hiff
      have hcompl : cardPred 4 (chainRanks cidP c) + cardPred 4 (fun i : Fin 4 => ¬ chainRanks cidP c i) = 4 :=
        cardPred_compl (chainRanks cidP c)
      have hnot : cardPred 4 (fun i : Fin 4 => ¬ chainRanks cidP c i) = 1 := by
        rw [cardPred_congr _ (fun i : Fin 4 => i = 0) (fun i => by
          rw [hiff]; constructor
          · intro h; apply Fin.ext; apply Classical.byContradiction; intro hne; exact h hne
          · intro h; rw [h]; exact fun h0 => h0 rfl)]
        exact cardPred_singleton (0 : Fin 4)
      omega
    have hcard_all : ∀ c, chainRanks cidP c 0 →
        (∀ i : Fin 4, chainRanks cidP c i) ∧ cardPred 4 (chainRanks cidP c) = 4 := by
      intro c hcP
      have hall : ∀ i : Fin 4, chainRanks cidP c i := fun i => by
        by_cases hi0 : i.val = 0
        · have hieq : i = 0 := Fin.ext hi0; rw [hieq]; exact hcP
        · exact (hrank_rel c i hi0).mpr (hall4 c (h0_imp c hcP) i)
      exact ⟨hall, (cardPred_eq_n_iff _).mpr hall⟩
    have hno0_eq : ∀ c, ¬ chainRanks cidQ c 0 →
        (∀ i : Fin 4, chainRanks cidP c i ↔ chainRanks cidQ c i) := by
      intro c hncQ i
      by_cases hi0 : i.val = 0
      · have hieq : i = 0 := Fin.ext hi0
        rw [hieq]; exact ⟨fun h => (hncQ (h0_imp c h)).elim, fun h => (hncQ h).elim⟩
      · exact hrank_rel c i hi0
    intro c₁ c₂ hle i hi
    have hle4 : cardPred 4 (chainRanks cidP c₁) ≤ cardPred 4 (chainRanks cidP c₂) := hle
    by_cases h2p : chainRanks cidP c₂ 0
    · exact (hcard_all c₂ h2p).1 i
    · by_cases h1p : chainRanks cidP c₁ 0
      · have h14 := (hcard_all c₁ h1p).2
        have h2lt : cardPred 4 (chainRanks cidP c₂) < 4 := by
          have hc : cardPred 4 (chainRanks cidP c₂) + cardPred 4 (fun j : Fin 4 => ¬ chainRanks cidP c₂ j) = 4 :=
            cardPred_compl (chainRanks cidP c₂)
          have hp : 0 < cardPred 4 (fun j : Fin 4 => ¬ chainRanks cidP c₂ j) :=
            (cardPred_pos_iff _).mpr ⟨0, h2p⟩
          omega
        omega
      · have hi0 : i.val ≠ 0 := by intro heq; exact h1p ((Fin.ext heq : i = 0) ▸ hi)
        by_cases h2q : chainRanks cidQ c₂ 0
        · exact (hghost_123 c₂ h2q h2p i).mpr hi0
        · by_cases h1q : chainRanks cidQ c₁ 0
          · have h13 := hcard_123 c₁ (hghost_123 c₁ h1q h1p)
            have h2le3 : cardPred 4 (chainRanks cidP c₂) ≤ 3 := by
              have hc : cardPred 4 (chainRanks cidP c₂) + cardPred 4 (fun j : Fin 4 => ¬ chainRanks cidP c₂ j) = 4 :=
                cardPred_compl (chainRanks cidP c₂)
              have hp : 0 < cardPred 4 (fun j : Fin 4 => ¬ chainRanks cidP c₂ j) :=
                (cardPred_pos_iff _).mpr ⟨0, h2p⟩
              omega
            apply Classical.byContradiction; intro hni
            have hc : cardPred 4 (chainRanks cidP c₂) + cardPred 4 (fun j : Fin 4 => ¬ chainRanks cidP c₂ j) = 4 :=
              cardPred_compl (chainRanks cidP c₂)
            have hge2 : 2 ≤ cardPred 4 (fun j : Fin 4 => ¬ chainRanks cidP c₂ j) := by
              have hsub : cardPred 4 (fun j : Fin 4 => j = 0 ∨ j = i) ≤
                          cardPred 4 (fun j : Fin 4 => ¬ chainRanks cidP c₂ j) := by
                apply cardPred_mono; intro j hj; rcases hj with rfl | rfl
                · exact h2p
                · exact hni
              rw [cardPred_union_disjoint _ _ (fun j ⟨h1, h2⟩ => by rw [h1] at h2; exact hi0 (congrArg Fin.val h2.symm))] at hsub
              rw [cardPred_singleton, cardPred_singleton] at hsub; exact hsub
            omega
          · have heq1 := cardPred_congr _ _ (hno0_eq c₁ h1q)
            have heq2 := cardPred_congr _ _ (hno0_eq c₂ h2q)
            rw [heq1, heq2] at hle4
            exact (hno0_eq c₂ h2q i).mpr (hnestQ c₁ c₂ hle4 i ((hno0_eq c₁ h1q i).mp hi))


/-- Padding the bottom level `L_0` of `P ∈ NM(r0, r1, r2, r3)` (`r0 ≤ r3 ≤ r1, r2`) up to `r3`
    with ghosts preserves NMP and transfers any nesting back to `P`. -/
theorem rank3_pad_bottom {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (hr03 : r0 ≤ r3) (hr31 : r3 ≤ r1) (hr32 : r3 ≤ r2)
    (hNest : ∀ Q : GradedPoset 3 (rank3Vec r3 r1 r2 r3), HasNMP Q → HasNesting Q) :
    HasNesting P :=
  rank3_pad_bottom_to r3 P hNMP hr03 hr31 hr32 (Nat.le_refl r3) hNest
/-! ## Part 2: Equal-Level Contraction (`r_0 = r_1`) -/

/-- Contracting equal adjacent levels `r_0 = r_1` in `P ∈ NM(r0, r0, r2, r3)` reduces to rank 2. -/
theorem rank3_contract_01_eq {r0 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r0 r2 r3))
    (hNMP : HasNMP P) (hU : IsRankUnimodal (rank3Vec r0 r0 r2 r3))
    (hWang : WangRank2Hyp) : HasNesting P := by
  have hHall : ∀ S : Fin r0 → Prop, cardPred r0 S ≤ cardPred r0 (bipNbhd (P.layer 0 1) S) := by
    intro S
    have h := hNMP.layer_nmp (i := 0) (j := 1) (by decide) S
    dsimp [rank3Vec] at h
    exact Nat.le_of_mul_le_mul_left h (P.pos 0)
  rcases hall_marriage (P.layer 0 1) hHall with ⟨M, hMinj, hMedge⟩
  have hMsurj := inj_imp_surj_fin M hMinj
  let Minv : Fin r0 → Fin r0 := fun u => Classical.choose (hMsurj u)
  have hMinv_spec : ∀ u, M (Minv u) = u := fun u => Classical.choose_spec (hMsurj u)
  let emb : Elem (rank2Vec r0 r2 r3) → Elem (rank3Vec r0 r0 r2 r3)
    | ⟨⟨0, _⟩, u⟩ => ⟨⟨1, by omega⟩, u⟩
    | ⟨⟨1, _⟩, v⟩ => ⟨⟨2, by omega⟩, v⟩
    | ⟨⟨2, _⟩, y⟩ => ⟨⟨3, by omega⟩, y⟩
  have hemb_rank : ∀ a, (emb a).1.val = a.1.val + 1 := by
    rintro ⟨⟨i, hi⟩, x⟩; match i with | 0 | 1 | 2 => rfl
  let Q : GradedPoset 2 (rank2Vec r0 r2 r3) := {
    pos := fun ⟨i, hi⟩ => match i with | 0 => P.pos 1 | 1 => P.pos 2 | 2 => P.pos 3
    le := fun a b => P.le (emb a) (emb b)
    le_refl := fun a => P.le_refl (emb a)
    le_antisymm := fun ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hab hba => by
      have h := P.le_antisymm _ _ hab hba
      match ia, ib with
      | 0, 0 | 1, 1 | 2, 2 => cases h; rfl
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => cases h
    le_trans := fun a b c hab hbc => P.le_trans _ _ _ hab hbc
    le_rank := fun a b hab => by
      have h := P.le_rank _ _ hab; rw [hemb_rank a, hemb_rank b] at h; omega
    le_same_rank := fun ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hab hsr => by
      have hi : ia = ib := congrArg Fin.val hsr; subst hi
      match ia with | 0 | 1 | 2 => have h := P.le_same_rank _ _ hab rfl; cases h; rfl
  }
  have hNMP_Q : HasNMP Q := by
    intro i j S
    have hei := rank2_eq_rank3_succ (r0 := r0) (r2 := r2) (r3 := r3) i
    have hej := rank2_eq_rank3_succ (r0 := r0) (r2 := r2) (r3 := r3) j
    let S3 : Fin (rank3Vec r0 r0 r2 r3 ⟨i.val + 1, by omega⟩) → Prop := fun x => S (x.cast hei.symm)
    have hP := hNMP ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ S3
    have hcardS : cardPred (rank2Vec r0 r2 r3 i) S = cardPred (rank3Vec r0 r0 r2 r3 ⟨i.val + 1, by omega⟩) S3 := by
      have hbi := sumFin_bijection
        (fun x : Fin (rank2Vec r0 r2 r3 i) => x.cast hei)
        (fun x : Fin (rank3Vec r0 r0 r2 r3 ⟨i.val + 1, by omega⟩) => x.cast hei.symm)
        (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
        (fun x => if S3 x then 1 else 0)
      refine Eq.trans ?_ hbi
      unfold cardPred; apply sumFin_congr; intro x
      change (if S x then 1 else 0) = (if S ((x.cast hei).cast hei.symm) then 1 else 0)
      have hcc : (x.cast hei).cast hei.symm = x := Fin.ext rfl; rw [hcc]
    have hnb_eq : cardPred (rank2Vec r0 r2 r3 j) (Q.nbhd i j S) =
                  cardPred (rank3Vec r0 r0 r2 r3 ⟨j.val + 1, by omega⟩) (P.nbhd ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ S3) := by
      have hemb_eq : ∀ (k : Fin 3) (x : Fin (rank2Vec r0 r2 r3 k)),
          emb ⟨k, x⟩ = ⟨⟨k.val + 1, by omega⟩, x.cast (rank2_eq_rank3_succ k)⟩ := by
        intro ⟨k, hk⟩ x; match k with | 0 | 1 | 2 => rfl
      have hbi := sumFin_bijection
        (fun y : Fin (rank2Vec r0 r2 r3 j) => y.cast hej)
        (fun y : Fin (rank3Vec r0 r0 r2 r3 ⟨j.val + 1, by omega⟩) => y.cast hej.symm)
        (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
        (fun y => if P.nbhd ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ S3 y then 1 else 0)
      refine Eq.trans ?_ hbi
      unfold cardPred; apply sumFin_congr; intro y
      have hiff : Q.nbhd i j S y ↔ P.nbhd ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ S3 (y.cast hej) := by
        unfold GradedPoset.nbhd GradedPoset.comparable; simp only [Q]
        constructor
        · rintro ⟨x, hxs, h1 | h2⟩
          · rw [hemb_eq i x, hemb_eq j y] at h1
            have hs3 : S3 (x.cast hei) := by change S ((x.cast hei).cast hei.symm); have hcc : (x.cast hei).cast hei.symm = x := Fin.ext rfl; rw [hcc]; exact hxs
            exact ⟨x.cast hei, hs3, Or.inl h1⟩
          · rw [hemb_eq i x, hemb_eq j y] at h2
            have hs3 : S3 (x.cast hei) := by change S ((x.cast hei).cast hei.symm); have hcc : (x.cast hei).cast hei.symm = x := Fin.ext rfl; rw [hcc]; exact hxs
            exact ⟨x.cast hei, hs3, Or.inr h2⟩
        · rintro ⟨x, hxs, h1 | h2⟩
          · refine ⟨x.cast hei.symm, hxs, Or.inl ?_⟩
            rw [hemb_eq i, hemb_eq j y]; have hcc : (x.cast hei.symm).cast hei = x := Fin.ext rfl; rw [hcc]; exact h1
          · refine ⟨x.cast hei.symm, hxs, Or.inr ?_⟩
            rw [hemb_eq i, hemb_eq j y]; have hcc : (x.cast hei.symm).cast hei = x := Fin.ext rfl; rw [hcc]; exact h2
      by_cases hq : Q.nbhd i j S y
      · have hp := hiff.mp hq; simp only [hq, hp, ite_true]
      · have hnp : ¬ P.nbhd ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ S3 (y.cast hej) := fun h => hq (hiff.mpr h)
        simp only [hq, hnp, ite_false]
    have hP' : rank2Vec r0 r2 r3 j * cardPred (rank3Vec r0 r0 r2 r3 ⟨i.val + 1, by omega⟩) S3 ≤
               rank2Vec r0 r2 r3 i * cardPred (rank3Vec r0 r0 r2 r3 ⟨j.val + 1, by omega⟩) (P.nbhd ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ S3) := by
      rw [hei, hej]; exact hP
    rw [hcardS, hnb_eq]; exact hP'
  have hU_Q : IsRankUnimodal (rank2Vec r0 r2 r3) := by
    rcases hU with ⟨m, hinc, hdec⟩
    let m' : Fin 3 := if hm : m.val = 0 then ⟨0, by omega⟩ else ⟨m.val - 1, by omega⟩
    refine ⟨m', ?_, ?_⟩
    · intro i j hij hjm
      by_cases hm0 : m.val = 0
      · have hm' : m'.val = 0 := by simp only [m', hm0, dite_true]
        have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
        have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
        rw [hi0, hj0]; exact Nat.le_refl _
      · have hm' : m'.val = m.val - 1 := by simp only [m', hm0, dite_false]
        rw [rank2_eq_rank3_succ i, rank2_eq_rank3_succ j]
        exact hinc ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro i j hmi hij
      by_cases hm0 : m.val = 0
      · rw [rank2_eq_rank3_succ i, rank2_eq_rank3_succ j]
        exact hdec ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · have hm' : m'.val = m.val - 1 := by simp only [m', hm0, dite_false]
        rw [rank2_eq_rank3_succ i, rank2_eq_rank3_succ j]
        exact hdec ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  rcases hWang.apply Q hNMP_Q hU_Q with ⟨K, cidQ, hnonQ, hchQ, hnestQ⟩
  let cidP : Elem (rank3Vec r0 r0 r2 r3) → Fin K
    | ⟨⟨0, _⟩, x⟩ => cidQ ⟨0, M x⟩
    | ⟨⟨1, _⟩, u⟩ => cidQ ⟨0, u⟩
    | ⟨⟨2, _⟩, v⟩ => cidQ ⟨1, v⟩
    | ⟨⟨3, _⟩, y⟩ => cidQ ⟨2, y⟩
  refine ⟨K, cidP, ?_, ?_, ?_⟩
  · intro c
    rcases hnonQ c with ⟨⟨⟨i, hi⟩, x⟩, hxc⟩
    match i with
    | 0 => exact ⟨⟨1, x⟩, hxc⟩
    | 1 => exact ⟨⟨2, x⟩, hxc⟩
    | 2 => exact ⟨⟨3, x⟩, hxc⟩
  · intro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hab
    match ia, ib with
    | 0, 0 =>
      have : xa = xb := hMinj _ _ (Q.eq_of_same_rank_comparable (hchQ ⟨0, M xa⟩ ⟨0, M xb⟩ hab))
      subst this; exact Or.inl (P.le_refl _)
    | 0, 1 =>
      have : M xa = xb := Q.eq_of_same_rank_comparable (hchQ ⟨0, M xa⟩ ⟨0, xb⟩ hab)
      subst this; exact Or.inl (hMedge xa)
    | 0, 2 =>
      rcases hchQ ⟨0, M xa⟩ ⟨1, xb⟩ hab with h1 | h2
      · exact Or.inl (P.le_trans _ _ _ (hMedge xa) h1)
      · have := P.le_rank _ _ h2; dsimp [emb] at this; omega
    | 0, 3 =>
      rcases hchQ ⟨0, M xa⟩ ⟨2, xb⟩ hab with h1 | h2
      · exact Or.inl (P.le_trans _ _ _ (hMedge xa) h1)
      · have := P.le_rank _ _ h2; dsimp [emb] at this; omega
    | 1, 0 =>
      have : xa = M xb := Q.eq_of_same_rank_comparable (hchQ ⟨0, xa⟩ ⟨0, M xb⟩ hab)
      subst this; exact Or.inr (hMedge xb)
    | 2, 0 =>
      rcases hchQ ⟨1, xa⟩ ⟨0, M xb⟩ hab with h1 | h2
      · have := P.le_rank _ _ h1; dsimp [emb] at this; omega
      · exact Or.inr (P.le_trans _ _ _ (hMedge xb) h2)
    | 3, 0 =>
      rcases hchQ ⟨2, xa⟩ ⟨0, M xb⟩ hab with h1 | h2
      · have := P.le_rank _ _ h1; dsimp [emb] at this; omega
      · exact Or.inr (P.le_trans _ _ _ (hMedge xb) h2)
    | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 2, 2 | 2, 3 | 3, 1 | 3, 2 | 3, 3 =>
      exact hchQ _ _ hab
  · have hiff0 : ∀ c, chainRanks cidP c 0 ↔ chainRanks cidQ c 0 := by
      intro c; unfold chainRanks; constructor
      · rintro ⟨x, hx⟩; exact ⟨M x, hx⟩
      · rintro ⟨u, hu⟩; exact ⟨Minv u, by dsimp [cidP]; rw [hMinv_spec u]; exact hu⟩
    have hiff_s : ∀ c (j : Fin 3), chainRanks cidP c ⟨j.val + 1, by omega⟩ ↔ chainRanks cidQ c j := by
      intro c ⟨j, hj⟩; match j with | 0 | 1 | 2 => exact Iff.rfl
    have hcard_rel : ∀ c, cardPred 4 (chainRanks cidP c) =
        cardPred 3 (chainRanks cidQ c) + (if chainRanks cidQ c 0 then 1 else 0) := by
      intro c
      have h0 : chainRanks cidP c 0 ↔ chainRanks cidQ c 0 := hiff0 c
      have h1 : chainRanks cidP c 1 ↔ chainRanks cidQ c 0 := hiff_s c 0
      have h2 : chainRanks cidP c 2 ↔ chainRanks cidQ c 1 := hiff_s c 1
      have h3 : chainRanks cidP c 3 ↔ chainRanks cidQ c 2 := hiff_s c 2
      have hsplit := sumFin_update (fun i : Fin 4 => if chainRanks cidP c i then 1 else 0) 0 0
      -- Biject `{1, 2, 3}` with `Fin 3`:
      have hrest : sumFin (fun i : Fin 4 => if i = 0 then 0 else if chainRanks cidP c i then 1 else 0) =
                   cardPred 3 (chainRanks cidQ c) := by
        let emb3 : Fin 3 → Fin 4 := fun j => ⟨j.val + 1, by omega⟩
        have hinj3 : ∀ j₁ j₂, emb3 j₁ = emb3 j₂ → j₁ = j₂ := fun _ _ h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [emb3] at this; omega)
        have hi := sumFin_injection emb3 hinj3 (fun i : Fin 4 => if i = 0 then 0 else if chainRanks cidP c i then 1 else 0)
        have hleft : sumFin (fun j : Fin 3 => if emb3 j = 0 then 0 else if chainRanks cidP c (emb3 j) then 1 else 0) =
                     cardPred 3 (chainRanks cidQ c) := by
          unfold cardPred; apply sumFin_congr; intro j
          have hne : emb3 j ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp [emb3] at this; omega
          simp only [hne, ite_false]
          by_cases hj : chainRanks cidQ c j
          · have hp : chainRanks cidP c (emb3 j) := (hiff_s c j).mpr hj
            simp only [hp, hj, ite_true]
          · have hnp : ¬ chainRanks cidP c (emb3 j) := fun h => hj ((hiff_s c j).mp h)
            simp only [hnp, hj, ite_false]
        have hright : sumFin (fun i : Fin 4 => if ∃ j : Fin 3, emb3 j = i then
                        (if i = 0 then 0 else if chainRanks cidP c i then 1 else 0) else 0) =
                      sumFin (fun i : Fin 4 => if i = 0 then 0 else if chainRanks cidP c i then 1 else 0) := by
          apply sumFin_congr; intro i
          by_cases hi0 : i = 0
          · subst hi0; simp
          · have hex : ∃ j : Fin 3, emb3 j = i := by
              have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
              exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp [emb3]; omega)⟩
            simp [hex]
        omega
      have h0eq : (if chainRanks cidP c 0 then 1 else 0) = (if chainRanks cidQ c 0 then 1 else 0) := by
        by_cases hc : chainRanks cidQ c 0
        · have hp := h0.mpr hc; simp only [hp, hc, ite_true]
        · have hnp : ¬ chainRanks cidP c 0 := fun h => hc (h0.mp h)
          simp only [hnp, hc, ite_false]
      unfold cardPred at hrest ⊢; omega
    intro c₁ c₂ hle ⟨i, hi⟩ hci
    have hle4 : cardPred 4 (chainRanks cidP c₁) ≤ cardPred 4 (chainRanks cidP c₂) := hle
    have hleQ : cardPred 3 (chainRanks cidQ c₁) ≤ cardPred 3 (chainRanks cidQ c₂) := by
      apply Classical.byContradiction; intro hgt
      have h0imp := hnestQ c₂ c₁ (by change cardPred 3 _ ≤ cardPred 3 _; omega) 0
      have h1 := hcard_rel c₁; have h2 := hcard_rel c₂
      by_cases c20 : chainRanks cidQ c₂ 0
      · have c10 := h0imp c20; simp only [c10, c20, ite_true] at h1 h2; omega
      · simp only [c20, ite_false, Nat.add_zero] at h2
        by_cases c10 : chainRanks cidQ c₁ 0
        · simp only [c10, ite_true] at h1; omega
        · simp only [c10, ite_false, Nat.add_zero] at h1; omega
    match i with
    | 0 => exact (hiff0 c₂).mpr (hnestQ c₁ c₂ hleQ 0 ((hiff0 c₁).mp hci))
    | 1 => exact (hiff_s c₂ 0).mpr (hnestQ c₁ c₂ hleQ 0 ((hiff_s c₁ 0).mp hci))
    | 2 => exact (hiff_s c₂ 1).mpr (hnestQ c₁ c₂ hleQ 1 ((hiff_s c₁ 1).mp hci))
    | 3 => exact (hiff_s c₂ 2).mpr (hnestQ c₁ c₂ hleQ 2 ((hiff_s c₁ 2).mp hci))

/-! ## Part 3: Monotone Rank-3 Profiles (`r_0 ≤ r_1 ≤ r_2 ≤ r_3`) -/

/-- Any monotone rank-3 NMP poset (`r_0 ≤ r_1 ≤ r_2 ≤ r_3`) is nested directly by composing
    three saturating matchings from Hall's Marriage Theorem. -/
theorem rank3_monotone_nested {r0 r1 r2 r3 : Nat} (P : GradedPoset 3 (rank3Vec r0 r1 r2 r3))
    (hNMP : HasNMP P) (h01 : r0 ≤ r1) (h12 : r1 ≤ r2) (h23 : r2 ≤ r3) : HasNesting P := by
  have hall_layer : ∀ {i j : Fin 4} (hij : i.val < j.val)
      (hle : rank3Vec r0 r1 r2 r3 i ≤ rank3Vec r0 r1 r2 r3 j),
      ∃ M : Fin (rank3Vec r0 r1 r2 r3 i) → Fin (rank3Vec r0 r1 r2 r3 j),
        (∀ x₁ x₂, M x₁ = M x₂ → x₁ = x₂) ∧ ∀ x, P.le ⟨i, x⟩ ⟨j, M x⟩ := by
    intro i j hij hle
    apply hall_marriage (P.layer i j)
    intro S
    have h := hNMP.layer_nmp hij S
    have h1 : rank3Vec r0 r1 r2 r3 i * cardPred (rank3Vec r0 r1 r2 r3 i) S ≤
              rank3Vec r0 r1 r2 r3 j * cardPred (rank3Vec r0 r1 r2 r3 i) S :=
      Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h) (P.pos i)
  rcases hall_layer (i := 0) (j := 1) (by decide) h01 with ⟨M01, hM01_inj, hM01_le⟩
  rcases hall_layer (i := 1) (j := 2) (by decide) h12 with ⟨M12, hM12_inj, hM12_le⟩
  rcases hall_layer (i := 2) (j := 3) (by decide) h23 with ⟨M23, hM23_inj, hM23_le⟩
  -- Every chain is uniquely identified by its rank-3 endpoint `y : Fin r3`!
  let cid : Elem (rank3Vec r0 r1 r2 r3) → Fin r3
    | ⟨⟨0, _⟩, x⟩ => M23 (M12 (M01 x))
    | ⟨⟨1, _⟩, u⟩ => M23 (M12 u)
    | ⟨⟨2, _⟩, v⟩ => M23 v
    | ⟨⟨3, _⟩, y⟩ => y
  refine ⟨r3, cid, ?_, ?_, ?_⟩
  · intro y; exact ⟨⟨3, y⟩, rfl⟩
  · intro ⟨⟨ia, hia⟩, xa⟩ ⟨⟨ib, hib⟩, xb⟩ hab
    have h02 : ∀ x, P.le ⟨0, x⟩ ⟨2, M12 (M01 x)⟩ := fun x => P.le_trans _ _ _ (hM01_le x) (hM12_le (M01 x))
    have h03 : ∀ x, P.le ⟨0, x⟩ ⟨3, M23 (M12 (M01 x))⟩ := fun x => P.le_trans _ _ _ (h02 x) (hM23_le _)
    have h13 : ∀ u, P.le ⟨1, u⟩ ⟨3, M23 (M12 u)⟩ := fun u => P.le_trans _ _ _ (hM12_le u) (hM23_le _)
    match ia, ib with
    | 0, 0 =>
      have : xa = xb := hM01_inj _ _ (hM12_inj _ _ (hM23_inj _ _ hab))
      subst this; exact Or.inl (P.le_refl _)
    | 0, 1 =>
      have : M01 xa = xb := hM12_inj _ _ (hM23_inj _ _ hab)
      subst this; exact Or.inl (hM01_le xa)
    | 0, 2 =>
      have : M12 (M01 xa) = xb := hM23_inj _ _ hab
      subst this; exact Or.inl (h02 xa)
    | 0, 3 => dsimp [cid] at hab; subst hab; exact Or.inl (h03 xa)
    | 1, 0 =>
      have : xa = M01 xb := hM12_inj _ _ (hM23_inj _ _ hab)
      subst this; exact Or.inr (hM01_le xb)
    | 1, 1 =>
      have : xa = xb := hM12_inj _ _ (hM23_inj _ _ hab)
      subst this; exact Or.inl (P.le_refl _)
    | 1, 2 =>
      have : M12 xa = xb := hM23_inj _ _ hab
      subst this; exact Or.inl (hM12_le xa)
    | 1, 3 => dsimp [cid] at hab; subst hab; exact Or.inl (h13 xa)
    | 2, 0 =>
      have : xa = M12 (M01 xb) := hM23_inj _ _ hab
      subst this; exact Or.inr (h02 xb)
    | 2, 1 =>
      have : xa = M12 xb := hM23_inj _ _ hab
      subst this; exact Or.inr (hM12_le xb)
    | 2, 2 =>
      have : xa = xb := hM23_inj _ _ hab
      subst this; exact Or.inl (P.le_refl _)
    | 2, 3 => dsimp [cid] at hab; subst hab; exact Or.inl (hM23_le xa)
    | 3, 0 => dsimp [cid] at hab; subst hab; exact Or.inr (h03 xb)
    | 3, 1 => dsimp [cid] at hab; subst hab; exact Or.inr (h13 xb)
    | 3, 2 => dsimp [cid] at hab; subst hab; exact Or.inr (hM23_le xb)
    | 3, 3 => dsimp [cid] at hab; subst hab; exact Or.inl (P.le_refl _)
  · -- Every chain `y : Fin r3` has upward-closed rank set `{k, ..., 3}`!
    have hup : ∀ (y : Fin r3) (i j : Fin 4), i.val ≤ j.val → chainRanks cid y i → chainRanks cid y j := by
      intro y ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij ⟨a, ha⟩
      match iv, jv with
      | 0, 0 => exact ⟨a, ha⟩
      | 0, 1 => exact ⟨M01 a, ha⟩
      | 0, 2 => exact ⟨M12 (M01 a), ha⟩
      | 0, 3 => exact ⟨y, rfl⟩
      | 1, 1 => exact ⟨a, ha⟩
      | 1, 2 => exact ⟨M12 a, ha⟩
      | 1, 3 => exact ⟨y, rfl⟩
      | 2, 2 => exact ⟨a, ha⟩
      | 2, 3 => exact ⟨y, rfl⟩
      | 3, 3 => exact ⟨y, rfl⟩
      | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => dsimp at hij; omega
    -- Upward-closed sets on `Fin 4` are totally ordered by inclusion, hence nested by cardinality!
    intro c₁ c₂ hle i hi
    apply Classical.byContradiction; intro hni
    -- Then every `j` in `chainRanks cid c₂` must satisfy `j > i` (else `hup` gives `c₂` hits `i`),
    -- so `chainRanks cid c₂` is a STRICT subset of `chainRanks cid c₁` (missing `i`)!
    have hsub : ∀ j : Fin 4, chainRanks cid c₂ j → chainRanks cid c₁ j := by
      intro j hj
      have hgt : i.val < j.val := by
        apply Classical.byContradiction; intro hleji
        exact hni (hup c₂ j i (by omega) hj)
      exact hup c₁ i j (by omega) hi
    have hlt := cardPred_lt_of_strict_sub _ _ hsub i hi hni
    have hle4 : cardPred 4 (chainRanks cid c₁) ≤ cardPred 4 (chainRanks cid c₂) := hle
    omega

end Griggs
