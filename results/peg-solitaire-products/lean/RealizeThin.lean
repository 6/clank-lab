import Thin

namespace PegProduct

theorem fin2_cases (v : Fin 2) : v = 0 ∨ v = 1 := by
  have size := v.isLt
  by_cases hz : v.val = 0
  · exact .inl (Fin.eq_of_val_eq hz)
  · exact .inr (Fin.eq_of_val_eq (show v.val = 1 by omega))

theorem fin2_edge {a b : Fin 2} (different : a ≠ b) : (star 1).adj a b := by
  refine ⟨different, ?_⟩
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp_all

def squareRow (keep : Fin (m+1)) (i : Fin 2) : Fin (m+1) :=
  if i = 0 then 0 else keep

theorem squareRow_zero {keep : Fin (m+1)} (hk : keep ≠ 0) (i : Fin 2) :
    squareRow keep i = 0 ↔ i = 0 := by
  by_cases hi : i = 0 <;> simp [squareRow, hi, hk]

def squareEmbed (keep : Fin (m+1)) (v : Sites 1 1) : Sites m 1 :=
  (squareRow keep v.1, v.2)

theorem squareEmbed_injective {keep : Fin (m+1)} (hk : keep ≠ 0) :
    Function.Injective (squareEmbed keep) := by
  intro a b eq
  have first := congrArg Prod.fst eq
  have second := congrArg (fun v : Sites m 1 => v.2) eq
  change a.2 = b.2 at second
  apply Prod.ext _ second
  by_cases h : a.1 = 0
  · exact h.trans (((squareRow_zero hk b.1).mp (first.symm.trans ((squareRow_zero hk a.1).mpr h))).symm)
  · have hb : b.1 ≠ 0 := fun hb => h ((squareRow_zero hk a.1).mp (first.trans ((squareRow_zero hk b.1).mpr hb)))
    exact ((fin2_cases a.1).resolve_left h).trans (((fin2_cases b.1).resolve_left hb).symm)

theorem squareEmbed_edges {keep : Fin (m+1)} (hk : keep ≠ 0) (a b : Sites 1 1) :
    (starProduct 1 1).adj a b ↔ (starProduct m 1).adj (squareEmbed keep a) (squareEmbed keep b) := by
  have rowEq : squareRow keep a.1 = squareRow keep b.1 ↔ a.1 = b.1 := by
    constructor
    · intro h
      have p : squareEmbed keep (a.1, (0 : Fin 2)) = squareEmbed keep (b.1, 0) :=
        Prod.ext h rfl
      have pairEq : (a.1, (0 : Fin 2)) = (b.1, 0) := squareEmbed_injective hk p
      exact (Prod.mk.inj pairEq).1
    · exact congrArg (squareRow keep)
  change ((a.1 = b.1 ∧ (star 1).adj a.2 b.2) ∨
      (a.2 = b.2 ∧ a.1 ≠ b.1 ∧ (a.1.val = 0 ∨ b.1.val = 0))) ↔ _
  have zero (i : Fin 2) : (squareRow keep i).val = 0 ↔ i.val = 0 := by
    exact ⟨fun h => congrArg Fin.val ((squareRow_zero hk i).mp (Fin.eq_of_val_eq h)),
      fun h => congrArg Fin.val ((squareRow_zero hk i).mpr (Fin.eq_of_val_eq h))⟩
  change _ ↔ ((squareRow keep a.1 = squareRow keep b.1 ∧ (star 1).adj a.2 b.2) ∨
      (a.2 = b.2 ∧ squareRow keep a.1 ≠ squareRow keep b.1 ∧
        ((squareRow keep a.1).val = 0 ∨ (squareRow keep b.1).val = 0)))
  simp only [ne_eq, rowEq, zero]

theorem squareEmbed_image {keep : Fin (m+1)} (w : Sites m 1) :
    (∃ v, squareEmbed keep v = w) ↔ w.1 = 0 ∨ w.1 = keep := by
  constructor
  · rintro ⟨v, rfl⟩
    rcases fin2_cases v.1 with h | h <;> simp [squareEmbed, squareRow, h]
  · rintro (h | h)
    · exact ⟨(0,w.2), Prod.ext (by simpa [squareEmbed, squareRow] using h.symm) rfl⟩
    · exact ⟨(1,w.2), Prod.ext (by simpa [squareEmbed, squareRow] using h.symm) rfl⟩

def remainingRungs {m : Nat} (rows : List (Fin (m+1))) (v : Sites m 1) : Prop := v.1 ∈ rows

theorem remove_rungs {m : Nat} {keep : Fin (m+1)} (hk : keep ≠ 0)
    (state : Sites 1 1 → Prop) (mixed : Mixed state (rowFiber (0 : Fin 2)))
    (rows : List (Fin (m+1))) (nodup : rows.Nodup)
    (fresh : ∀ r ∈ rows, r ≠ 0 ∧ r ≠ keep) :
    RungChain (starProduct m 1) rowFiber rows
      (framed (squareEmbed keep) (remainingRungs rows) state)
      (framed (squareEmbed keep) (remainingRungs []) state) := by
  induction rows with
  | nil => exact .nil _
  | cons r tail ih =>
    obtain ⟨⟨a, ha, occ⟩, ⟨b, hb, vac⟩⟩ := mixed
    have diff : a.2 ≠ b.2 := fun h => vac ((Prod.ext (ha.trans hb.symm) h) ▸ occ)
    obtain ⟨notCenter, notKeep⟩ := fresh r (by simp)
    let frame := framed (squareEmbed keep) (remainingRungs tail) state
    let a' : Sites m 1 := (r, a.2)
    let b' : Sites m 1 := (r, b.2)
    have hfa : (squareEmbed keep a).1 = 0 := by simp [squareEmbed, squareRow, show a.1 = 0 from ha]
    have hfb : (squareEmbed keep b).1 = 0 := by simp [squareEmbed, squareRow, show b.1 = 0 from hb]
    have rung : rowFiber r = (fun v => v = a' ∨ v = b') := by
      funext v
      apply propext
      constructor
      · intro h
        by_cases hv : v.2 = a.2
        · exact .inl (Prod.ext h hv)
        · have other : v.2 = b.2 := by
            rcases fin2_cases a.2 with aa | aa <;> rcases fin2_cases b.2 with bb | bb <;>
              rcases fin2_cases v.2 with vv | vv <;> simp_all
          exact .inr (Prod.ext h other)
      · rintro (rfl | rfl) <;> rfl
    have before : framed (squareEmbed keep) (remainingRungs (r :: tail)) state =
        overlay (rowFiber r) frame full := by
      funext v
      apply propext
      by_cases hv : rowFiber r v
      · have noImage : ¬∃ w, squareEmbed keep w = v := by
          rw [squareEmbed_image]
          exact fun h => h.elim (fun e => notCenter (hv.symm.trans e))
            (fun e => notKeep (hv.symm.trans e))
        rw [framed_outside noImage, overlayOn hv]
        simp [remainingRungs, full, show v.1 = r from hv]
      · rw [overlayOff hv]
        simp [framed, frame, remainingRungs, show v.1 ≠ r from hv]
    have after : frame = overlay (rowFiber r) frame empty := by
      funext v
      apply propext
      by_cases hv : rowFiber r v
      · have noImage : ¬∃ w, squareEmbed keep w = v := by
          rw [squareEmbed_image]
          exact fun h => h.elim (fun e => notCenter (hv.symm.trans e))
            (fun e => notKeep (hv.symm.trans e))
        have notTail := (List.nodup_cons.mp nodup).1
        rw [overlayOn hv, show frame v = framed (squareEmbed keep) (remainingRungs tail) state v from rfl,
          framed_outside noImage]
        simp [remainingRungs, show v.1 = r from hv, notTail, empty]
      · exact (overlayOff hv).symm
    have rEdge : (star m).adj r 0 := ⟨notCenter, .inr rfl⟩
    have sqEdge : (starProduct 1 1).adj a b := .inl ⟨ha.trans hb.symm, fin2_edge diff⟩
    have sqReverse : (starProduct 1 1).adj b a := .inl ⟨hb.trans ha.symm, fin2_edge (Ne.symm diff)⟩
    have ax : (starProduct m 1).adj a' (squareEmbed keep a) := .inr ⟨rfl, hfa.symm ▸ rEdge⟩
    have bx : (starProduct m 1).adj b' (squareEmbed keep b) := .inr ⟨rfl, hfb.symm ▸ rEdge⟩
    have outsideA (v : Sites m 1) (h : v.1 = 0) (w : Sites m 1) (hr : w.1 = r) :
        v ≠ w := fun e => notCenter (hr.symm.trans ((congrArg Prod.fst e).symm.trans h))
    have part : RungStep (starProduct m 1) (rowFiber r)
        (framed (squareEmbed keep) (remainingRungs (r :: tail)) state) frame :=
      ⟨frame, squareEmbed keep a, squareEmbed keep b, a', b', rung,
        outsideA _ hfa _ rfl, outsideA _ hfa _ rfl, outsideA _ hfb _ rfl, outsideA _ hfb _ rfl,
        fun e => diff (congrArg (fun v : Sites m 1 => v.2) e),
        (framed_inside (squareEmbed_injective hk) _ _ _).mpr occ,
        fun h => vac ((framed_inside (squareEmbed_injective hk) _ _ _).mp h),
        ax, (squareEmbed_edges hk _ _).mp sqEdge, bx, (squareEmbed_edges hk _ _).mp sqReverse,
        before, after⟩
    exact .cons part (ih (List.nodup_cons.mp nodup).2 (fun v hv => fresh v (by simp [hv])))

theorem realize_thin : ThinGeometry := by
  intro m hm x y edge
  have hm1 : 1 < m+1 := by omega
  let one : Fin (m+1) := ⟨1, hm1⟩
  have nonzeroOne : one ≠ 0 := fun e => Nat.noConfusion (congrArg Fin.val e)
  have atMostOne : x.1 = y.1 ∨ x.1 = 0 ∨ y.1 = 0 := by
    rcases edge with h | h
    · exact .inl h.1
    · rcases h.2.2 with e | e
      · exact .inr (.inl (Fin.eq_of_val_eq e))
      · exact .inr (.inr (Fin.eq_of_val_eq e))
  obtain ⟨keep, nonzero, hx, hy⟩ :
      ∃ k : Fin (m+1), k ≠ 0 ∧ (x.1 = 0 ∨ x.1 = k) ∧ (y.1 = 0 ∨ y.1 = k) := by
    by_cases h : x.1 = 0
    · by_cases j : y.1 = 0
      · exact ⟨one, nonzeroOne, .inl h, .inl j⟩
      · exact ⟨y.1, j, .inl h, .inr rfl⟩
    · refine ⟨x.1, h, .inr rfl, ?_⟩
      rcases atMostOne with e | e | e
      · exact .inr e.symm
      · exact False.elim (h e)
      · exact .inl e
  let e : Embedding (starProduct 1 1) (starProduct m 1) :=
    ⟨squareEmbed keep, squareEmbed_injective nonzero, fun h => (squareEmbed_edges nonzero _ _).mp h⟩
  obtain ⟨x0, hx0⟩ := (squareEmbed_image x).mpr hx
  obtain ⟨y0, hy0⟩ := (squareEmbed_image y).mpr hy
  have localEdge : (starProduct 1 1).adj x0 y0 := by
    apply (squareEmbed_edges nonzero _ _).mpr
    rwa [hx0, hy0]
  let fresh := (List.finRange (m+1)).filter (fun r => r != 0 && r != keep)
  have memFresh (r : Fin (m+1)) : r ∈ fresh ↔ r ≠ 0 ∧ r ≠ keep := by simp [fresh]
  have start : framed e.site (remainingRungs fresh) (oneHole x0) = oneHole x := by
    funext w
    apply propext
    by_cases image : ∃ v, e.site v = w
    · obtain ⟨v, rfl⟩ := image
      rw [framed_inside e.injective]
      change (v ≠ x0) ↔ (squareEmbed keep v ≠ x)
      rw [← hx0]
      exact not_congr ⟨congrArg (squareEmbed keep), fun h => e.injective h⟩
    · rw [framed_outside image]
      have constraints : w.1 ≠ 0 ∧ w.1 ≠ keep := by
        change ¬∃ v, squareEmbed keep v = w at image
        rw [squareEmbed_image, not_or] at image
        exact image
      exact iff_of_true ((memFresh w.1).mpr constraints)
        (fun h => image ⟨x0, hx0.trans h.symm⟩)
  have last : framed e.site (remainingRungs []) (singleton y0) = singleton y := by
    funext w
    apply propext
    by_cases image : ∃ v, e.site v = w
    · obtain ⟨v, rfl⟩ := image
      rw [framed_inside e.injective]
      change (v = y0) ↔ (squareEmbed keep v = y)
      rw [← hy0]
      exact ⟨congrArg (squareEmbed keep), fun h => e.injective h⟩
    · rw [framed_outside image]
      exact iff_of_false List.not_mem_nil (fun h => image ⟨y0, hy0.trans h.symm⟩)
  refine ⟨⟨e, x0, y0, localEdge, squareRow keep, fun _ => rfl, fresh, ?_,
    remainingRungs fresh, remainingRungs [], start, last, ?_⟩⟩
  · intro i
    by_cases h : i ∈ fresh
    · exact .inr h
    · left
      have cases : i = 0 ∨ i = keep := by
        classical
        by_cases a : i = 0
        · exact .inl a
        · by_cases b : i = keep
          · exact .inr b
          · exact False.elim (h ((memFresh i).mpr ⟨a,b⟩))
      rcases cases with h | h
      · exact ⟨0, by simp [squareRow, h]⟩
      · exact ⟨1, by simp [squareRow, h]⟩
  · intro state mixed
    exact remove_rungs nonzero state mixed fresh
      (List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)) (fun r h => (memFresh r).mp h)

theorem conjecture_of_spanning_and_pump (spanning : SpanningGeometry) (pump : PumpGeometry) :
    Claim := conjecture_of_geometry spanning realize_thin pump

#print axioms conjecture_of_spanning_and_pump

end PegProduct
