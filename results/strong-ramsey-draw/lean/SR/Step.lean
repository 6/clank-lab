import SR.Sound
set_option linter.unusedVariables false
namespace SR

theorem nbeq {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, by rintro rfl; exact Nat.beq_refl _⟩
theorem nblt {a b : Nat} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

def Bnd (r : Nat) (p : Pos) : Prop :=
  ∀ m k a b c d, D6 m k a b c d → Open p.B m k a b c d → cnt p.A m k a b c d ≤ r

theorem D6.swap {m k a b c d} (h : D6 m k a b c d) : D6 k m a b c d := by unfold D6 at *; grind
theorem Open.swap {B : Gr} (s : ∀ u v, B u v = B v u) {m k a b c d} (h : Open B m k a b c d) : Open B k m a b c d := by
  unfold Open at *; rw [s k m]; grind

/-- a new edge matters only for copies with one of its ends in the base -/
theorem Bnd.touch {r q s t} (hw : WF q) (h : Bnd r q) (f : Free q s t)
    (h1 : ∀ k a b c d, D6 s k a b c d → Open q.B s k a b c d → cnt (addE q.A s t) s k a b c d ≤ r)
    (h2 : ∀ k a b c d, D6 t k a b c d → Open q.B t k a b c d → cnt (addE q.A s t) t k a b c d ≤ r) :
    Bnd r (play1 q s t) := by
  have w := (hw.p1 f).sA
  intro m k a b c d hd ho
  simp only [play1] at *
  by_cases e1 : m = s
  · subst e1; exact h1 _ _ _ _ _ hd ho
  by_cases e2 : m = t
  · subst e2; exact h2 _ _ _ _ _ hd ho
  by_cases e3 : k = s
  · subst e3; rw [cnt_swap _ w]; exact h1 _ _ _ _ _ hd.swap (ho.swap hw.sB)
  by_cases e4 : k = t
  · subst e4; rw [cnt_swap _ w]; exact h2 _ _ _ _ _ hd.swap (ho.swap hw.sB)
  have r1 : ∀ v, addE q.A s t m v = q.A m v := by intro v; simp only [addE]; grind
  have r2 : ∀ v, addE q.A s t k v = q.A k v := by intro v; simp only [addE]; grind
  have := h m k a b c d hd ho
  unfold cnt at *; simp only [r1, r2]; exact this

section
variable {N A B : Nat} {φ : Nat → Nat} {p : Pos}

theorem Inv.outside_cnt (I : Inv N A B φ p) {m k a b c d} (o : Outside N φ m) (hd : D6 m k a b c d) :
    cnt p.A m k a b c d ≤ 5 := by
  obtain ⟨y, hy⟩ := I.leaf o
  have := main_leaf hd hy
  have := tl (p.A k a); have := tl (p.A k b); have := tl (p.A k c); have := tl (p.A k d)
  unfold cnt; omega

theorem Inv.nt_main (I : Inv N A B φ p) {u} (hu : u < N) (h : ∀ w, w < N → w ≠ u → ntc N A B u w = true)
    {k a b c d} (hd : D6 (φ u) k a b c d) (ho : Open p.B (φ u) k a b c d) : cnt p.A (φ u) k a b c d ≤ 7 := by
  rcases in_or (N := N) (φ := φ) k with ⟨w, hw, rfl⟩ | o
  · have huw : u ≠ w := by rintro rfl; exact hd.1 rfl
    rw [cnt_pg]; exact I.nt_pair hu hw huw (h w hw huw.symm) ho.1 (Pg.of hd ho)
  · have := I.outside_cnt o hd.swap
    rw [cnt_swap _ I.wf.sA]; omega

theorem Inv.few_main (I : Inv N A B φ p) (hO : ∀ z, Outside N φ z → ∀ v, p.A z v = false)
    {u} (hu : u < N) (h : ∀ w, w < N → w ≠ u → fewc A B u w = true)
    {k a b c d} (hd : D6 (φ u) k a b c d) (ho : Open p.B (φ u) k a b c d) : cnt p.A (φ u) k a b c d ≤ 5 := by
  rcases in_or (N := N) (φ := φ) k with ⟨w, hw, rfl⟩ | o
  · have huw : u ≠ w := by rintro rfl; exact hd.1 rfl
    rw [cnt_pg]; exact I.few_pair hO hu hw huw (h w hw huw.symm) ho.1 (Pg.of hd ho)
  · have := I.outside_cnt o hd.swap
    rw [cnt_swap _ I.wf.sA]; omega

theorem pairs_iff {n f} (h : pairs n f = true) {i j} (hj : j < n) (hi : i < j) : f i j = true :=
  allLt_iff (allLt_iff h j hj) i hi

theorem Inv.noThreat (I : Inv N A B φ p) (h : pairs N (ntc N A B) = true) : NoThreat p := by
  intro m k a b c d hd ho
  rcases in_or (N := N) (φ := φ) m with ⟨u, hu, rfl⟩ | o
  · rcases in_or (N := N) (φ := φ) k with ⟨w, hw, rfl⟩ | o
    · rcases Nat.lt_trichotomy u w with q | q | q
      · rw [cnt_pg]; exact I.nt_pair hu hw (by omega) (pairs_iff h hw q) ho.1 (Pg.of hd ho)
      · subst q; exact absurd rfl hd.1
      · rw [cnt_swap _ I.wf.sA, cnt_pg]
        have ho := ho.swap I.wf.sB
        exact I.nt_pair hw hu (by omega) (pairs_iff h hu q) ho.1 (Pg.of hd.swap ho)
    · have := I.outside_cnt o hd.swap
      rw [cnt_swap _ I.wf.sA]; omega
  · have := I.outside_cnt o hd; omega

theorem Inv.bnd5 (I : Inv N A B φ p) (hO : ∀ z, Outside N φ z → ∀ v, p.A z v = false)
    (h : pairs N (fewc A B) = true) : Bnd 5 p := by
  intro m k a b c d hd ho
  rcases in_or (N := N) (φ := φ) m with ⟨u, hu, rfl⟩ | o
  · rcases in_or (N := N) (φ := φ) k with ⟨w, hw, rfl⟩ | o
    · rcases Nat.lt_trichotomy u w with q | q | q
      · rw [cnt_pg]; exact I.few_pair hO hu hw (by omega) (pairs_iff h hw q) ho.1 (Pg.of hd ho)
      · subst q; exact absurd rfl hd.1
      · rw [cnt_swap _ I.wf.sA, cnt_pg]
        have ho := ho.swap I.wf.sB
        exact I.few_pair hO hw hu (by omega) (pairs_iff h hu q) ho.1 (Pg.of hd.swap ho)
    · have := I.outside_cnt o hd.swap
      rw [cnt_swap _ I.wf.sA]; omega
  · have := I.outside_cnt o hd; omega

/-! ### keeping the picture up to date -/
theorem HH.mono {A : Gr} {x y u v} (h : HH A x y) : HH (addE A u v) x y := by
  obtain ⟨e, a, b, c, ab, ac, bc, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨addE_mono e, a, b, c, ab, ac, bc, addE_mono h1, addE_mono h2, addE_mono h3, addE_mono h4,
    addE_mono h5, addE_mono h6⟩

theorem addE_off {A : Gr} {u v z w} (h : z ≠ u) (h' : z ≠ v) : addE A u v z w = A z w := by
  simp only [addE]; grind

theorem Inv.edge (I : Inv N A B φ p) {u v} (hu : u < N) (hv : v < N) (f : Free p (φ u) (φ v)) :
    Inv N (addM A u v) B φ (play1 p (φ u) (φ v)) := by
  have n16 := I.n16
  refine ⟨I.wf.p1 f, n16, I.inj, ?_, I.hB, ?_⟩
  · intro i j hi hj
    rw [bit_addM (by omega) (by omega) (by omega) (by omega), ← I.ha _ _ hi hj]
    have e : ∀ {a b}, a < N → b < N → (φ a == φ b) = (a == b) := by
      intro a b ha hb; rw [Bool.eq_iff_iff]; simp; exact ⟨I.inj _ _ ha hb, fun e => e ▸ rfl⟩
    simp only [play1, addE, e hi hu, e hi hv, e hj hu, e hj hv]
  · intro z o
    have r : ∀ w, addE p.A (φ u) (φ v) z w = p.A z w := fun w => addE_off (o u hu).symm (o v hv).symm
    simp only [play1, Pend, r]
    rcases I.out z o with h | ⟨x, y, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, y, h1, h2, h3.mono⟩

theorem Inv.p2 (I : Inv N A B φ p) {s t} (f : Free p s t) : Inv N A B φ (play2 p s t) := by
  refine ⟨I.wf.p2 f, I.n16, I.inj, I.ha, fun i j hi hj h => addE_mono (I.hB i j hi hj h), ?_⟩
  intro z o
  rcases I.out z o with h | ⟨x, y, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, y, h1, addE_mono h2, h3⟩

def ext (φ : Nat → Nat) (N z : Nat) : Nat → Nat := fun i => if i = N then z else φ i
theorem ext_lt {i z} (h : i < N) : ext φ N z i = φ i := by unfold ext; rw [if_neg (by omega)]
theorem ext_eq {z} : ext φ N z N = z := by simp [ext]

theorem Outside.ext {z y} (o : Outside (N+1) (ext φ N z) y) : Outside N φ y ∧ y ≠ z :=
  ⟨fun i hi e => o i (by omega) (by rw [ext_lt hi]; exact e), fun e => o N (by omega) (by rw [ext_eq, e])⟩

theorem ext_inj {z} (I : Inv N A B φ p) (o : Outside N φ z) :
    ∀ i j, i < N+1 → j < N+1 → SR.ext φ N z i = SR.ext φ N z j → i = j := by
  intro i j hi hj e
  by_cases h1 : i = N <;> by_cases h2 : j = N
  · omega
  · subst h1; rw [ext_eq, ext_lt (by omega)] at e; exact absurd e.symm (o j (by omega))
  · subst h2; rw [ext_eq, ext_lt (by omega)] at e; exact absurd e (o i (by omega))
  · rw [ext_lt (by omega), ext_lt (by omega)] at e; exact I.inj _ _ (by omega) (by omega) e

theorem Sup.off {X : Nat} (h : Sup N X) (hN : N < 16) : (∀ j, j < 16 → bit X N j = false) ∧ (∀ j, j < 16 → bit X j N = false) :=
  ⟨fun j hj => nb fun e => by have := h _ _ hN hj e; omega, fun j hj => nb fun e => by have := h _ _ hj hN e; omega⟩

theorem Sup.succ {X : Nat} (h : Sup N X) : Sup (N+1) X := fun i j hi hj e => by have := h i j hi hj e; omega
theorem Sup.add {X i : Nat} (h : Sup N X) (hN : N < 16) (hi : i < N) : Sup (N+1) (addM X i N) := by
  intro a b ha hb e
  rw [bit_addM (by omega) hN ha hb] at e
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  rcases e with (e | e) | e
  · have := h a b ha hb e; omega
  · omega
  · omega

theorem Inv.fresh (I : Inv N A B φ p) (sA : Sup N A) (sB : Sup N B) (hN : N < 16) {z} (o : Outside N φ z)
    (hz : ∀ v, p.A z v = false) : Inv (N+1) A B (SR.ext φ N z) p := by
  have a := sA.off hN; have b := sB.off hN
  have hz' : ∀ v, p.A v z = false := fun v => by rw [I.wf.sA]; exact hz v
  refine ⟨I.wf, by omega, ext_inj I o, ?_, ?_, ?_⟩
  · intro i j hi hj
    by_cases h1 : i = N
    · subst h1; rw [ext_eq, hz, a.1 j (by omega)]
    by_cases h2 : j = N
    · subst h2; rw [ext_eq, hz', a.2 i (by omega)]
    rw [ext_lt (by omega), ext_lt (by omega)]; exact I.ha _ _ (by omega) (by omega)
  · intro i j hi hj e
    have := sB i j (by omega) (by omega) e
    rw [ext_lt (by omega), ext_lt (by omega)]; exact I.hB _ _ (by omega) (by omega) e
  · intro y oy; exact I.out y (Outside.ext oy).1

theorem Inv.pend (I : Inv N A B φ p) (sA : Sup N A) (sB : Sup N B) (hN : N < 16) {z l i} (o : Outside N φ z)
    (hl : l < N) (hi : i < N) (h1 : ∀ v, p.A z v = true ↔ v = φ i) (h2 : p.B z (φ l) = true) :
    Inv (N+1) (addM A i N) (addM B l N) (SR.ext φ N z) p := by
  have a := sA.off hN; have b := sB.off hN
  have hz : ∀ j, j < N → p.A z (φ j) = (j == i) := by
    intro j hj; rw [Bool.eq_iff_iff, h1, beq_iff_eq]; exact ⟨I.inj _ _ hj hi, fun e => e ▸ rfl⟩
  have hzz := I.wf.iA z
  refine ⟨I.wf, by omega, ext_inj I o, ?_, ?_, ?_⟩
  · intro j k hj hk
    rw [bit_addM (by omega) hN (by omega) (by omega)]
    by_cases e1 : j = N
    · subst e1; rw [ext_eq, a.1 k (by omega)]
      by_cases e2 : k = j
      · subst e2; rw [ext_eq, hzz]; symm; simp; omega
      · rw [ext_lt (by omega), hz k (by omega)]
        have : (j == i) = false := by simp; omega
        simp [this]
    by_cases e2 : k = N
    · subst e2; rw [ext_eq, ext_lt (by omega), a.2 j (by omega), I.wf.sA, hz j (by omega)]
      have : (j == k) = false := by simp; omega
      simp [this]
    · rw [ext_lt (by omega), ext_lt (by omega), I.ha _ _ (by omega) (by omega)]
      have : (j == N) = false := by simp; omega
      have : (k == N) = false := by simp; omega
      simp [*]
  · intro j k hj hk e
    rw [bit_addM (by omega) hN (by omega) (by omega)] at e
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with (e | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · have := sB j k (by omega) (by omega) e
      rw [ext_lt (by omega), ext_lt (by omega)]; exact I.hB _ _ (by omega) (by omega) e
    · rw [ext_eq, ext_lt hl, I.wf.sB]; exact h2
    · rw [ext_eq, ext_lt hl]; exact h2
  · intro y oy; exact I.out y (Outside.ext oy).1
end

/-! ### the reasons -/
def HintSem (n : Nat) (φ : Nat → Nat) (q : Pos) : Hint → Prop
  | .W s t _ _ _ _ _ _ => s < n ∧ t < n ∧ φ s ≠ φ t ∧ q.A (φ s) (φ t) = false ∧ HasG (addE q.B (φ s) (φ t))
  | .D x y a b c => x < n ∧ J q.B (φ x) (φ y) (φ a) (φ b) ∧ φ c ≠ φ a ∧ φ c ≠ φ b ∧
      q.B (φ x) (φ c) = true ∧ q.B (φ y) (φ c) = true
  | .T x y a b => x < n ∧ J q.B (φ x) (φ y) (φ a) (φ b) ∧ Bnd 5 q ∧ ∀ x y, ¬ HH q.A x y

theorem noHH_iso {N A B φ q} (I : Inv N A B φ q) (h : ∀ x y, ¬ HH q.A x y) : ∀ z, Outside N φ z → ∀ v, q.A z v = false := by
  intro z o
  rcases I.out z o with e | ⟨x, y, _, _, e⟩
  · exact e
  · exact absurd e (h x y)

theorem hint_sem {n A B φ q} (I : Inv n A B φ q) {h : Hint} (hk : hintOK n A B h = true) : HintSem n φ q h := by
  have n16 := I.n16
  have ne : ∀ {i j}, i < n → j < n → i ≠ j → φ i ≠ φ j := fun hi hj h e => h (I.inj _ _ hi hj e)
  cases h with
  | W s t x y a b c d =>
    simp only [hintOK, small, differ, edgesIn, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true,
      Nat.blt_eq, bne_iff_ne, Bool.not_eq_true'] at hk
    obtain ⟨⟨hs, ht, hx, hy, ha, hb, hc, hd⟩, hst, hA, hdiff, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hk
    have tr : ∀ {i j}, i < n → j < n → bit (addM B s t) i j = true → addE q.B (φ s) (φ t) (φ i) (φ j) = true := by
      intro i j hi hj e
      rw [bit_addM (by omega) (by omega) (by omega) (by omega)] at e
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
      rcases e with (e | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact addE_mono (I.hB _ _ hi hj e)
      · exact addE_self _ _ _
      · rw [addE_comm]; exact addE_self _ _ _
    refine ⟨hs, ht, ne hs ht hst, by rw [I.ha _ _ hs ht]; exact hA, φ x, φ y, φ a, φ b, φ c, φ d, ?_,
      tr hx hy e1, tr hx ha e2, tr hy ha e3, tr hx hb e4, tr hy hb e5, tr hx hc e6, tr hy hc e7,
      tr hx hd e8, tr hy hd e9⟩
    obtain ⟨⟨d1, d2, d3, d4, d5⟩, ⟨d6, d7, d8, d9⟩, ⟨f1, f2, f3⟩, ⟨f4, f5⟩, f6⟩ := hdiff
    exact ⟨ne hx hy d1, ne hx ha d2, ne hx hb d3, ne hx hc d4, ne hx hd d5, ne hy ha d6, ne hy hb d7,
      ne hy hc d8, ne hy hd d9, ne ha hb f1, ne ha hc f2, ne ha hd f3, ne hb hc f4, ne hb hd f5, ne hc hd f6⟩
  | D x y a b c =>
    simp only [hintOK, small, differ, edgesIn, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true,
      Nat.blt_eq, bne_iff_ne] at hk
    obtain ⟨⟨hx, hy, ha, hb, hc⟩, dxy, ⟨⟨dab, dac⟩, dbc⟩, e1, e2, e3, e4, e5, e6, e7⟩ := hk
    exact ⟨hx, ⟨ne hx hy dxy, ne ha hb dab, I.hB _ _ hx hy e1, I.hB _ _ hx ha e2, I.hB _ _ hy ha e3,
      I.hB _ _ hx hb e4, I.hB _ _ hy hb e5⟩, ne hc ha (Ne.symm dac), ne hc hb (Ne.symm dbc),
      I.hB _ _ hx hc e6, I.hB _ _ hy hc e7⟩
  | T x y a b =>
    simp only [hintOK, small, differ, edgesIn, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true,
      Nat.blt_eq, bne_iff_ne] at hk
    obtain ⟨⟨hx, hy, ha, hb⟩, dxy, dab, ⟨e1, e2, e3, e4, e5⟩, hno, hp⟩ := hk
    have nh : ∀ x y, ¬ HH q.A x y := by
      intro x y h
      obtain ⟨l, i, hl, hi, _, _, e⟩ := I.hh h
      have := allLt_iff (allLt_iff hno l hl) i hi
      rw [e] at this; cases this
    exact ⟨hx, ⟨ne hx hy dxy, ne ha hb dab, I.hB _ _ hx hy e1, I.hB _ _ hx ha e2, I.hB _ _ hy ha e3,
      I.hB _ _ hx hb e4, I.hB _ _ hy hb e5⟩, I.bnd5 (noHH_iso I nh) hp, nh⟩

theorem leaf_sound {n N A B φ₀ φ q u v h} (hs : HintSem n φ₀ q h) (hnN : n ≤ N) (hag : ∀ i, i < n → φ i = φ₀ i)
    (I : Inv N A B φ q) (hu : u < N) (hv : v < N) (f : Free q (φ u) (φ v)) (nt : NoThreat q) (nG : ¬ HasG q.B)
    (hm : hintMove N (addM A u v) B u v h = true) :
    TS (play1 q (φ u) (φ v)) ∨ DS (play1 q (φ u) (φ v)) := by
  have I' := I.edge hu hv f
  cases h with
  | W s t x y a b c d =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    refine Or.inl (Or.inr (Or.inr (Or.inr ⟨I'.wf, φ₀ s, φ₀ t, ⟨h3, ?_, ?_⟩, h5⟩)))
    · rw [← hag s h1, ← hag t h2] at h4 ⊢
      rw [I'.ha _ _ (by omega) (by omega)]
      rw [I.ha _ _ (by omega) (by omega)] at h4
      have := I.n16
      rw [bit_addM (by omega) (by omega) (by omega) (by omega), h4]
      simp only [hintMove] at hm; revert hm
      simp only [Bool.false_or, beq_iff_eq]; grind
    · refine nb fun e => nG ?_
      have : addE q.B (φ₀ s) (φ₀ t) = q.B := by
        funext i j; simp only [play1] at e; have := I.wf.sB (φ₀ s) (φ₀ t); simp only [addE]; grind
      rwa [this] at h5
  | D x y a b c =>
    obtain ⟨h1, ⟨h2, h3, e1, e2, e3, e4, e5⟩, h4, h5, e6, e7⟩ := hs
    simp only [hintMove, Bool.and_eq_true] at hm
    have hc := allLt_iff hm.2
    refine Or.inr ⟨I'.wf, ?_, φ₀ x, φ₀ y, φ₀ a, φ₀ b, φ₀ c, h2, h3, h4.symm, h5.symm, e1, e2, e3, e4, e5, e6, e7, ?_⟩
    · refine Bnd.touch (r := 7) I.wf nt f ?_ ?_
      · intro k a b c d hd ho
        refine I'.nt_main hu ?_ hd ho
        intro w hw hne; have := hc w hw; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
        exact this.1.resolve_left hne
      · intro k a b c d hd ho
        refine I'.nt_main hv ?_ hd ho
        intro w hw hne; have := hc w hw; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
        exact this.2.resolve_left hne
    · rw [← hag x h1]; exact I'.codD (by omega) hm.1
  | T x y a b =>
    obtain ⟨h1, hJ, hb, nh⟩ := hs
    simp only [hintMove, Bool.and_eq_true] at hm
    have hc := allLt_iff hm.2
    have hO : ∀ z, Outside N φ z → ∀ w, (play1 q (φ u) (φ v)).A z w = false := by
      intro z o w
      simp only [play1]; rw [addE_off (o u hu).symm (o v hv).symm]; exact noHH_iso I nh z o w
    have b5 : Bnd 5 (play1 q (φ u) (φ v)) := by
      refine Bnd.touch I.wf hb f ?_ ?_
      · intro k a b c d hd ho
        refine I'.few_main hO hu ?_ hd ho
        intro w hw hne; have := hc w hw; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
        exact this.1.resolve_left hne
      · intro k a b c d hd ho
        refine I'.few_main hO hv ?_ hd ho
        intro w hw hne; have := hc w hw; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
        exact this.2.resolve_left hne
    refine Or.inl (Or.inl ⟨I'.wf, φ₀ x, φ₀ y, φ₀ a, φ₀ b, hJ, ?_, ?_⟩)
    · intro m k a b c d hd ho _ _; exact b5 _ _ _ _ _ _ hd ho
    · rw [← hag x h1]; exact I'.codT hO (by omega) hm.1

/-! ### the listed positions -/
section
variable (get : Nat → ND) (M : Nat)

def Node (p : Pos) : Prop := ∃ t, t < M ∧ ∃ φ, Inv (get t).k (get t).A (get t).B φ p

def nn (d : ND) : Nat := cond (Nat.beq d.j d.k) (d.k+1) d.k

/-- Player 1 to move, after Player 2's listed answer -/
def QI (d : ND) (φ : Nat → Nat) (q : Pos) : Prop := Inv (nn d) d.A (addM d.B d.i d.j) φ q

def Fan (p : Pos) : Prop := ∃ t, t < M ∧ ∃ φ q l i z, QI (get t) φ q ∧ ¬ HasG q.B ∧ l < nn (get t) ∧ i < nn (get t) ∧
  hb (get t).A l i = true ∧ Outside (nn (get t)) φ z ∧ (∀ v, q.A z v = false) ∧ Free q (φ i) z ∧
  p = play1 q (φ i) z

def SS (p : Pos) : Prop := TS p ∨ DS p ∨ Node get M p ∨ Fan get M p

variable {get M}

theorem embed_sound {N A B φ p d P R} (I : Inv N A B φ p) (h : embed N A B d P R = true) :
    ∃ ψ, Inv d.k d.A d.B ψ p := by
  simp only [embed, Bool.and_eq_true, nbeq] at h
  obtain ⟨hk, h1, h2⟩ := h
  have h1 : ∀ i, i < N → pim P i < N ∧ pim R i < N ∧ pim R (pim P i) = i ∧ pim P (pim R i) = i := by
    intro i hi; have := allLt_iff h1 i hi
    simpa only [Bool.and_eq_true, Nat.blt_eq, nbeq] using this
  have h2 : ∀ i j, i < N → j < N → bit d.A i j = bit A (pim P i) (pim P j) ∧
      (bit d.B i j = true → bit B (pim P i) (pim P j) = true) := by
    intro i j hi hj; have := allLt_iff (allLt_iff h2 i hi) j hj
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at this
    refine ⟨this.1, fun e => ?_⟩
    rcases this.2 with q | q
    · rw [e] at q; cases q
    · exact q
  refine ⟨fun i => φ (pim P i), ?_⟩
  rw [hk]
  refine ⟨I.wf, I.n16, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj e
    have := I.inj _ _ (h1 i hi).1 (h1 j hj).1 e
    rw [← (h1 i hi).2.2.1, ← (h1 j hj).2.2.1, this]
  · intro i j hi hj; rw [(h2 i j hi hj).1]; exact I.ha _ _ (h1 i hi).1 (h1 j hj).1
  · intro i j hi hj e; exact I.hB _ _ (h1 i hi).1 (h1 j hj).1 ((h2 i j hi hj).2 e)
  · intro z o; refine I.out z fun i hi e => o (pim R i) (h1 i hi).2.1 ?_
    show φ (pim P (pim R i)) = z
    rw [(h1 i hi).2.2.2]; exact e

theorem anyEx_sound {N A B φ p} (I : Inv N A B φ p) : ∀ l, anyEx get M N A B l = true → Node get M p := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    obtain ⟨t, P, R⟩ := a
    intro h
    simp only [anyEx, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · obtain ⟨ψ, hψ⟩ := embed_sound I h2; exact ⟨t, h1, ψ, hψ⟩
    · exact ih h

theorem ok_sound {d : ND} {n N A B φ₀ φ q u v} (hs : ∀ h ∈ d.hs, HintSem n φ₀ q h) (hnN : n ≤ N)
    (hag : ∀ i, i < n → φ i = φ₀ i) (I : Inv N A B φ q) (hu : u < N) (hv : v < N) (f : Free q (φ u) (φ v))
    (nt : NoThreat q) (nG : ¬ HasG q.B) (h : ok get M d N A B u v = true) : SS get M (play1 q (φ u) (φ v)) := by
  simp only [ok, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨h, h1, h2⟩ | h
  · rcases leaf_sound (hs h h1) hnN hag I hu hv f nt nG h2 with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl (anyEx_sound (I.edge hu hv f) _ h)))

theorem supp_sound {k X : Nat} (h : supp k X = true) : Sup k X := by
  simp only [supp, Bool.and_eq_true, Nat.blt_eq, Nat.one_shiftLeft] at h
  intro i j hi hj e
  have h1 := bit_lt h.1 e
  have hi' : i < k := by omega
  have := allLt_iff h.2 i hi'
  rw [Nat.blt_eq] at this
  exact ⟨hi', bit_lt this (by rw [row_bit hj]; exact e)⟩

theorem anyLt_iff {n f} (h : anyLt n f = true) : ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => cases h
  | succ n ih =>
    have h' : (f n || anyLt n f) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨n, by omega, h'⟩
    · obtain ⟨i, h1, h2⟩ := ih h'; exact ⟨i, by omega, h2⟩

/-- the check, unpacked -/
structure Ck (d : ND) : Prop where
  sA : Sup d.k d.A
  sB : Sup d.k d.B
  used : ∀ i, i < d.k → row d.A i ||| row d.B i ≠ 0
  n14 : nn d ≤ 14
  i : d.i < d.k
  j : d.j ≤ d.k
  ij : d.i ≠ d.j
  fr : bit d.A d.i d.j = false
  nt : pairs (nn d) (ntc (nn d) d.A (addM d.B d.i d.j)) = true
  hs : ∀ h ∈ d.hs, hintOK (nn d) d.A (addM d.B d.i d.j) h = true
  c0 : ∀ u v, v < nn d → u < v → bit d.A u v = true ∨ bit (addM d.B d.i d.j) u v = true ∨
    ok get M d (nn d) d.A (addM d.B d.i d.j) u v = true
  c1 : ∀ u, u < nn d → (∃ l, l < nn d ∧ hb d.A l u = true) ∨
    ok get M d (nn d+1) d.A (addM d.B d.i d.j) u (nn d) = true
  c2 : ok get M d (nn d+2) d.A (addM d.B d.i d.j) (nn d) (nn d+1) = true
  c3 : ∀ l i, l < nn d → i < nn d → hb d.A l i = true → ∀ u, u < nn d → u = l ∨ u = i ∨
    ok get M d (nn d+1) (addM d.A i (nn d)) (addM (addM d.B d.i d.j) l (nn d)) u (nn d) = true
  c4 : ∀ l i, l < nn d → i < nn d → hb d.A l i = true →
    ok get M d (nn d+2) (addM d.A i (nn d)) (addM (addM d.B d.i d.j) l (nn d)) (nn d) (nn d+1) = true
  c5 : ∀ l i, l < nn d → i < nn d → hb d.A l i = true → ∀ l' i', l' < nn d → i' < nn d → hb d.A l' i' = true →
    ok get M d (nn d+2) (addM (addM d.A i (nn d)) i' (nn d+1))
      (addM (addM (addM d.B d.i d.j) l (nn d)) l' (nn d+1)) (nn d) (nn d+1) = true

theorem check_sound {d : ND} (h : checkNode get M d = true) : Ck (get := get) (M := M) d := by
  unfold checkNode at h
  change (_ && _) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have im : ∀ {a b : Bool}, (!a || b) = true → a = true → b = true := by
    intro a b; cases a <;> cases b <;> simp
  have K : ∀ l i, l < nn d → i < nn d → hb d.A l i = true → _ := fun l i hl hi e =>
    im (allLt_iff (allLt_iff h14 l hl) i hi) e
  simp only [Bool.and_eq_true] at K
  refine ⟨supp_sound h1, supp_sound h2, fun i hi => bne_iff_ne.1 (allLt_iff h3 i hi), Nat.le_of_ble_eq_true h4,
    nblt.1 h5, Nat.le_of_ble_eq_true h6, bne_iff_ne.1 h7, by simpa using h8, h9,
    fun h hh => List.all_eq_true.1 h10 h hh, ?_, ?_, h13, ?_, fun l i hl hi e => (K l i hl hi e).2.1, ?_⟩
  · intro u v hv hu; have := pairs_iff h11 hv hu
    rw [Bool.or_eq_true, Bool.or_eq_true] at this; exact this
  · intro u hu; have := allLt_iff h12 u hu
    rw [Bool.or_eq_true] at this
    exact this.imp anyLt_iff id
  · intro l i hl hi e u hu
    have := allLt_iff (K l i hl hi e).1 u hu
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at this; exact this
  · intro l i hl hi e l' i' hl' hi' e'
    exact im (allLt_iff (allLt_iff (K l i hl hi e).2.2 l' hl') i' hi') e'

theorem nn_sup {d : ND} (c : Ck (get := get) (M := M) d) : Sup (nn d) d.A ∧ Sup (nn d) (addM d.B d.i d.j) ∧ d.k ≤ nn d ∧ d.j < nn d ∧ d.i < nn d := by
  have hi := c.i; have hj := c.j; have n14 := c.n14
  have e : nn d = if d.j = d.k then d.k+1 else d.k := by
    unfold nn; cases q : Nat.beq d.j d.k with
    | true => rw [nbeq] at q; simp [q]
    | false => have : d.j ≠ d.k := fun e => by rw [e, Nat.beq_refl] at q; cases q
               simp [this]
  have hk : d.k ≤ nn d := by rw [e]; split <;> omega
  have hjn : d.j < nn d := by rw [e]; split <;> omega
  refine ⟨fun i j a b h => ?_, fun i j a b h => ?_, hk, hjn, by omega⟩
  · have := c.sA i j a b h; omega
  · rw [bit_addM (by omega) (by omega) a b] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · have := c.sB i j a b h; omega
    · omega
    · omega

theorem play1_comm (q : Pos) (s t) : play1 q s t = play1 q t s := by simp only [play1]; rw [addE_comm]

/-- after Player 2's listed answer every Player 1 move is met -/
theorem Q_step {t φ q} (ht : t < M) (c : Ck (get := get) (M := M) (get t)) (I : QI (get t) φ q) (nG : ¬ HasG q.B)
    {s r} (f : Free q s r) : ¬ HasG (addE q.A s r) ∧ SS get M (play1 q s r) := by
  obtain ⟨sA, sB, -, -, -⟩ := nn_sup c
  have n14 := c.n14
  have nt := Inv.noThreat I c.nt
  have hs : ∀ h ∈ (get t).hs, HintSem (nn (get t)) φ q h := fun h hh => hint_sem I (c.hs h hh)
  refine ⟨nt.safe I.wf f, ?_⟩
  -- one end present, the other outside
  have mixed : ∀ {s r}, Free q s r → (∃ i, i < nn (get t) ∧ φ i = s) → Outside (nn (get t)) φ r → SS get M (play1 q s r) := by
    intro s r f ⟨u, hu, e⟩ o
    subst e
    rcases I.out r o with z | ⟨x, y, h1, h2, h3⟩
    · rcases c.c1 u hu with ⟨l, hl, e⟩ | h
      · exact Or.inr (Or.inr (Or.inr ⟨t, ht, φ, q, l, u, r, I, nG, hl, hu, e, o, z, f, rfl⟩))
      · have J := Inv.fresh I sA sB (by omega) o z
        have := ok_sound (u := u) (v := nn (get t)) hs (by omega) (fun i hi => ext_lt hi) J (by omega) (by omega)
          (by rw [ext_lt hu, ext_eq]; exact f) nt nG h
        rwa [ext_lt hu, ext_eq] at this
    · obtain ⟨l, i, hl, hi, rfl, rfl, e⟩ := I.hh h3
      have J := Inv.pend I sA sB (by omega) o hl hi h1 h2
      rcases c.c3 l i hl hi e u hu with rfl | rfl | h
      · have := f.2.2; rw [I.wf.sB, h2] at this; cases this
      · have := f.2.1; rw [I.wf.sA, (h1 _).2 rfl] at this; cases this
      · have := ok_sound (u := u) (v := nn (get t)) hs (by omega) (fun i hi => ext_lt hi) J (by omega) (by omega)
          (by rw [ext_lt hu, ext_eq]; exact f) nt nG h
        rwa [ext_lt hu, ext_eq] at this
  -- both outside: absorb `s`, then `r`
  have fin : ∀ {A B : Nat} {s r}, Free q s r → Inv (nn (get t)+2) A B (ext (ext φ (nn (get t)) s) (nn (get t)+1) r) q →
      ok get M (get t) (nn (get t)+2) A B (nn (get t)) (nn (get t)+1) = true → SS get M (play1 q s r) := by
    intro A B s r f J h
    have := ok_sound (u := nn (get t)) (v := nn (get t)+1) hs (by omega)
      (fun i hi => by rw [ext_lt (by omega), ext_lt hi]) J (by omega) (by omega)
      (by rw [ext_lt (by omega), ext_eq, ext_eq]; exact f) nt nG h
    rwa [ext_lt (by omega), ext_eq, ext_eq] at this
  have oe : ∀ {s r}, s ≠ r → Outside (nn (get t)) φ r → Outside (nn (get t)+1) (ext φ (nn (get t)) s) r := by
    intro s r hne o i hi
    by_cases e : i = nn (get t)
    · subst e; rw [ext_eq]; exact hne
    · rw [ext_lt (by omega)]; exact o i (by omega)
  have pf : ∀ {s r}, Free q s r → Outside (nn (get t)) φ s → Outside (nn (get t)) φ r → Pend q s →
      (∀ v, q.A r v = false) → SS get M (play1 q s r) := by
    intro s r f o1 o2 ⟨x, y, h1, h2, h3⟩ z
    obtain ⟨l, i, hl, hi, rfl, rfl, e⟩ := I.hh h3
    have J := Inv.pend I sA sB (by omega) o1 hl hi h1 h2
    exact fin f (J.fresh (sA.add (by omega) hi) (sB.add (by omega) hl) (by omega) (oe f.1 o2) z) (c.c4 l i hl hi e)
  rcases in_or (N := nn (get t)) (φ := φ) s with a | a <;> rcases in_or (N := nn (get t)) (φ := φ) r with b | b
  · obtain ⟨u, hu, rfl⟩ := a; obtain ⟨v, hv, rfl⟩ := b
    have key : ∀ {u v}, u < v → v < nn (get t) → Free q (φ u) (φ v) → SS get M (play1 q (φ u) (φ v)) := by
      intro u v huv hv f
      rcases c.c0 u v hv huv with h | h | h
      · rw [← I.ha _ _ (by omega) hv, f.2.1] at h; cases h
      · have := I.hB _ _ (by omega) hv h; rw [f.2.2] at this; cases this
      · exact ok_sound hs (Nat.le_refl _) (fun _ _ => rfl) I (by omega) hv f nt nG h
    rcases Nat.lt_trichotomy u v with h | h | h
    · exact key h hv f
    · subst h; exact absurd rfl f.1
    · rw [play1_comm]; exact key h hu (f.symm I.wf)
  · exact mixed f a b
  · rw [play1_comm]; exact mixed (f.symm I.wf) b a
  · rcases I.out s a with z1 | z1 <;> rcases I.out r b with z2 | z2
    · exact fin f ((Inv.fresh I sA sB (by omega) a z1).fresh sA.succ sB.succ (by omega) (oe f.1 b) z2) c.c2
    · rw [play1_comm]; exact pf (f.symm I.wf) b a z2 z1
    · exact pf f a b z1 z2
    · obtain ⟨x, y, h1, h2, h3⟩ := z1
      obtain ⟨l, i, hl, hi, rfl, rfl, e⟩ := I.hh h3
      obtain ⟨x', y', h1', h2', h3'⟩ := z2
      obtain ⟨l', i', hl', hi', rfl, rfl, e'⟩ := I.hh h3'
      have J := Inv.pend I sA sB (by omega) a hl hi h1 h2
      refine fin f (J.pend (sA.add (by omega) hi) (sB.add (by omega) hl) (by omega) (oe f.1 b)
        (l := l') (i := i') (by omega) (by omega) ?_ ?_) (c.c5 l i hl hi e l' i' hl' hi' e')
      · rw [ext_lt hi']; exact h1'
      · rw [ext_lt hl']; exact h2'

theorem good_of {t φ p s r} (ht : t < M) (c : Ck (get := get) (M := M) (get t)) (f : Free p s r)
    (I : QI (get t) φ (play2 p s r)) : Good (SS get M) p s r := by
  refine ⟨f, ?_⟩
  by_cases h : HasG (addE p.B s r)
  · exact Or.inl h
  · exact Or.inr fun u v g => Q_step ht c I h g

theorem Node_step (hck : ∀ t, t < M → checkNode get M (get t) = true) {p z} (h : Node get M p) (hz : iso1 p z) :
    ∃ s r, Used p z s ∧ Used p z r ∧ Good (SS get M) p s r := by
  obtain ⟨t, ht, φ, I⟩ := h
  have c := check_sound (hck t ht)
  obtain ⟨sA, sB, hk, hj, hi⟩ := nn_sup c
  have n14 := c.n14
  have hcj := c.j; have hci := c.i
  have used : ∀ i, i < (get t).k → Used p z (φ i) := by
    intro i hi
    obtain ⟨b, hb⟩ := low (row (get t).A i ||| row (get t).B i)
    have hb := (hb (c.used i hi)).1
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with e | e
    · have h16 := row_lt e; rw [row_bit h16] at e
      have := c.sA _ _ (by omega) h16 e
      exact Or.inr ⟨φ b, Or.inl (by rw [I.ha _ _ hi this.2]; exact e)⟩
    · have h16 := row_lt e; rw [row_bit h16] at e
      have := c.sB _ _ (by omega) h16 e
      exact Or.inr ⟨φ b, Or.inr (I.hB _ _ hi this.2 e)⟩
  have hzA : ∀ v, p.A v z = false := fun v => by rw [I.wf.sA]; exact (hz v).1
  have hzB : ∀ v, p.B v z = false := fun v => by rw [I.wf.sB]; exact (hz v).2
  have oz : Outside (get t).k φ z := by
    intro i hi e
    rcases used i hi with h | ⟨w, h | h⟩
    · obtain ⟨b, hb⟩ := low (row (get t).A i ||| row (get t).B i)
      have hb := (hb (c.used i hi)).1
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with e' | e'
      · have h16 := row_lt e'; rw [row_bit h16] at e'
        have := c.sA _ _ (by omega) h16 e'
        rw [← I.ha _ _ hi this.2, e, (hz _).1] at e'; cases e'
      · have h16 := row_lt e'; rw [row_bit h16] at e'
        have := c.sB _ _ (by omega) h16 e'
        have := I.hB _ _ hi this.2 e'
        rw [e, (hz _).2] at this; cases this
    · rw [e, (hz _).1] at h; cases h
    · rw [e, (hz _).2] at h; cases h
  -- once Player 2 owns the listed edge, the picture is right
  have mk : ∀ {ψ q}, Inv (nn (get t)) (get t).A (get t).B ψ q → q.B (ψ (get t).i) (ψ (get t).j) = true → QI (get t) ψ q := by
    intro ψ q J e
    refine ⟨J.wf, J.n16, J.inj, J.ha, ?_, J.out⟩
    intro a b ha hb h
    rw [bit_addM (by omega) (by omega) (by omega) (by omega)] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact J.hB _ _ ha hb h
    · exact e
    · rw [J.wf.sB]; exact e
  by_cases hjk : (get t).j = (get t).k
  · have en : nn (get t) = (get t).k + 1 := by unfold nn; rw [hjk, Nat.beq_refl]; rfl
    have f : Free p (φ (get t).i) z := ⟨oz _ hci, hzA _, hzB _⟩
    have J : Inv (nn (get t)) (get t).A (get t).B (ext φ (get t).k z) p := by
      rw [en]; exact I.fresh c.sA c.sB (by omega) oz (fun v => (hz v).1)
    refine ⟨φ (get t).i, z, used _ hci, Or.inl rfl, good_of ht c f (mk (J.p2 f) ?_)⟩
    rw [hjk, ext_eq, ext_lt hci]; exact addE_self _ _ _
  · have en : nn (get t) = (get t).k := by
      unfold nn
      have : Nat.beq (get t).j (get t).k = false := nb (by rw [nbeq]; exact hjk)
      rw [this]; rfl
    have hjl : (get t).j < (get t).k := by omega
    have J : Inv (nn (get t)) (get t).A (get t).B φ p := by rw [en]; exact I
    cases e : p.B (φ (get t).i) (φ (get t).j) with
    | false =>
      have f : Free p (φ (get t).i) (φ (get t).j) :=
        ⟨fun h => c.ij (I.inj _ _ hci hjl h), by rw [I.ha _ _ hci hjl]; exact c.fr, e⟩
      exact ⟨_, _, used _ hci, used _ hjl, good_of ht c f (mk (J.p2 f) (addE_self _ _ _))⟩
    | true =>
      have f : Free p (φ (get t).i) z := ⟨oz _ hci, hzA _, hzB _⟩
      exact ⟨_, z, used _ hci, Or.inl rfl, good_of ht c f (mk (J.p2 f) (addE_mono e))⟩

theorem Fan_step (hck : ∀ t, t < M → checkNode get M (get t) = true) {p z'} (h : Fan get M p) (hz : iso1 p z') :
    ∃ s r, Used p z' s ∧ Used p z' r ∧ Good (SS get M) p s r := by
  obtain ⟨t, ht, φ, q, l, i, z, I, nG, hl, hi, hli, o, zi, f, rfl⟩ := h
  have c := check_sound (hck t ht)
  obtain ⟨sA, sB, hk, hj, -⟩ := nn_sup c
  have w := I.wf.p1 f
  have hh := Inv.of_hb I sA hl hi hli
  have hne : φ l ≠ φ i := by intro e; have := hh.1; rw [e, I.wf.iA] at this; cases this
  -- the picture after the leaf is answered
  have key : ∀ {s r}, Free (play1 q (φ i) z) s r → addE q.B s r z (φ l) = true → QI (get t) φ (play2 (play1 q (φ i) z) s r) := by
    intro s r g e
    refine ⟨w.p2 g, I.n16, I.inj, ?_, fun a b ha hb h => addE_mono (I.hB _ _ ha hb h), ?_⟩
    · intro a b ha hb
      rw [← I.ha _ _ ha hb]; exact addE_ne (o a ha) (o b hb)
    · intro y oy
      by_cases hy : y = z
      · subst hy
        refine Or.inr ⟨φ l, φ i, ?_, e, hh.mono⟩
        intro v; simp only [play2, play1, addE, zi]
        have := f.1; grind
      · have r : ∀ v, addE q.A (φ i) z y v = q.A y v := fun v => addE_off (oy i hi).symm hy
        rcases I.out y oy with h | ⟨a, b, h1, h2, h3⟩
        · exact Or.inl fun v => by simp only [play2, play1, r, h]
        · exact Or.inr ⟨a, b, by simpa only [play2, play1, r] using h1, addE_mono h2, h3.mono⟩
  have ul : Used (play1 q (φ i) z) z' (φ l) := Or.inr ⟨φ i, Or.inl (addE_mono hh.1)⟩
  have uz : Used (play1 q (φ i) z) z' z := Or.inr ⟨φ i, Or.inl (by simp only [play1]; rw [addE_comm]; exact addE_self _ _ _)⟩
  cases e : q.B (φ l) z with
  | false =>
    have g : Free (play1 q (φ i) z) (φ l) z := by
      refine ⟨o l hl, ?_, e⟩
      have : q.A (φ l) z = false := by rw [I.wf.sA]; exact zi _
      simp only [play1, addE, this]; have := o l hl; grind
    exact ⟨_, _, ul, uz, good_of ht c g (key g (by rw [addE_comm]; exact addE_self _ _ _))⟩
  | true =>
    have g : Free (play1 q (φ i) z) (φ l) z' := by
      refine ⟨?_, by rw [w.sA]; exact (hz _).1, by rw [w.sB]; exact (hz _).2⟩
      intro h; have := (hz (φ i)).1; rw [← h] at this; simp only [play1] at this
      rw [addE_mono hh.1] at this; cases this
    exact ⟨_, _, ul, Or.inl rfl, good_of ht c g (key g (addE_mono (by rw [I.wf.sB]; exact e)))⟩

theorem Good.mono {S S' : Pos → Prop} (h : ∀ p, S p → S' p) {p s t} (g : Good S p s t) : Good S' p s t :=
  ⟨g.1, g.2.imp id fun k u v f => ⟨(k u v f).1, h _ (k u v f).2⟩⟩

end
end SR
