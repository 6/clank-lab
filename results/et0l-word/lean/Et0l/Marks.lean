import Et0l.Wide

/-! # Edges with exactly one marked slot -/

namespace Et0l

theorem Segs.disj {S : Type*} : ∀ {r r' : ℕ} {L : List (S × ℕ × ℕ)}, Segs r L r' →
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y → x.2.2 ≤ y.2.1 ∨ y.2.2 ≤ x.2.1
  | _, _, [], _, x, hx, _, _, _ => by simp at hx
  | _, _, (_, _, _) :: _, ⟨_, _, h3⟩, x, hx, y, hy, hne => by
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (h3.mem y hy').1
      · exact Or.inr (h3.mem x hx').1
      · exact h3.disj x hx' y hy' hne

variable {A V G : Type*} [Group G] {φ : A → G} {H P : ℕ} {F : Families φ H P (rk H)}
  {n : ℕ} {x : Port → Fin (n ^ P)}

/-- a segment of a layer -/
abbrev Seg (A V : Type*) := (A ⊕ V) × ℕ × ℕ

section Fac
variable (τ : Tour F n x)

/-- wide segments -/
abbrev WS (y : Seg A V) : Prop := τ.Wide y.2.1 y.2.2

open Classical in
/-- the gaps between the wide segments, and the symbols of the wide segments -/
noncomputable def fac (e : ℕ) : ℕ → List (Seg A V) → List ((ℕ × ℕ) ⊕ (A ⊕ V))
  | u, [] => [Sum.inl (u, e)]
  | u, y :: L => if WS τ y then Sum.inl (u, y.2.1) :: Sum.inr y.1 :: fac e y.2.2 L else fac e u L

/-- the value of a list of gaps and symbols -/
def pv (h : A ⊕ V → G) (l : List ((ℕ × ℕ) ⊕ (A ⊕ V))) : G :=
  (l.map (Sum.elim (fun a => (τ.PT a.1)⁻¹ * τ.PT a.2) h)).prod

variable {τ}

open Classical in
theorem fac_val (h : A ⊕ V → G) {e : ℕ} : ∀ {L : List (Seg A V)} {u r : ℕ}, Segs r L e →
    pv τ h (fac τ e u L) = (τ.PT u)⁻¹ * τ.PT r *
      (L.map fun y => if WS τ y then h y.1 else (τ.PT y.2.1)⁻¹ * τ.PT y.2.2).prod
  | [], u, r, hs => by simp only [Segs] at hs; subst hs; simp [pv, fac]
  | (c, s, s') :: L, u, r, ⟨h1, _, h3⟩ => by
      subst h1
      by_cases hw : WS τ (c, s, s')
      · have ih := fac_val h (u := s') h3
        unfold pv at ih
        simp only [fac, hw, ite_true, pv, List.map_cons, Sum.elim_inl, Sum.elim_inr,
          List.prod_cons, ih]
        group
      · have ih := fac_val h (u := u) h3
        simp only [fac, hw, ite_false, ih, List.map_cons, List.prod_cons]
        group

open Classical in
theorem fac_length {e : ℕ} : ∀ {L : List (Seg A V)} {u : ℕ},
    (fac τ e u L).length = 2 * (L.filter fun y => WS τ y).length + 1
  | [], u => by simp [fac]
  | y :: L, u => by
      by_cases hw : WS τ y
      · simp [fac, hw, fac_length (L := L)]; omega
      · simp [fac, hw, fac_length (L := L)]

/-- what is needed of a gap -/
structure Gap (τ : Tour F n x) (L : List (Seg A V)) (u e a b : ℕ) : Prop where
  le : a ≤ b
  ge : u ≤ a
  left : a = u ∨ ∃ y ∈ L, WS τ y ∧ a = y.2.2
  right : b = e ∨ ∃ y ∈ L, WS τ y ∧ b = y.2.1
  apart : ∀ y ∈ L, WS τ y → b ≤ y.2.1 ∨ y.2.2 ≤ a

theorem fac_gap {e : ℕ} : ∀ {L : List (Seg A V)} {u r : ℕ}, Segs r L e → u ≤ r → ∀ a b,
    Sum.inl (a, b) ∈ fac τ e u L → Gap τ L u e a b
  | [], u, r, hs, hu, a, b, h => by
      simp only [Segs] at hs; subst hs
      simp only [fac, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hu, le_rfl, Or.inl rfl, Or.inl rfl, by simp⟩
  | (c, s, s') :: L, u, r, ⟨h1, h2, h3⟩, hu, a, b, h => by
      subst h1
      by_cases hw : WS τ (c, s, s')
      · simp only [fac, hw, ite_true, List.mem_cons, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
          false_or] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · refine ⟨hu, le_rfl, Or.inl rfl, Or.inr ⟨_, List.mem_cons_self, hw, rfl⟩, ?_⟩
          intro y hy _
          rcases List.mem_cons.1 hy with rfl | hy
          · exact Or.inl le_rfl
          · exact Or.inl (h2.trans (h3.mem y hy).1)
        · have g := fac_gap h3 le_rfl a b h
          refine ⟨g.le, hu.trans (h2.trans g.ge), ?_, ?_, ?_⟩
          · rcases g.left with rfl | ⟨y, hy, hy'⟩
            · exact Or.inr ⟨_, List.mem_cons_self, hw, rfl⟩
            · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
          · exact g.right.imp id fun ⟨y, hy, hy'⟩ => ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
          · intro y hy hy'
            rcases List.mem_cons.1 hy with rfl | hy
            · exact Or.inr g.ge
            · exact g.apart y hy hy'
      · simp only [fac, hw, ite_false] at h
        have g := fac_gap h3 (hu.trans h2) a b h
        refine ⟨g.le, g.ge, g.left.imp id fun ⟨y, hy, hy'⟩ => ⟨y, List.mem_cons_of_mem _ hy, hy'⟩,
          g.right.imp id fun ⟨y, hy, hy'⟩ => ⟨y, List.mem_cons_of_mem _ hy, hy'⟩, ?_⟩
        intro y hy hy'
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hy' hw
        · exact g.apart y hy hy'

/-- A letter outside the wide segments lies in exactly one gap. -/
theorem fac_split {e p : ℕ} : ∀ {L : List (Seg A V)} {u r : ℕ}, Segs r L e → u ≤ r → u ≤ p → p < e →
    (∀ y ∈ L, WS τ y → p < y.2.1 ∨ y.2.2 ≤ p) → ∃ pre post a b,
      fac τ e u L = pre ++ Sum.inl (a, b) :: post ∧ a ≤ p ∧ p < b ∧
      (∀ a' b', Sum.inl (a', b') ∈ pre ∨ Sum.inl (a', b') ∈ post → ¬ (a' ≤ p ∧ p < b'))
  | [], u, r, hs, hu, hp, hp', _ => ⟨[], [], u, e, rfl, hp, hp', by simp⟩
  | (c, s, s') :: L, u, r, ⟨h1, h2, h3⟩, hu, hp, hp', h => by
      subst h1
      by_cases hw : WS τ (c, s, s')
      · by_cases hps : p < s
        · refine ⟨[], Sum.inr c :: fac τ e s' L, u, s, by simp [fac, hw], hp, hps, ?_⟩
          intro a' b' h4
          simp only [List.not_mem_nil, List.mem_cons, reduceCtorEq, false_or] at h4
          have := (fac_gap h3 le_rfl a' b' h4).ge
          omega
        · have h5 : s' ≤ p := (h _ List.mem_cons_self hw).resolve_left hps
          obtain ⟨pre, post, a, b, h6, h7, h8, h9⟩ := fac_split h3 le_rfl h5 hp'
            fun y hy => h y (List.mem_cons_of_mem _ hy)
          refine ⟨Sum.inl (u, s) :: Sum.inr c :: pre, post, a, b, by simp [fac, hw, h6], h7, h8, ?_⟩
          intro a' b' h10
          simp only [List.mem_cons, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or] at h10
          rcases h10 with (⟨rfl, rfl⟩ | h10) | h10
          · omega
          · exact h9 a' b' (Or.inl h10)
          · exact h9 a' b' (Or.inr h10)
      · obtain ⟨pre, post, a, b, h6, h7⟩ := fac_split h3 (hu.trans h2) hp hp'
          fun y hy => h y (List.mem_cons_of_mem _ hy)
        exact ⟨pre, post, a, b, by simp [fac, hw, h6], h7⟩

end Fac

section Single
variable {τ : Tour F n x} {t₀ : ℕ}

/-- the slots lying strictly inside a wide segment -/
def Marked (τ : Tour F n x) (L : List (Seg A V)) (s : ℕ) : Prop :=
  ∃ y ∈ L, WS τ y ∧ τ.so y.2.1 < s ∧ s < τ.so (y.2.2 - 1)

/-- A described point off the edge `f`, with its side of `f`. -/
def Off (τ : Tour F n x) (f : Vtx) (a k : ℕ) : Prop :=
  ∃ d : Dsc φ H n (2 * F.R (lmax H)), d.1.1.1 ≠ f ∧ F.pnt x d = τ.PT a ∧
    (f <:+ d.vtx ↔ f <:+ cor τ.o H k)

theorem off_start (hτ : τ.Good t₀) {f : Vtx} {r : ℕ} (hr : r < τ.word.length)
    (h : (dt τ.o H (τ.so r)).1 ≠ f) : Off τ f r (τ.so r) := by
  obtain ⟨s, m, hm, b, hb, e⟩ := Tour.desc_start hτ hr
  have E := dt_edge (τ.so_lt hr)
  have hb' := hb.trans (R_edge E)
  obtain ⟨d, h1, h2⟩ := exists_dsc (F := F) (x := x) (ρ := 2 * F.R (lmax H)) (p := (_, s)) E hm
    (b := b) (by omega)
  refine ⟨d, by rw [h1]; exact h, h2.trans e.symm, ?_⟩
  unfold Dsc.vtx; rw [h1]; exact (port_side (τ.so_lt hr) h s).1

theorem off_stop (hτ : τ.Good t₀) {f : Vtx} {r : ℕ} (h0 : 0 < r) (hr : r ≤ τ.word.length)
    (h : (dt τ.o H (τ.so (r - 1))).1 ≠ f) : Off τ f r (τ.so (r - 1)) := by
  obtain ⟨s, m, hm, b, hb, e⟩ := Tour.desc_stop hτ h0 hr
  have hl : τ.so (r - 1) < nn τ.o H := τ.so_lt (by omega)
  have E := dt_edge hl
  have hb' := hb.trans (R_edge E)
  obtain ⟨d, h1, h2⟩ := exists_dsc (F := F) (x := x) (ρ := 2 * F.R (lmax H)) (p := (_, s)) E hm
    (b := b) (by omega)
  refine ⟨d, by rw [h1]; exact h, h2.trans e.symm, ?_⟩
  unfold Dsc.vtx; rw [h1]; exact (port_side hl h s).1

theorem off_zero (hφ : IsSymmGen φ) (hτ : τ.Good t₀) {f : Vtx} (hN : 0 < nn τ.o H) :
    Off τ f 0 0 := by
  have hH : 1 ≤ H := by
    have := dt_edge hN
    have h1 := List.length_pos_iff.2 this.1
    have := this.2; omega
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, [b₀] ≠ f := by
    by_cases h : [true] = f
    · exact ⟨false, fun h' => by rw [← h] at h'; simp at h'⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hb, e⟩ := hτ.start 0 hN
  have hsrc : (τ.dart 0).src = [] := (dt_src hN).trans cor_zero
  rw [hsrc] at hb e
  have E : IsEdge H [b₀] := ⟨by simp, by simpa using hH⟩
  have ha := (F.a_le ([b₀], false) E).trans (F.R_mono (rk_le (v := []) (by simp)))
  have hb' := hb.trans (F.R_mono (rk_le (v := []) (by simp)))
  have hw := wlen_mul hφ (F.a ([b₀], false))⁻¹ b
  rw [wlen_inv hφ] at hw
  obtain ⟨d, h1, h2⟩ := exists_dsc (F := F) (x := x) (ρ := 2 * F.R (lmax H)) (p := ([b₀], false)) E
    (Nat.zero_le n) (b := (F.a ([b₀], false))⁻¹ * b) (by omega)
  refine ⟨d, by rw [h1]; exact hb₀, ?_, ?_⟩
  · rw [h2]
    unfold Families.half Tour.PT
    rw [F.U_zero, e]; simp [Port.vtx, eval, Families.origin]
  · unfold Dsc.vtx; rw [h1, cor_zero]; simp [Port.vtx]

theorem off_last (hφ : IsSymmGen φ) (hτ : τ.Good t₀) {f : Vtx} (hN : 0 < nn τ.o H) :
    Off τ f τ.word.length (nn τ.o H) := by
  obtain ⟨d, h1, h2, h3⟩ := off_zero hφ hτ (f := f) hN
  refine ⟨d, h1, h2.trans τ.PT_last.symm, h3.trans ?_⟩
  rw [cor_zero, cor_last le_rfl]

/-- An edge has two slots. -/
theorem two_slots {o : Vtx → Bool} {s s' s'' : ℕ} (h : s < nn o H) (h' : s' < nn o H)
    (h'' : s'' < nn o H) (e : (dt o H s).1 = (dt o H s').1) (e' : (dt o H s'').1 = (dt o H s').1)
    (hne : s ≠ s') : s'' = s ∨ s'' = s' := by
  have key : ∀ {a b : ℕ}, a < nn o H → b < nn o H → (dt o H a).1 = (dt o H b).1 → a ≠ b →
      (dt o H a).2 ≠ (dt o H b).2 := fun ha hb h1 h2 h3 => h2 (dt_inj ha hb (Prod.ext h1 h3))
  by_contra hno
  rw [not_or] at hno
  have a1 := key h h' e hne
  have a2 := key h'' h' e' hno.2
  have a3 := key h'' h (e'.trans e.symm) hno.1
  revert a1 a2 a3
  cases (dt o H s).2 <;> cases (dt o H s').2 <;> cases (dt o H s'').2 <;> simp

/-- replace positions by descriptions -/
theorem exists_factors {p : Port} (h : A ⊕ V → G) : ∀ l : List ((ℕ × ℕ) ⊕ (A ⊕ V)),
    (∀ a b, Sum.inl (a, b) ∈ l → ∃ d d' : Dsc φ H n (2 * F.R (lmax H)), NS p d d' ∧
      F.disp x d d' = (τ.PT a)⁻¹ * τ.PT b) →
    ∃ l' : List (Factor V φ H n (2 * F.R (lmax H))), l'.length = l.length ∧ Free p l' ∧
      pval F x h l' = pv τ h l
  | [], _ => ⟨[], rfl, by simp [Free], rfl⟩
  | f :: l, hl => by
      obtain ⟨l', h1, h2, h3⟩ := exists_factors h l fun a b hab => hl a b (List.mem_cons_of_mem _ hab)
      unfold pval at h3
      rcases f with ⟨a, b⟩ | c
      · obtain ⟨d, d', h4, h5⟩ := hl a b List.mem_cons_self
        refine ⟨Sum.inl (d, d') :: l', by simp [h1], ?_, by simp [pval, pv, h5] at h3 ⊢; rw [h3]⟩
        intro e he
        rcases List.mem_cons.1 he with he | he
        · rw [Sum.inl.injEq] at he; subst he; exact h4
        · exact h2 e he
      · refine ⟨Sum.inr c :: l', by simp [h1], ?_, by simp [pval, pv] at h3 ⊢; rw [h3]⟩
        intro e he
        rcases List.mem_cons.1 he with he | he
        · simp at he
        · exact h2 e he

variable {Γ : System A V} {ts : List (Finset ((A ⊕ V) × List (A ⊕ V)))} {L : List (Seg A V)}

/-- The unmarked slot of an edge with one marked slot is an end slot of a wide segment or of a
chosen witness. -/
theorem no_single (hφ : IsSymmGen φ) (hτ : τ.Good t₀) (hΓ : Γ.language = wordProblem φ)
    (hL : Layer Γ τ.word ts L) {K : ℕ} (hno : NoEq Γ F x K)
    (hK : ∀ u, (fac τ τ.word.length u L).length ≤ K)
    (wt : A ⊕ V → Seg A V)
    (hwt : ∀ c, (∃ y ∈ L, y.1 = c ∧ ¬ WS τ y ∧ y.2.1 < y.2.2) →
      wt c ∈ L ∧ (wt c).1 = c ∧ ¬ WS τ (wt c) ∧ (wt c).2.1 < (wt c).2.2)
    {t t' : ℕ} (ht : t < nn τ.o H) (ht' : t' < nn τ.o H) (he : (dt τ.o H t).1 = (dt τ.o H t').1)
    (hm : Marked τ L t) (hm' : ¬ Marked τ L t')
    (h1 : ∀ y ∈ L, WS τ y → t' ≠ τ.so y.2.1 ∧ t' ≠ τ.so (y.2.2 - 1))
    (h2 : ∀ c, t' ≠ τ.so (wt c).2.1 ∧ t' ≠ τ.so ((wt c).2.2 - 1)) : False := by
  classical
  obtain ⟨y₀, hy₀, hw₀, hs₀, hs₀'⟩ := hm
  have hN : 0 < nn τ.o H := by omega
  have htt : t ≠ t' := by rintro rfl; exact hm' ⟨y₀, hy₀, hw₀, hs₀, hs₀'⟩
  set f := (dt τ.o H t').1 with hf
  have hfe : IsEdge H f := dt_edge ht'
  have onf : ∀ s, s < nn τ.o H → (dt τ.o H s).1 = f → s = t ∨ s = t' :=
    fun s hs h => two_slots ht ht' hs he h htt
  -- the slots of `f` do not touch the ends of the wide segments
  have out : ∀ y ∈ L, WS τ y → t' < τ.so y.2.1 ∨ τ.so (y.2.2 - 1) < t' := by
    intro y hy hw
    have h3 := h1 y hy hw
    by_contra h4
    exact hm' ⟨y, hy, hw, by omega, by omega⟩
  have wide_lt : ∀ y ∈ L, WS τ y → y.2.1 < τ.word.length ∧ 0 < y.2.2 ∧ y.2.2 ≤ τ.word.length := by
    intro y hy hw
    have h3 := hw.lt; have h4 := (hL.segs.mem y hy).2.2
    omega
  have endsw : ∀ y ∈ L, WS τ y → (dt τ.o H (τ.so y.2.1)).1 ≠ f ∧
      (dt τ.o H (τ.so (y.2.2 - 1))).1 ≠ f := by
    intro y hy hw
    have h3 := wide_lt y hy hw
    have h4 := out y hy hw
    have hw' : τ.so y.2.1 + 2 ≤ τ.so (y.2.2 - 1) := hw
    have a1 : τ.so y.2.1 < nn τ.o H := τ.so_lt h3.1
    have a2 : τ.so (y.2.2 - 1) < nn τ.o H := τ.so_lt (by omega)
    have h5 : t ≠ τ.so y.2.1 ∧ t ≠ τ.so (y.2.2 - 1) := by
      by_cases h6 : y = y₀
      · subst h6; omega
      · rcases hL.segs.disj y hy y₀ hy₀ h6 with h7 | h7
        · have := Tour.so_disj (τ := τ) h7; omega
        · have := Tour.so_disj (τ := τ) h7; omega
    constructor
    · intro h6; rcases onf _ a1 h6 with h7 | h7 <;> omega
    · intro h6; rcases onf _ a2 h6 with h7 | h7 <;> omega
  -- the gaps
  have gaps : ∀ a b, Sum.inl (a, b) ∈ fac τ τ.word.length 0 L →
      ∃ d d' : Dsc φ H n (2 * F.R (lmax H)), F.disp x d d' = (τ.PT a)⁻¹ * τ.PT b ∧
        ((a ≤ τ.pos t' ∧ τ.pos t' < b) → SP (f, true) d d') ∧
        (¬ (a ≤ τ.pos t' ∧ τ.pos t' < b) → NS (f, true) d d') := by
    intro a b hab
    have g := fac_gap hL.segs le_rfl a b hab
    have hpt := τ.pos_two t'
    have hpt' := τ.pos_mono.monotone (show t' + 1 ≤ nn τ.o H from ht')
    rw [τ.pos_N] at hpt'
    have hl : ∃ k, Off τ f a k ∧ k ≤ nn τ.o H ∧ (k ≤ t' ↔ a ≤ τ.pos t') ∧ k ≤ τ.so a ∧
        (a = 0 ∧ k = 0 ∨ 0 < a ∧ k = τ.so (a - 1)) := by
      rcases g.left with rfl | ⟨y, hy, hw, rfl⟩
      · exact ⟨0, off_zero hφ hτ hN, by omega, by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩
      · have h3 := wide_lt y hy hw
        refine ⟨τ.so (y.2.2 - 1), off_stop hτ h3.2.1 h3.2.2 (endsw y hy hw).2, τ.so_le _, ?_,
          τ.so_mono (by omega), Or.inr ⟨h3.2.1, rfl⟩⟩
        have hw' : τ.so y.2.1 + 2 ≤ τ.so (y.2.2 - 1) := hw
        rcases out y hy hw with h4 | h4
        · have h5 := (τ.le_so (t := t' + 1) (r := y.2.1) ht').1 h4
          have := hw.lt
          constructor <;> intro <;> omega
        · have h5 := τ.lt_pos (r := y.2.2 - 1) (by omega)
          have h6 := τ.pos_mono.monotone (show τ.so (y.2.2 - 1) + 1 ≤ t' from h4)
          constructor <;> intro <;> omega
    have hr : ∃ k, Off τ f b k ∧ k ≤ nn τ.o H ∧ (t' < k ↔ τ.pos t' < b) ∧
        (b = τ.word.length ∧ k = nn τ.o H ∨ b < τ.word.length ∧ k = τ.so b) := by
      rcases g.right with rfl | ⟨y, hy, hw, rfl⟩
      · exact ⟨nn τ.o H, off_last hφ hτ hN, le_rfl, iff_of_true ht' (by omega), Or.inl ⟨rfl, rfl⟩⟩
      · have h3 := wide_lt y hy hw
        refine ⟨τ.so y.2.1, off_start hτ h3.1 (endsw y hy hw).1, τ.so_le _, ?_, Or.inr ⟨h3.1, rfl⟩⟩
        have hw' : τ.so y.2.1 + 2 ≤ τ.so (y.2.2 - 1) := hw
        rcases out y hy hw with h4 | h4
        · have h5 := (τ.le_so (t := t' + 1) (r := y.2.1) ht').1 h4
          constructor <;> intro <;> omega
        · have h5 := τ.lt_pos (r := y.2.2 - 1) (by omega)
          have h6 := τ.pos_mono.monotone (show τ.so (y.2.2 - 1) + 1 ≤ t' from h4)
          have := hw.lt
          constructor <;> intro <;> omega
    obtain ⟨k, ⟨d, a1, a2, a3⟩, a4, a5, a6, a7⟩ := hl
    obtain ⟨k', ⟨d', b1, b2, b3⟩, b4, b5, b6⟩ := hr
    have hab' := g.le
    have hkk : k ≤ k' := by
      rcases b6 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact a4
      · exact a6.trans (τ.so_mono hab')
    have htk : ¬ (k ≤ t ∧ t < k') := by
      rintro ⟨c1, c2⟩
      rcases g.apart y₀ hy₀ hw₀ with h3 | h3
      · rcases b6 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · have := wide_lt y₀ hy₀ hw₀; omega
        · have := τ.so_mono h3; omega
      · have h4 := wide_lt y₀ hy₀ hw₀
        rcases a7 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · omega
        · have := τ.so_mono (r := y₀.2.2 - 1) (r' := a - 1) (by omega); omega
    have p1 : d.1.1 ≠ (f, true) := fun h => a1 (by rw [h])
    have p2 : d'.1.1 ≠ (f, true) := fun h => b1 (by rw [h])
    refine ⟨d, d', by unfold Families.disp; rw [a2, b2], fun hc => ⟨p1, p2, ?_⟩,
      fun hc => ⟨p1, p2, ?_⟩⟩
    · simp only
      rw [a3, b3]
      refine side_ne (s := t') (a5.2 hc.1) (b5.2 hc.2) b4 rfl fun s' c1 c2 c3 c4 => ?_
      rcases onf s' (by omega) c4 with h | h
      · exact htk (h ▸ ⟨c1, c2⟩)
      · exact c3 h
    · simp only
      rw [a3, b3]
      refine side_eq hkk b4 fun s c1 c2 c4 => ?_
      rcases onf s (by omega) c4 with h | h
      · exact htk (h ▸ ⟨c1, c2⟩)
      · subst h; exact hc ⟨a5.1 c1, b5.1 c2⟩
  -- the witnesses
  have wits : ∀ c, ∃ w : Option (Dsc φ H n (2 * F.R (lmax H)) × Dsc φ H n (2 * F.R (lmax H))),
      (∀ e, w = some e → NS (f, true) e.1 e.2 ∧ ∃ y ∈ L, y.1 = c ∧
        F.disp x e.1 e.2 = (τ.PT y.2.1)⁻¹ * τ.PT y.2.2) ∧
      (∀ y ∈ L, y.1 = c → ¬ WS τ y → w ≠ none) := by
    intro c
    by_cases hc : ∃ y ∈ L, y.1 = c ∧ ¬ WS τ y ∧ y.2.1 < y.2.2
    · obtain ⟨g1, g2, g3, g4⟩ := hwt c hc
      have g5 := h2 c
      set y := wt c
      have g6 := (hL.segs.mem y g1).2.2
      have g7 : ¬ (τ.so y.2.1 + 2 ≤ τ.so (y.2.2 - 1)) := g3
      have g8 : τ.so (y.2.2 - 1) < nn τ.o H := τ.so_lt (by omega)
      have g9 := τ.so_mono (r := y.2.1) (r' := y.2.2 - 1) (by omega)
      have g10 : t < τ.so y.2.1 ∨ τ.so (y.2.2 - 1) < t := by
        have h6 : y ≠ y₀ := fun h => g3 (h ▸ hw₀)
        rcases hL.segs.disj y g1 y₀ hy₀ h6 with h7 | h7
        · have := Tour.so_disj (τ := τ) h7; omega
        · have := Tour.so_disj (τ := τ) h7; omega
      have miss : ∀ s, τ.so y.2.1 ≤ s → s ≤ τ.so (y.2.2 - 1) → (dt τ.o H s).1 ≠ f := by
        intro s c1 c2 c3
        rcases onf s (by omega) c3 with h | h <;> omega
      obtain ⟨d, a1, a2, a3⟩ := off_start hτ (f := f) (r := y.2.1) (by omega) (miss _ le_rfl g9)
      obtain ⟨d', b1, b2, b3⟩ := off_stop hτ (f := f) (r := y.2.2) (by omega) g6 (miss _ g9 le_rfl)
      refine ⟨some (d, d'), ?_, by simp⟩
      rintro e he
      rw [Option.some.injEq] at he; subst he
      refine ⟨⟨fun h => a1 (by rw [h]), fun h => b1 (by rw [h]), ?_⟩, y, g1, g2, ?_⟩
      · simp only
        rw [a3, b3]
        exact side_eq g9 g8.le fun s c1 c2 => miss s c1 c2.le
      · unfold Families.disp; rw [a2, b2]
    · by_cases hc' : ∃ y ∈ L, y.1 = c ∧ ¬ WS τ y
      · obtain ⟨y, g1, g2, g3⟩ := hc'
        have g4 : y.2.1 = y.2.2 := by
          have := (hL.segs.mem y g1).2.1
          by_contra h
          exact hc ⟨y, g1, g2, g3, by omega⟩
        obtain ⟨d, a1, -, -⟩ := off_zero hφ hτ (f := f) hN
        refine ⟨some (d, d), ?_, by simp⟩
        rintro e he
        rw [Option.some.injEq] at he; subst he
        refine ⟨⟨fun h => a1 (by rw [h]), fun h => a1 (by rw [h]), Iff.rfl⟩, y, g1, g2, ?_⟩
        rw [g4]; unfold Families.disp; group
      · exact ⟨none, by simp, fun y g1 g2 g3 => absurd ⟨y, g1, g2, g3⟩ hc'⟩
  choose wit hwit1 hwit2 using wits
  have val_seg : ∀ y ∈ L, eval φ (slice τ.word y.2.1 y.2.2) = (τ.PT y.2.1)⁻¹ * τ.PT y.2.2 :=
    fun y hy => τ.slice_val (hL.segs.mem y hy).2.1
  have same : ∀ y ∈ L, ∀ y' ∈ L, y.1 = y'.1 →
      (τ.PT y.2.1)⁻¹ * τ.PT y.2.2 = (τ.PT y'.2.1)⁻¹ * τ.PT y'.2.2 := by
    intro y hy y' hy' e
    rw [← val_seg y hy, ← val_seg y' hy']; exact hL.val_eq hΓ hy hy' e
  let supp : Finset (A ⊕ V) := (L.map Prod.fst).toFinset
  have real : ∃ z, Real Γ φ supp (wval F x wit) z := by
    have pick : ∀ c, ∃ y : Seg A V, c ∈ supp → y ∈ L ∧ y.1 = c := by
      intro c
      by_cases hc : c ∈ supp
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
        exact ⟨y, fun _ => ⟨hy, e⟩⟩
      · exact ⟨(c, 0, 0), fun h => absurd h hc⟩
    choose yy hyy using pick
    refine ⟨(ts, fun c => slice τ.word (yy c).2.1 (yy c).2.2), hL.valid, fun c hc => ?_⟩
    obtain ⟨g1, g2⟩ := hyy c hc
    refine ⟨by have := hL.yield _ g1; rwa [g2] at this, fun g hg => ?_⟩
    simp only [wval, Option.map_eq_some_iff] at hg
    obtain ⟨e, he1, rfl⟩ := hg
    obtain ⟨-, y, hy, hyc, hyv⟩ := hwit1 c e he1
    rw [hyv, val_seg _ g1]
    exact same _ g1 _ hy (g2.trans hyc.symm)
  have hstar_eq : ∃ z, Real Γ φ supp (wval F x wit) z ∧
      ∀ c, hstar Γ φ supp (wval F x wit) c = eval φ (z.2 c) := by
    refine ⟨real.choose, real.choose_spec, fun c => ?_⟩
    unfold hstar; rw [dite_eq_left real]
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hstar_eq
  have insupp : ∀ y ∈ L, y.1 ∈ supp := fun y hy =>
    List.mem_toFinset.2 (List.mem_map_of_mem hy)
  have total := hL.prod_eq_one hΓ hz1 z.2 fun y hy => (hz2 _ (insupp y hy)).1
  have total' : pv τ (hstar Γ φ supp (wval F x wit)) (fac τ τ.word.length 0 L) = 1 := by
    rw [fac_val _ hL.segs, ← total]
    rw [inv_mul_cancel, one_mul]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    split_ifs with hw
    · exact hz3 _
    · obtain ⟨e, he1⟩ := Option.ne_none_iff_exists'.1 (hwit2 y.1 y hy rfl hw)
      obtain ⟨-, y', hy', hyc, hyv⟩ := hwit1 _ e he1
      rw [(hz2 _ (insupp y hy)).2 (F.disp x e.1 e.2) (by simp [wval, he1]), hyv]
      exact same _ hy _ hy' hyc.symm
  have hpN : τ.pos t' < τ.word.length := by
    rw [← τ.pos_N]; exact τ.pos_mono ht'
  obtain ⟨pre, post, a, b, s1, s2, s3, s4⟩ := fac_split (p := τ.pos t') hL.segs le_rfl
    (Nat.zero_le _) hpN (by
      intro y hy hw
      have h3 := wide_lt y hy hw
      rcases out y hy hw with h4 | h4
      · left
        have h5 := (τ.le_so (t := t' + 1) (r := y.2.1) ht').1 h4
        have := τ.pos_two t'; omega
      · right
        have h5 := τ.lt_pos (r := y.2.2 - 1) (by omega)
        have h6 := τ.pos_mono.monotone (show τ.so (y.2.2 - 1) + 1 ≤ t' from h4)
        omega)
  have hKK := hK 0
  rw [s1] at hKK total'
  simp only [List.length_append, List.length_cons] at hKK
  obtain ⟨pre', q1, q2, q3⟩ := exists_factors (τ := τ) (p := (f, true))
    (hstar Γ φ supp (wval F x wit)) pre fun a' b' h => by
      obtain ⟨d, d', e1, -, e3⟩ := gaps a' b' (by rw [s1]; exact List.mem_append_left _ h)
      exact ⟨d, d', e3 (s4 a' b' (Or.inl h)), e1⟩
  obtain ⟨post', q4, q5, q6⟩ := exists_factors (τ := τ) (p := (f, true))
    (hstar Γ φ supp (wval F x wit)) post fun a' b' h => by
      obtain ⟨d, d', e1, -, e3⟩ := gaps a' b' (by
        rw [s1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      exact ⟨d, d', e3 (s4 a' b' (Or.inr h)), e1⟩
  obtain ⟨d, d', e1, e2, -⟩ := gaps a b (by
    rw [s1]; exact List.mem_append_right _ List.mem_cons_self)
  refine hno (f, true) supp wit (d, d') pre' post' hfe (by omega) (by omega)
    ⟨e2 ⟨s2, s3⟩, fun c e he => (hwit1 c e he).1, q2, q5, ?_⟩
  rw [q3, q6]
  simp only
  rw [e1, ← total']
  simp [pv, mul_assoc]

end Single
end Et0l
