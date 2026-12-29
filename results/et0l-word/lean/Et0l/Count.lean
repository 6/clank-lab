import Et0l.Tree

/-! # Choosing the words so that no unexpected equation holds -/

namespace Et0l

/-- A family of bad sets, each determining one coordinate from the others, does not cover. -/
theorem exists_avoid {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] {M : ℕ} (p : D → ι)
    (Bad : D → Set (ι → Fin M))
    (h : ∀ d, ∀ ω ∈ Bad d, ∀ ω' ∈ Bad d, (∀ i, i ≠ p d → ω i = ω' i) → ω = ω')
    (hc : Fintype.card D < M) : ∃ ω, ∀ d, ω ∉ Bad d := by
  by_contra hno
  push Not at hno
  choose d hd using hno
  have inj : Function.Injective fun z : (ι → Fin M) × Fin M =>
      (d z.1, Function.update z.1 (p (d z.1)) z.2) := by
    rintro ⟨ω, a⟩ ⟨ω', a'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have h1 : a = a' := by
      have := congrFun e2 (p (d ω))
      rw [Function.update_self, e1, Function.update_self] at this; exact this
    have h2 : ω = ω' := by
      refine h (d ω) ω (hd ω) ω' (e1 ▸ hd ω') fun i hi => ?_
      have := congrFun e2 i
      rwa [Function.update_of_ne hi, Function.update_of_ne (e1 ▸ hi)] at this
    rw [h1, h2]
  have h1 := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, mul_comm] at h1
  have : 0 < Fintype.card (ι → Fin M) := by
    have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
    exact Fintype.card_pos
  exact absurd (Nat.le_of_mul_le_mul_right h1 this) (by omega)

/-! ## Word length -/

section Wlen
variable {A G : Type*} [Group G] {φ : A → G}

theorem exists_word (h : IsSymmGen φ) (g : G) : ∃ w : List A, eval φ w = g := by
  have hg : g ∈ Subgroup.closure (Set.range φ) := h.gen ▸ Subgroup.mem_top g
  have hinv : ∀ w : List A, ∃ w' : List A, eval φ w' = (eval φ w)⁻¹ := by
    intro w
    induction w with
    | nil => exact ⟨[], by simp [eval]⟩
    | cons a w ih =>
      obtain ⟨w', hw'⟩ := ih
      obtain ⟨b, hb⟩ := h.symm a
      exact ⟨w' ++ [b], by simp [eval] at hw' ⊢; rw [hw', hb]⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨[a], by simp [eval]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u ++ v, by simp [eval]⟩
  | inv x _ hx => obtain ⟨u, rfl⟩ := hx; exact hinv u

theorem wlen_spec (h : IsSymmGen φ) (g : G) : ∃ w : List A, w.length = wlen φ g ∧ eval φ w = g :=
  Nat.sInf_mem (s := {k | ∃ w : List A, w.length = k ∧ eval φ w = g})
    (let ⟨w, hw⟩ := exists_word h g; ⟨_, w, rfl, hw⟩)

theorem wlen_le (w : List A) : wlen φ (eval φ w) ≤ w.length := Nat.sInf_le ⟨w, rfl, rfl⟩

theorem wlen_one : wlen φ (1 : G) = 0 := Nat.le_zero.1 (wlen_le (φ := φ) [])

theorem wlen_mul (h : IsSymmGen φ) (g g' : G) : wlen φ (g * g') ≤ wlen φ g + wlen φ g' := by
  obtain ⟨w, h1, rfl⟩ := wlen_spec h g
  obtain ⟨w', h2, rfl⟩ := wlen_spec h g'
  rw [← h1, ← h2, ← List.length_append]
  have := wlen_le (φ := φ) (w ++ w')
  simpa [eval] using this

theorem wlen_inv_le (h : IsSymmGen φ) (g : G) : wlen φ g⁻¹ ≤ wlen φ g := by
  obtain ⟨w, h1, rfl⟩ := wlen_spec h g
  rw [← h1]; clear h1
  suffices ∃ w' : List A, w'.length = w.length ∧ eval φ w' = (eval φ w)⁻¹ by
    obtain ⟨w', h2, h3⟩ := this
    rw [← h3, ← h2]; exact wlen_le w'
  induction w with
  | nil => exact ⟨[], rfl, by simp [eval]⟩
  | cons a w ih =>
    obtain ⟨w', h4, h5⟩ := ih
    obtain ⟨b, hb⟩ := h.symm a
    exact ⟨w' ++ [b], by simp [h4], by simp [eval] at h5 ⊢; rw [h5, hb]⟩

theorem wlen_inv (h : IsSymmGen φ) (g : G) : wlen φ g⁻¹ = wlen φ g :=
  le_antisymm (wlen_inv_le h g) (by simpa using wlen_inv_le h g⁻¹)

theorem ball_finite [Finite A] (h : IsSymmGen φ) (ρ : ℕ) : {g : G | wlen φ g ≤ ρ}.Finite := by
  refine ((List.finite_length_le A ρ).image (eval φ)).subset fun g hg => ?_
  obtain ⟨w, h1, h2⟩ := wlen_spec h g
  exact ⟨w, by simpa [h1] using hg, h2⟩

end Wlen

theorem edges_finite (H : ℕ) : {c : Vtx | IsEdge H c}.Finite :=
  (List.finite_length_le Bool H).subset fun _ h => h.2

/-- the ports of the tree of height `H` -/
abbrev PortE (H : ℕ) := {p : Port // IsEdge H p.1}

noncomputable instance (H : ℕ) : Fintype (PortE H) :=
  haveI : Finite {c : Vtx // IsEdge H c} := (edges_finite H).to_subtype
  haveI : Finite (PortE H) := Finite.of_injective
    (fun p : PortE H => ((⟨p.1.1, p.2⟩, p.1.2) : {c : Vtx // IsEdge H c} × Bool)) (by
      rintro ⟨⟨c, b⟩, h⟩ ⟨⟨c', b'⟩, h'⟩ e
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
      simp [e.1, e.2])
  Fintype.ofFinite _

section Descr
variable {A G : Type*} [Group G] {φ : A → G} {H P : ℕ} {rank : Vtx → ℕ} (F : Families φ H P rank)
  {n : ℕ}

/-- A description of a point: a port, an index and a spacer. -/
abbrev Dsc (φ : A → G) (H n ρ : ℕ) := PortE H × Fin (n + 1) × {g : G // wlen φ g ≤ ρ}

variable {ρ : ℕ}

/-- the vertex of a description -/
def Dsc.vtx (d : Dsc φ H n ρ) : Vtx := Port.vtx d.1.1

/-- the point described -/
def Families.pnt (x : Port → Fin (n ^ P)) (d : Dsc φ H n ρ) : G := F.half n x d.1.1 d.2.1 d.2.2.1

/-- the displacement between two described points -/
def Families.disp (x : Port → Fin (n ^ P)) (d d' : Dsc φ H n ρ) : G := (F.pnt x d)⁻¹ * F.pnt x d'

/-- The edge of `p` does not separate the two descriptions, and neither uses `p`. -/
def NS (p : Port) (d d' : Dsc φ H n ρ) : Prop :=
  d.1.1 ≠ p ∧ d'.1.1 ≠ p ∧ (p.1 <:+ d.vtx ↔ p.1 <:+ d'.vtx)

/-- The edge of `p` separates the two descriptions, and neither uses `p`. -/
def SP (p : Port) (d d' : Dsc φ H n ρ) : Prop :=
  d.1.1 ≠ p ∧ d'.1.1 ≠ p ∧ ¬ (p.1 <:+ d.vtx ↔ p.1 <:+ d'.vtx)

variable {F} {x x' : Port → Fin (n ^ P)} {p : Port}

theorem g_indep (h : ∀ q, q ≠ p → x q = x' q) {c : Vtx} (hc : c ≠ p.1) :
    F.g n x c = F.g n x' c := by
  unfold Families.g
  rw [h (c, false) fun e => hc (by rw [← e]), h (c, true) fun e => hc (by rw [← e])]

theorem origin_indep (h : ∀ q, q ≠ p → x q = x' q) : ∀ {v : Vtx}, ¬ p.1 <:+ v →
    F.origin n x v = F.origin n x' v
  | [], _ => rfl
  | b :: v, hv => by
      unfold Families.origin
      rw [origin_indep h fun h' => hv (h'.trans (List.suffix_cons _ _)),
        g_indep h fun e => hv (e ▸ List.suffix_rfl)]

theorem origin_below (h : ∀ q, q ≠ p → x q = x' q) : ∀ {v : Vtx}, p.1 <:+ v →
    (F.origin n x p.1)⁻¹ * F.origin n x v = (F.origin n x' p.1)⁻¹ * F.origin n x' v
  | [], hv => by rw [List.suffix_nil.1 hv]; simp
  | b :: v, hv => by
      by_cases e : p.1 = b :: v
      · rw [e]; simp
      · have h1 := (List.suffix_cons_iff.1 hv).resolve_left e
        have h2 := origin_below h h1
        have h3 := g_indep (F := F) (n := n) h (Ne.symm e)
        simp only [Families.origin]
        rw [← mul_assoc, h2, h3, mul_assoc]

theorem local_indep (h : ∀ q, q ≠ p → x q = x' q) {d : Dsc φ H n ρ} (hd : d.1.1 ≠ p) :
    (F.origin n x d.vtx)⁻¹ * F.pnt x d = (F.origin n x' d.vtx)⁻¹ * F.pnt x' d := by
  unfold Families.pnt Families.half Dsc.vtx
  rw [h _ hd]; simp [mul_assoc]

theorem disp_eq (x : Port → Fin (n ^ P)) (d d' : Dsc φ H n ρ) : F.disp x d d' =
    ((F.origin n x d.vtx)⁻¹ * F.pnt x d)⁻¹ * ((F.origin n x d.vtx)⁻¹ * F.origin n x d'.vtx) *
      ((F.origin n x d'.vtx)⁻¹ * F.pnt x d') := by
  unfold Families.disp; group

theorem disp_indep (h : ∀ q, q ≠ p → x q = x' q) {d d' : Dsc φ H n ρ} (hd : NS p d d') :
    F.disp x d d' = F.disp x' d d' := by
  rw [disp_eq, disp_eq, local_indep h hd.1, local_indep h hd.2.1]
  congr 2
  by_cases h1 : p.1 <:+ d.vtx
  · have e1 := origin_below (F := F) h h1
    have e2 := origin_below (F := F) h (hd.2.2.1 h1)
    calc _ = ((F.origin n x p.1)⁻¹ * F.origin n x d.vtx)⁻¹ *
          ((F.origin n x p.1)⁻¹ * F.origin n x d'.vtx) := by group
      _ = _ := by rw [e1, e2]; group
  · rw [origin_indep h h1, origin_indep h fun h2 => h1 (hd.2.2.2 h2)]

theorem disp_uniq_aux (hn : n ∈ F.scales) (hp : p.1 ≠ []) (h : ∀ q, q ≠ p → x q = x' q)
    {d d' : Dsc φ H n ρ} (h1 : d.1.1 ≠ p) (h2 : d'.1.1 ≠ p) (h3 : ¬ p.1 <:+ d.vtx)
    (h4 : p.1 <:+ d'.vtx) (e : F.disp x d d' = F.disp x' d d') : x p = x' p := by
  rw [disp_eq, disp_eq, local_indep h h1, local_indep h h2] at e
  have e1 := mul_left_cancel (mul_right_cancel e)
  rw [origin_indep h h3] at e1
  have e2 := mul_left_cancel e1
  have e3 := origin_below (F := F) h h4
  rw [e2] at e3
  have e4 := inv_injective (mul_right_cancel e3)
  obtain ⟨c, s⟩ := p
  obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hp
  simp only [Families.origin] at e4
  rw [origin_indep (v := v) h (not_suffix_tail (f := b :: v) (by simp))] at e4
  have e5 := mul_left_cancel e4
  unfold Families.g at e5
  have e6 := mul_right_cancel e5
  cases s
  · rw [h (b :: v, true) (by simp)] at e6
    exact F.U_inj _ n hn (mul_left_cancel (mul_right_cancel e6))
  · rw [h (b :: v, false) (by simp)] at e6
    exact F.U_inj _ n hn (inv_injective (mul_left_cancel e6))

theorem disp_inv (x : Port → Fin (n ^ P)) (d d' : Dsc φ H n ρ) :
    (F.disp x d d')⁻¹ = F.disp x d' d := by unfold Families.disp; group

theorem disp_uniq (hn : n ∈ F.scales) (hp : p.1 ≠ []) (h : ∀ q, q ≠ p → x q = x' q)
    {d d' : Dsc φ H n ρ} (hd : SP p d d') (e : F.disp x d d' = F.disp x' d d') : x p = x' p := by
  obtain ⟨h1, h2, h3⟩ := hd
  by_cases h4 : p.1 <:+ d.vtx
  · refine disp_uniq_aux hn hp h h2 h1 (fun h5 => h3 (iff_of_true h4 h5)) h4 ?_
    rw [← disp_inv x, ← disp_inv x', e]
  · exact disp_uniq_aux hn hp h h1 h2 h4 (by_contra fun h5 => h3 (iff_of_false h4 h5)) e

end Descr

/-! ## The equations -/

section Events
variable {A V G : Type*} [Group G] {φ : A → G} {H P : ℕ} {rank : Vtx → ℕ}
  (F : Families φ H P rank) (Γ : System A V) {n ρ : ℕ}

/-- Some tables and yields for the symbols of `supp` realise the prescribed values. -/
def Real (φ : A → G) (supp : Finset (A ⊕ V)) (val : A ⊕ V → Option G)
    (z : List (Finset ((A ⊕ V) × List (A ⊕ V))) × (A ⊕ V → List A)) : Prop :=
  (∀ t ∈ z.1, t ∈ Γ.tables) ∧ ∀ c ∈ supp, Steps z.1 [c] ((z.2 c).map Sum.inl) ∧
    ∀ g, val c = some g → eval φ (z.2 c) = g

open Classical in
/-- The values of a fixed realisation. -/
noncomputable def hstar (φ : A → G) (supp : Finset (A ⊕ V)) (val : A ⊕ V → Option G) (c : A ⊕ V) :
    G := if h : ∃ z, Real Γ φ supp val z then eval φ (h.choose.2 c) else 1

/-- A factor of an equation: a displacement or the new value of a symbol. -/
abbrev Factor (V : Type*) (φ : A → G) (H n ρ : ℕ) := (Dsc φ H n ρ × Dsc φ H n ρ) ⊕ (A ⊕ V)

/-- the values of the witnesses -/
def wval (x : Port → Fin (n ^ P)) (wit : A ⊕ V → Option (Dsc φ H n ρ × Dsc φ H n ρ))
    (c : A ⊕ V) : Option G := (wit c).map fun d => F.disp x d.1 d.2

/-- the product of a list of factors -/
def pval (x : Port → Fin (n ^ P)) (h : A ⊕ V → G) (l : List (Factor V φ H n ρ)) : G :=
  (l.map (Sum.elim (fun d => F.disp x d.1 d.2) h)).prod

/-- no displacement of the list depends on the word of the port `p` -/
def Free (p : Port) (l : List (Factor V φ H n ρ)) : Prop := ∀ d, Sum.inl d ∈ l → NS p d.1 d.2

/-- An equation in which the word of the port `p` occurs exactly once. -/
def Equation (x : Port → Fin (n ^ P)) (p : Port) (supp : Finset (A ⊕ V))
    (wit : A ⊕ V → Option (Dsc φ H n ρ × Dsc φ H n ρ)) (d : Dsc φ H n ρ × Dsc φ H n ρ)
    (pre post : List (Factor V φ H n ρ)) : Prop :=
  SP p d.1 d.2 ∧ (∀ c e, wit c = some e → NS p e.1 e.2) ∧ Free p pre ∧ Free p post ∧
    pval F x (hstar Γ φ supp (wval F x wit)) pre * F.disp x d.1 d.2 *
      pval F x (hstar Γ φ supp (wval F x wit)) post = 1

variable {F Γ}

theorem equation_uniq (hn : n ∈ F.scales) {x x' : Port → Fin (n ^ P)} {p : Port} (hp : p.1 ≠ [])
    {supp : Finset (A ⊕ V)} {wit : A ⊕ V → Option (Dsc φ H n ρ × Dsc φ H n ρ)}
    {d : Dsc φ H n ρ × Dsc φ H n ρ} {pre post : List (Factor V φ H n ρ)}
    (h : ∀ q, q ≠ p → x q = x' q) (h1 : Equation F Γ x p supp wit d pre post)
    (h2 : Equation F Γ x' p supp wit d pre post) : x p = x' p := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨-, -, -, -, b5⟩ := h2
  have e1 : wval F x wit = wval F x' wit := by
    funext c
    unfold wval
    cases hc : wit c with
    | none => rfl
    | some e => simp [disp_indep h (a2 c e hc)]
  have e2 : ∀ l : List (Factor V φ H n ρ), Free p l → ∀ hs : A ⊕ V → G,
      pval F x hs l = pval F x' hs l := by
    intro l hl hs
    unfold pval
    congr 1
    refine List.map_congr_left fun f hf => ?_
    rcases f with e | c
    · exact disp_indep h (hl e hf)
    · rfl
  rw [e1, e2 pre a3, e2 post a4, ← b5] at a5
  exact disp_uniq hn hp h a1 (mul_left_cancel (mul_right_cancel a5))

/-- lists of bounded length as functions -/
theorem exists_fn {T : Type*} : ∀ (K : ℕ) (l : List T), l.length ≤ K →
    ∃ f : Fin K → Option T, (List.ofFn f).reduceOption = l
  | 0, l, h => ⟨fun i => i.elim0, by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; simp [List.reduceOption]⟩
  | K + 1, [], _ => by
      obtain ⟨f, hf⟩ := exists_fn (T := T) K [] (by simp)
      exact ⟨Fin.cons none f, by simpa [List.ofFn_succ, List.reduceOption] using hf⟩
  | K + 1, a :: l, h => by
      obtain ⟨f, hf⟩ := exists_fn K l (by simpa using h)
      exact ⟨Fin.cons (some a) f, by simpa [List.ofFn_succ, List.reduceOption] using hf⟩

/-- For large `n` the words can be chosen so that no equation holds. The exponent `P` depends on
the number of symbols and on the lengths of the equations only. -/
theorem exists_free_choice [Fintype A] [Fintype V] (hφ : IsSymmGen φ) (ρ K : ℕ)
    (hP : 2 * (Fintype.card (A ⊕ V) + 1 + 2 * K) < P) :
    ∃ n₀, ∀ n ∈ F.scales, n₀ ≤ n → ∃ x : Port → Fin (n ^ P),
      ∀ (p : Port) (supp : Finset (A ⊕ V)) (wit : A ⊕ V → Option (Dsc φ H n ρ × Dsc φ H n ρ))
        (d : Dsc φ H n ρ × Dsc φ H n ρ) (pre post : List (Factor V φ H n ρ)),
        IsEdge H p.1 → pre.length ≤ K → post.length ≤ K →
          ¬ Equation F Γ x p supp wit d pre post := by
  classical
  haveI : Fintype {g : G // wlen φ g ≤ ρ} := (ball_finite hφ ρ).fintype
  set s := Fintype.card (A ⊕ V) with hs
  set a := Fintype.card (PortE H) with ha
  set β := Fintype.card {g : G // wlen φ g ≤ ρ} with hβ
  set C := (a * β) ^ 2 + s + 1 with hC
  set e := s + 1 + 2 * K with he
  refine ⟨a * 2 ^ s * C ^ e * 4 ^ e + 1, fun n hn hle => ?_⟩
  let Ev := PortE H × Finset (A ⊕ V) × (A ⊕ V → Option (Dsc φ H n ρ × Dsc φ H n ρ)) ×
    (Dsc φ H n ρ × Dsc φ H n ρ) × (Fin K → Option (Factor V φ H n ρ)) ×
    (Fin K → Option (Factor V φ H n ρ))
  have hpos : 0 < n ^ P := pow_pos (by omega) _
  let ext : (PortE H → Fin (n ^ P)) → Port → Fin (n ^ P) := fun ω p =>
    if h : IsEdge H p.1 then ω ⟨p, h⟩ else ⟨0, hpos⟩
  let Bad : Ev → Set (PortE H → Fin (n ^ P)) := fun z =>
    {ω | Equation F Γ (ext ω) z.1.1 z.2.1 z.2.2.1 z.2.2.2.1 (List.ofFn z.2.2.2.2.1).reduceOption
      (List.ofFn z.2.2.2.2.2).reduceOption}
  have hD : Fintype.card (Dsc φ H n ρ) = a * β * (n + 1) := by
    simp only [Dsc, Fintype.card_prod, Fintype.card_fin, ← ha, ← hβ]; ring
  have hX : (a * β * (n + 1)) ^ 2 + s + 1 ≤ C * (n + 1) ^ 2 := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [hC]; nlinarith
  have hcard : Fintype.card Ev < n ^ P := by
    have h1 : Fintype.card Ev ≤ a * 2 ^ s * (C * (n + 1) ^ 2) ^ e := by
      have h2 : Fintype.card Ev = a * (2 ^ s * (((a * β * (n + 1)) ^ 2 + 1) ^ s *
          ((a * β * (n + 1)) ^ 2 * (((a * β * (n + 1)) ^ 2 + s + 1) ^ K *
            ((a * β * (n + 1)) ^ 2 + s + 1) ^ K)))) := by
        simp only [Ev, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
          Fintype.card_option, Fintype.card_sum, hD, Fintype.card_fin]
        simp only [← ha, hs, Fintype.card_sum, sq]
      rw [h2]
      set Y := (a * β * (n + 1)) ^ 2 with hY
      set Z := C * (n + 1) ^ 2 with hZ
      have g1 : (Y + 1) ^ s ≤ Z ^ s := Nat.pow_le_pow_left (by omega) _
      have g2 : Y ≤ Z := by omega
      have g3 : (Y + s + 1) ^ K ≤ Z ^ K := Nat.pow_le_pow_left hX _
      calc _ ≤ a * (2 ^ s * (Z ^ s * (Z * (Z ^ K * Z ^ K)))) := by gcongr
        _ = _ := by rw [he]; ring
    have h2 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by
      have : 1 ≤ n := by omega
      nlinarith
    calc Fintype.card Ev ≤ a * 2 ^ s * (C * (n + 1) ^ 2) ^ e := h1
      _ ≤ a * 2 ^ s * (C * (4 * n ^ 2)) ^ e := by gcongr
      _ = (a * 2 ^ s * C ^ e * 4 ^ e) * n ^ (2 * e) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ < n * n ^ (2 * e) := by
          apply Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      _ = n ^ (2 * e + 1) := by ring
      _ ≤ n ^ P := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨ω, hω⟩ := exists_avoid (fun z : Ev => z.1) Bad (by
    intro z ω h1 ω' h2 h3
    have h4 : ∀ q, q ≠ z.1.1 → ext ω q = ext ω' q := by
      intro q hq
      simp only [ext]
      split_ifs with h5
      · exact h3 ⟨q, h5⟩ fun e => hq (congrArg Subtype.val e)
      · rfl
    have h5 := equation_uniq hn z.1.2.1 h4 h1 h2
    have h6 : IsEdge H z.1.1.1 := z.1.2
    simp only [ext, h6, dite_true] at h5
    funext i
    by_cases h7 : i = z.1
    · rw [h7]; exact h5
    · exact h3 i h7) hcard
  refine ⟨ext ω, fun p supp wit d pre post hp hpre hpost he => ?_⟩
  obtain ⟨f, hf⟩ := exists_fn K pre hpre
  obtain ⟨f', hf'⟩ := exists_fn K post hpost
  refine hω (⟨p, hp⟩, supp, wit, d, f, f') ?_
  simp only [Bad, Set.mem_ofPred_eq, hf, hf']
  exact he

end Events

end Et0l
