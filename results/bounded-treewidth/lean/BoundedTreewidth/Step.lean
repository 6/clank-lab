import BoundedTreewidth.Select
import BoundedTreewidth.Splits

/-!
# The weight of the pieces that arise from one split
-/

namespace BTW

open scoped ENNReal

variable {𝒢 : GClass}

/-! ### One split, combinatorially -/

/-- A decorated block with an automorphism. -/
structure Host (𝒢 : GClass) where
  V : Type
  fin : Fintype V
  K : SimpleGraph V
  col : V → Col 𝒢
  σ : K ≃g K
  hσ : ∀ v, col (σ v) = col v
  mem : 𝒢.mem K
  block : IsBlock K

attribute [instance] Host.fin

/-- `(c, y)` is the class of a piece with `q` terminals of a decorated block, with a number `y`
that is allowed by `P`. -/
def Itm (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) (q : ℕ) (x : (Σ n, PCl 𝒢 n q) × ℕ) : Prop :=
  ∃ (H : Host 𝒢) (U : Set H.V) (τ : Fin q → H.V), Function.Injective τ ∧
    (∀ v, v ∈ Set.range τ ↔ v ∈ nbr H.K U) ∧ P H U x.2 ∧ cls (pieceOn H.K H.col U τ) = x.1

/-- The total weight of these classes with `n` interior vertices. -/
noncomputable def Awt (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) (r γ : ℝ≥0∞) (q n : ℕ) : ℝ≥0∞ :=
  ∑' x : {x : (Σ n, PCl 𝒢 n q) × ℕ // Itm P q x ∧ x.1.1 = n}, x.1.1.2.wt r * γ ^ x.1.2

/-- Pieces with a split whose children are allowed by `P`. -/
def StepP (t b : ℕ) (Sz : ℕ → (Fin np → ℕ) → Prop) (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) :
    ∀ H : Host 𝒢, Set H.V → ℕ → Prop := fun H U y' =>
  ∃ (sp : Split H.K H.σ U np) (y : Fin np → ℕ), sp.S.ncard ≤ cS t ∧ sp.D.ncard ≤ b ∧
    (∀ i, (nbr H.K (sp.child i)).ncard ≤ b) ∧ Sz U.ncard (fun i => (sp.child i).ncard) ∧
    (∀ i, P H (sp.child i) (y i)) ∧ y' = sp.Y.ncard + ∑ i, y i

/-- The donor without the edges at the marked vertices, with new terminals: marked vertices, old
terminals, or nothing. -/
def modP {C : Type} {n k w : ℕ} (p : Piece C (Fin n) (Fin k)) (e : Fin w → Option (Fin n ⊕ Fin k)) :
    Piece C (Fin n) (Fin w) where
  G :=
    { Adj := fun a b => p.G.Adj a b ∧ (∀ z, e z ≠ some (.inl a)) ∧ ∀ z, e z ≠ some (.inl b)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => p.G.loopless.irrefl a h.1⟩ }
  att := fun u z => (∃ a, e z = some (.inl a) ∧ p.G.Adj u a) ∨ ∃ s, e z = some (.inr s) ∧ p.att u s
  col := p.col

/-- The classes that can be copied from a donor. -/
def SelD {k : ℕ} (c : Σ n, PCl 𝒢 n k) (w : ℕ) (x : Σ n, PCl 𝒢 n w) : Prop :=
  ∃ e : Fin w → Option (Fin c.1 ⊕ Fin k), Sel (modP c.2.out e) x

theorem X_selD {V : Type} [Fintype V] {K : SimpleGraph V} {σ : K ≃g K} {U : Set V} {l k w : ℕ}
    (col : V → Col 𝒢) (sp : Split K σ U l) (tc : Fin k → V)
    (htc : ∀ v, v ∈ Set.range tc ↔ v ∈ nbr K (sp.child sp.don)) (e : Fin w → V)
    (he : ∀ v, v ∈ Set.range e ↔ v ∈ sp.E ∨ v ∈ sp.F) :
    SelD (cls (pieceOn K col (sp.child sp.don) tc)) w (cls (pieceOn K col sp.X e)) := by
  classical
  set c := cls (pieceOn K col (sp.child sp.don) tc)
  obtain ⟨i⟩ : Nonempty (Piece.Iso (pieceOn K col (sp.child sp.don) tc) c.2.out) :=
    cls_eq.1 (cls_out c.2).symm
  have hdon : ∀ v, v ∈ sp.child sp.don ↔ v ∈ sp.P sp.don := fun v =>
    ⟨fun h => h.1, fun h => ⟨h, fun hY => sp.ne (sp.disj _ _ v h hY.1),
      fun hD => sp.ne (sp.disj _ _ v h hD.1)⟩⟩
  have hXd : ∀ v, v ∈ sp.X → v ∈ sp.child sp.don := fun v h => (hdon v).2 h.1
  have hXE : ∀ v, v ∈ sp.X → v ∉ sp.E := fun v h h' => sp.part_not_F h.2 h'.2
  let e' : Fin w → Option (Fin c.1 ⊕ Fin k) := fun z =>
    if h : e z ∈ sp.child sp.don then some (.inl (i.e ⟨e z, h⟩)) else
      if h' : ∃ s, tc s = e z then some (.inr h'.choose) else none
  have he1 : ∀ z (u : sp.child sp.don), e' z = some (.inl (i.e u)) ↔ e z = u := by
    intro z u
    simp only [e']
    split_ifs with h h'
    · constructor
      · intro h1
        have := i.e.injective (Sum.inl_injective (Option.some_injective _ h1))
        exact congrArg Subtype.val this
      · intro h1
        have : (⟨e z, h⟩ : sp.child sp.don) = u := Subtype.ext h1
        rw [this]
    · exact ⟨fun h1 => by simp at h1, fun h1 => (h (h1 ▸ u.2)).elim⟩
    · exact ⟨fun h1 => by simp at h1, fun h1 => (h (h1 ▸ u.2)).elim⟩
  have hnE : ∀ (u : sp.child sp.don), u.1 ∉ sp.E ↔ ∀ z, e' z ≠ some (.inl (i.e u)) := by
    intro u
    constructor
    · intro h z hz
      rw [he1] at hz
      rcases (he _).1 ⟨z, hz⟩ with h1 | h1
      · exact h h1
      · exact sp.part_not_F u.2.1 h1
    · intro h hE
      obtain ⟨z, hz⟩ := (he _).2 (.inl hE)
      exact h z ((he1 z u).2 hz)
  have hatt : ∀ (u : sp.child sp.don) z, K.Adj u (e z) ↔ (modP c.2.out e').att (i.e u) z := by
    intro u z
    constructor
    · intro h
      by_cases h1 : e z ∈ sp.child sp.don
      · exact .inl ⟨i.e ⟨e z, h1⟩, (he1 z _).2 rfl, (i.adj u ⟨e z, h1⟩).1 h⟩
      · have h2 : ∃ s, tc s = e z := (htc _).2 ⟨h1, u, u.2, h⟩
        refine .inr ⟨h2.choose, by simp only [e', h1, h2, dite_true, dite_false], ?_⟩
        refine (i.att u _).1 ?_
        change K.Adj u (tc _)
        rw [h2.choose_spec]; exact h
    · rintro (⟨a, ha, h⟩ | ⟨s, hs, h⟩)
      · obtain ⟨a, rfl⟩ := i.e.surjective a
        rw [(he1 z a).1 ha]
        exact (i.adj u a).2 h
      · by_cases h1 : e z ∈ sp.child sp.don
        · simp [e', h1] at hs
        · by_cases h2 : ∃ s, tc s = e z
          · simp only [e', h1, h2, dite_true, dite_false, Option.some.injEq, Sum.inr.injEq] at hs
            subst hs
            have := (i.att u _).2 h
            change K.Adj u (tc _) at this
            rwa [h2.choose_spec] at this
          · simp [e', h1, h2] at hs
  refine ⟨e', {a | (i.e.symm a).1 ∈ sp.X}, ?_, ?_⟩
  · intro a ha b hab
    obtain ⟨a, rfl⟩ := i.e.surjective a
    obtain ⟨b, rfl⟩ := i.e.surjective b
    have ha : a.1 ∈ sp.X := by
      have h : (i.e.symm (i.e a)).1 ∈ sp.X := ha
      rwa [Equiv.symm_apply_apply] at h
    change (i.e.symm (i.e b)).1 ∈ sp.X
    rw [Equiv.symm_apply_apply]
    exact sp.X_closed ha ((i.adj a b).2 hab.1) b.2.1 ((hnE b).2 hab.2.2)
  · refine cls_eq.2 ⟨Piece.Iso.symm ⟨⟨fun x => ⟨i.e ⟨x.1, hXd _ x.2⟩, by
        change (i.e.symm (i.e _)).1 ∈ sp.X
        rw [Equiv.symm_apply_apply]; exact x.2⟩, fun a => ⟨(i.e.symm a.1).1, a.2⟩,
          fun x => by simp, fun a => by simp⟩, ?_, ?_, ?_⟩⟩
    · intro x y
      have hx := (hnE ⟨x.1, hXd _ x.2⟩).1 (hXE _ x.2)
      have hy := (hnE ⟨y.1, hXd _ y.2⟩).1 (hXE _ y.2)
      exact (i.adj ⟨x.1, hXd _ x.2⟩ ⟨y.1, hXd _ y.2⟩).trans ⟨fun h => ⟨h, hx, hy⟩, fun h => h.1⟩
    · exact fun x z => hatt ⟨x.1, hXd _ x.2⟩ z
    · exact fun x => i.col ⟨x.1, hXd _ x.2⟩

/-- The finite part of the local data. -/
abbrev Sk (q M b W : ℕ) : Type :=
  Σ (m : Fin (M + 1)) (k : Fin np → Fin (b + 1)) (w : Fin (W + 1)),
    SimpleGraph (Fin m) × (Fin m → Fin q → Prop) × (∀ i, Fin (k i) → Fin q ⊕ Fin m) ×
      (Fin w → Option (Fin q ⊕ Fin m)) × Fin np

variable {q M b W : ℕ}

def Sk.k (s : Sk q M b W) (i : Fin np) : ℕ := s.2.1 i
def Sk.w (s : Sk q M b W) : ℕ := s.2.2.1
def Sk.don (s : Sk q M b W) : Fin np := s.2.2.2.2.2.2.2

def Sk.loc (s : Sk q M b W) (col : Fin s.1 → Col 𝒢) : Local (Col 𝒢) q np where
  m := s.1
  col := col
  G := s.2.2.2.1
  att := s.2.2.2.2.1
  k := s.k
  nm := s.2.2.2.2.2.1
  w := s.w
  tb := s.2.2.2.2.2.2.1

/-- The data that determine the class of a piece with a split. -/
abbrev Dat (𝒢 : GClass) (q M b W : ℕ) : Type :=
  Σ s : Sk q M b W, (Fin s.1 → Col 𝒢) × (Σ _ : ∀ i, (Σ n, PCl 𝒢 n (s.k i)) × ℕ, Σ n, PCl 𝒢 n s.w)

/-- The class and the number of copied vertices. -/
noncomputable def Dat.out (d : Dat 𝒢 q M b W) : (Σ n, PCl 𝒢 n q) × ℕ :=
  (cls (glue (d.1.loc d.2.1) (fun i => (d.2.2.1 i).1.2.out) d.2.2.2.2.out),
    d.2.2.2.1 + ∑ i, (d.2.2.1 i).2)

/-- Data that come from a split whose children are allowed by `P`. -/
def Dat.Ok (Sz : ℕ → (Fin np → ℕ) → Prop) (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) (N : ℕ)
    (d : Dat 𝒢 q M b W) : Prop :=
  (∀ i, Itm P (d.1.k i) (d.2.2.1 i)) ∧ (∀ i, (d.2.2.1 i).1.1 ≤ N) ∧
    Sz N (fun i => (d.2.2.1 i).1.1) ∧ SelD (d.2.2.1 d.1.don).1 d.1.w d.2.2.2

theorem glue_wt {l : ℕ} (d : Local (Col 𝒢) q l) {Us : Fin l → Type} {X : Type}
    [∀ i, Fintype (Us i)] [Fintype X] (p : ∀ i, Piece (Col 𝒢) (Us i) (Fin (d.k i)))
    (x : Piece (Col 𝒢) X (Fin d.w)) (r : ℝ≥0∞) :
    (glue d p x).wt r = (∏ a, r ^ (d.col a).size) * ((∏ i, (p i).wt r) * x.wt r) := by
  simp only [Piece.wt, Fintype.prod_sum_type, Fintype.prod_sigma]
  rfl

theorem exists_names {V : Type} [Finite V] (A : Set V) : ∃ s : Fin A.ncard → V,
    Function.Injective s ∧ ∀ v, v ∈ Set.range s ↔ v ∈ A := by
  have : Finite A := inferInstance
  let e : A ≃ Fin A.ncard := Finite.equivFinOfCardEq rfl
  refine ⟨fun x => (e.symm x).1, fun x y h => e.symm.injective (Subtype.ext h), fun v => ?_⟩
  exact ⟨by rintro ⟨x, rfl⟩; exact (e.symm x).2, fun h => ⟨e ⟨v, h⟩, by simp⟩⟩

/-- Every piece with a split arises from data. -/
theorem exists_dat {t : ℕ} {Sz : ℕ → (Fin np → ℕ) → Prop} {P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop}
    (hq : q ≤ b) (hM : cS t + b ≤ M) (hW : 2 * (b + cS t) ≤ W) {x : (Σ n, PCl 𝒢 n q) × ℕ}
    (hx : Itm (StepP t b Sz P) q x) : ∃ d : Dat 𝒢 q M b W, d.Ok Sz P x.1.1 ∧ d.out = x := by
  classical
  obtain ⟨H, U, τ, hτ, hτr, ⟨sp, y, hS, hD, hT, hSz, hP, hy⟩, hc⟩ := hx
  obtain ⟨s, hs, hsr⟩ := exists_names (sp.S ∪ sp.D)
  choose tc htc htcr using fun i => exists_names (nbr H.K (sp.child i))
  obtain ⟨e, -, her⟩ := exists_names (sp.E ∪ sp.F)
  have hmM : (sp.S ∪ sp.D).ncard < M + 1 := by
    have := Set.ncard_union_le sp.S sp.D
    omega
  have hTU : (nbr H.K U).ncard = q := by
    have h1 : nbr H.K U = Set.range τ := Set.ext fun v => (hτr v).symm
    rw [h1, ← Set.image_univ, Set.ncard_image_of_injective _ hτ, Set.ncard_univ]
    simp
  have hF : sp.F.ncard ≤ b + cS t := (Set.ncard_union_le _ _).trans (by omega)
  have hE : sp.E.ncard ≤ sp.F.ncard :=
    Set.ncard_le_ncard_of_injOn H.σ (fun v hv => hv.2) H.σ.injective.injOn (Set.toFinite _)
  have hwW : (sp.E ∪ sp.F).ncard < W + 1 := by
    have := Set.ncard_union_le sp.E sp.F
    omega
  -- names
  have hname : ∀ v, v ∈ sp.F ∨ v ∈ sp.D → ∃ z, Sum.elim τ s z = v := by
    rintro v ((h | h) | h)
    · obtain ⟨z, hz⟩ := (hτr v).2 h; exact ⟨.inl z, hz⟩
    · obtain ⟨z, hz⟩ := (hsr v).2 (.inl h); exact ⟨.inr z, hz⟩
    · obtain ⟨z, hz⟩ := (hsr v).2 (.inr h); exact ⟨.inr z, hz⟩
  have hinj : Function.Injective (Sum.elim τ s) := by
    refine Function.Injective.sumElim hτ hs fun a b hab => ?_
    exact ((hτr _).1 ⟨a, rfl⟩).1 (hab ▸ sp.S_or_D_sub ((hsr _).1 ⟨b, rfl⟩))
  choose nm hnm using fun i (z : Fin (nbr H.K (sp.child i)).ncard) =>
    hname (tc i z) (sp.child_nbr ((htcr i _).1 ⟨z, rfl⟩))
  let tb : Fin (sp.E ∪ sp.F).ncard → Option (Fin q ⊕ Fin (sp.S ∪ sp.D).ncard) := fun z =>
    if h : ∃ y, Sum.elim τ s y = H.σ (e z) then some h.choose else none
  let sk : Sk q M b W := ⟨⟨_, hmM⟩, fun i => ⟨_, Nat.lt_succ_of_le (hT i)⟩, ⟨_, hwW⟩,
    H.K.comap s, fun a x => H.K.Adj (s a) (τ x), nm, tb, sp.don⟩
  let ch : ∀ i, (Σ n, PCl 𝒢 n (sk.k i)) × ℕ := fun i =>
    (cls (pieceOn H.K H.col (sp.child i) (tc i)), y i)
  let X : Σ n, PCl 𝒢 n sk.w := cls (pieceOn H.K H.col sp.X e)
  let col : Fin sk.1 → Col 𝒢 := fun a => H.col (s a)
  have hrec : Records H.col τ sp (sk.loc col) s tc e :=
    { s_inj := hs
      s_range := hsr
      col_eq := fun _ => rfl
      adj_iff := fun _ _ => Iff.rfl
      att_iff := fun _ _ => Iff.rfl
      tc_range := htcr
      nm_eq := hnm
      e_range := her
      tb_iff := fun z y => by
        change tb z = some y ↔ _
        simp only [tb]
        split_ifs with h
        · constructor
          · intro h1
            rw [← Option.some_injective _ h1]; exact h.choose_spec.symm
          · intro h1
            exact congrArg some (hinj (h.choose_spec.trans h1))
        · exact ⟨fun h1 => by simp at h1, fun h1 => (h ⟨y, h1.symm⟩).elim⟩ }
  have hN : x.1.1 = U.ncard := by rw [← hc]; rfl
  refine ⟨⟨sk, col, ch, X⟩, ⟨fun i => ⟨H, sp.child i, tc i, htc i, htcr i, hP i, rfl⟩, fun i => ?_,
    ?_, X_selD H.col sp (tc sp.don) (htcr sp.don) e her⟩, ?_⟩
  · rw [hN]
    exact Set.ncard_le_ncard (fun v hv => sp.P_sub i hv.1) (Set.toFinite _)
  · rw [hN]; exact hSz
  · refine Prod.ext ?_ ?_
    · rw [← hc]
      refine cls_eq.2 ?_
      obtain ⟨i⟩ := split_glue (d := sk.loc col) H.hσ hτ hτr hrec
      obtain ⟨j⟩ := glue_congr (sk.loc col)
        (p := fun i => (ch i).1.2.out) (p' := fun i => pieceOn H.K H.col (sp.child i) (tc i))
        (x := X.2.out) (x' := pieceOn H.K H.col sp.X e)
        (fun i => cls_eq.1 (cls_out _)) (cls_eq.1 (cls_out _))
      exact ⟨j.trans i⟩
    · rw [hy, ← sp.card_X]
      rfl

theorem Dat.wt_eq (d : Dat 𝒢 q M b W) (r : ℝ≥0∞) : d.out.1.2.wt r =
    (∏ a, r ^ (d.2.1 a).size) * ((∏ i, (d.2.2.1 i).1.2.wt r) * d.2.2.2.2.wt r) := by
  have h : ∀ {n q : ℕ} (c : PCl 𝒢 n q), c.wt r = c.out.wt r := fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  refine (cls_wt _ r).trans ((glue_wt (d.1.loc d.2.1) (fun i => (d.2.2.1 i).1.2.out)
    d.2.2.2.2.out r).trans ?_)
  rw [h d.2.2.2.2, Finset.prod_congr rfl fun i _ => h (d.2.2.1 i).1.2]
  rfl

/-! ### Counting -/

theorem tsum_ite' {α : Type} (p : α → Prop) [DecidablePred p] (f : α → ℝ≥0∞) :
    ∑' x, (if p x then f x else 0) = ∑' x : {x // p x}, f x.1 :=
  (tsum_congr fun x => by simp [Set.indicator]).trans (tsum_subtype {x | p x} f).symm

theorem tsum_pi_prod : ∀ {l : ℕ} {β : Fin l → Type} (g : ∀ i, β i → ℝ≥0∞),
    ∑' f : (∀ i, β i), ∏ i, g i (f i) = ∏ i, ∑' x, g i x := by
  intro l
  induction l with
  | zero => intro β g; simp
  | succ l ih =>
    intro β g
    rw [← (Fin.consEquiv β).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← ih,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The selection bound, also for an empty donor. -/
theorem selection' {𝒢 : GClass} (h : ExpCount 𝒢) {ρ : ℝ≥0∞} (hρ : ρ < 1) (Q : ℕ) :
    ∃ α L : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ L ∧ ∀ q ≤ Q, ∀ N : ℕ,
      ∀ p : Piece (Col 𝒢) (Fin N) (Fin q), 𝒢.mem p.G →
        ∑' c : {c // Sel p c}, c.1.2.wt ρ ≤ ENNReal.ofReal (Real.exp (L * (N : ℝ) ^ α)) := by
  obtain ⟨α, L, h1, h2, h3, h4⟩ := selection h hρ Q
  refine ⟨α, L, h1, h2, h3, fun q hq N p hp => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hs : Subsingleton {c // Sel p c} := by
      refine ⟨fun ⟨c, X, _, hc⟩ ⟨c', X', _, hc'⟩ => Subtype.ext ?_⟩
      change c = c'
      rw [← hc, ← hc']
      have : X = X' := Subsingleton.elim _ _
      rw [this]
    rcases isEmpty_or_nonempty {c // Sel p c} with he | ⟨⟨c₀⟩⟩
    · simp
    · rw [tsum_eq_single c₀ fun c hc => (hc (Subsingleton.elim _ _)).elim, PCl.wt_eq]
      refine (pow_le_one' hρ.le _).trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  · exact h4 q hq N hN p hp

theorem selD_le {𝒢 : GClass} {ρ : ℝ≥0∞} {α L : ℝ} {W : ℕ} (hsel : ∀ q ≤ W, ∀ N : ℕ,
      ∀ p : Piece (Col 𝒢) (Fin N) (Fin q), 𝒢.mem p.G →
        ∑' c : {c // Sel p c}, c.1.2.wt ρ ≤ ENNReal.ofReal (Real.exp (L * (N : ℝ) ^ α)))
    {k w : ℕ} (hw : w ≤ W) (c : Σ n, PCl 𝒢 n k) (hc : 𝒢.mem c.2.out.G) :
    ∑' x : {x // SelD c w x}, x.1.2.wt ρ ≤
      ((c.1 + k + 1 : ℕ) : ℝ≥0∞) ^ W * ENNReal.ofReal (Real.exp (L * (c.1 : ℝ) ^ α)) := by
  classical
  choose e he using fun x : {x // SelD c w x} => x.2
  let F : {x // SelD c w x} → Σ e : Fin w → Option (Fin c.1 ⊕ Fin k),
      {x // Sel (modP c.2.out e) x} := fun x => ⟨e x, x.1, he x⟩
  have hF : Function.Injective F := by
    intro x x' h
    have key : ∀ (y y' : Σ e : Fin w → Option (Fin c.1 ⊕ Fin k), {x // Sel (modP c.2.out e) x}),
        y = y' → y.2.1 = y'.2.1 := by rintro y _ rfl; rfl
    exact Subtype.ext (key _ _ h)
  calc ∑' x : {x // SelD c w x}, x.1.2.wt ρ
      ≤ ∑' y : Σ e : Fin w → Option (Fin c.1 ⊕ Fin k), {x // Sel (modP c.2.out e) x},
          y.2.1.2.wt ρ := ENNReal.tsum_comp_le_tsum_of_injective hF
            fun y : Σ e : Fin w → Option (Fin c.1 ⊕ Fin k), {x // Sel (modP c.2.out e) x} =>
              y.2.1.2.wt ρ
    _ = ∑ e : Fin w → Option (Fin c.1 ⊕ Fin k),
          ∑' x : {x // Sel (modP c.2.out e) x}, x.1.2.wt ρ := by
        rw [ENNReal.tsum_sigma' (fun y : Σ e : Fin w → Option (Fin c.1 ⊕ Fin k),
          {x // Sel (modP c.2.out e) x} => y.2.1.2.wt ρ), tsum_fintype]
    _ ≤ ∑ _e : Fin w → Option (Fin c.1 ⊕ Fin k),
          ENNReal.ofReal (Real.exp (L * (c.1 : ℝ) ^ α)) := Finset.sum_le_sum fun e _ =>
        hsel w hw _ _ (𝒢.of_embed (Function.Embedding.refl _) (fun _ _ h => h.1) hc)
    _ = ((c.1 + k + 1 : ℕ) : ℝ≥0∞) ^ w * ENNReal.ofReal (Real.exp (L * (c.1 : ℝ) ^ α)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
    _ ≤ _ := by
        gcongr
        exact_mod_cast (by omega : 1 ≤ c.1 + k + 1)

theorem Itm.mem {P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop} {x : (Σ n, PCl 𝒢 n q) × ℕ}
    (h : Itm P q x) : 𝒢.mem x.1.2.out.G := by
  obtain ⟨H, U, τ, -, -, -, hc⟩ := h
  obtain ⟨i⟩ : Nonempty (Piece.Iso x.1.2.out (pieceOn H.K H.col U τ)) :=
    cls_eq.1 ((cls_out _).trans hc.symm)
  exact 𝒢.of_embed (i.e.toEmbedding.trans (Function.Embedding.subtype _))
    (fun a b h => (i.adj a b).1 h) H.mem

/-- The sum over the children for a fixed skeleton. -/
theorem children_le (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) (Sz : ℕ → (Fin np → ℕ) → Prop)
    (r γ : ℝ≥0∞) (N b : ℕ) (k : Fin np → ℕ) (hk : ∀ i, k i ≤ b) :
    ∑' ch : {ch : ∀ i, (Σ n, PCl 𝒢 n (k i)) × ℕ // (∀ i, Itm P (k i) (ch i)) ∧
        (∀ i, (ch i).1.1 ≤ N) ∧ Sz N fun i => (ch i).1.1},
      ∏ i, ((ch.1 i).1.2.wt r * γ ^ (ch.1 i).2) ≤
    ∑' n : {n : Fin np → ℕ // (∀ i, n i ≤ N) ∧ Sz N n},
      ∏ i, ∑ q ∈ Finset.range (b + 1), Awt P r γ q (n.1 i) := by
  classical
  let G : ∀ i, (Σ n, PCl 𝒢 n (k i)) × ℕ → ℕ → ℝ≥0∞ := fun i x n =>
    if Itm P (k i) x ∧ x.1.1 = n then x.1.2.wt r * γ ^ x.2 else 0
  have hA : ∀ i n, ∑' x, G i x n = Awt P r γ (k i) n := fun i n => by
    exact tsum_ite' (fun x => Itm P (k i) x ∧ x.1.1 = n) fun x => x.1.2.wt r * γ ^ x.2
  calc _ ≤ ∑' ch : {ch : ∀ i, (Σ n, PCl 𝒢 n (k i)) × ℕ // (∀ i, Itm P (k i) (ch i)) ∧
        (∀ i, (ch i).1.1 ≤ N) ∧ Sz N fun i => (ch i).1.1},
      ∑' n : {n : Fin np → ℕ // (∀ i, n i ≤ N) ∧ Sz N n}, ∏ i, G i (ch.1 i) (n.1 i) := by
        refine ENNReal.tsum_le_tsum fun ch => ?_
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ⟨fun i => (ch.1 i).1.1, ch.2.2⟩)
        exact Finset.prod_congr rfl fun i _ => (ite_eq_left ⟨ch.2.1 i, rfl⟩).symm
    _ ≤ ∑' ch : ∀ i, (Σ n, PCl 𝒢 n (k i)) × ℕ,
        ∑' n : {n : Fin np → ℕ // (∀ i, n i ≤ N) ∧ Sz N n}, ∏ i, G i (ch i) (n.1 i) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun ch : ∀ i, (Σ n, PCl 𝒢 n (k i)) × ℕ =>
            ∑' n : {n : Fin np → ℕ // (∀ i, n i ≤ N) ∧ Sz N n}, ∏ i, G i (ch i) (n.1 i)
    _ = ∑' n : {n : Fin np → ℕ // (∀ i, n i ≤ N) ∧ Sz N n}, ∏ i, Awt P r γ (k i) (n.1 i) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun n => ?_
        rw [tsum_pi_prod fun i x => G i x (n.1 i)]
        exact Finset.prod_congr rfl fun i _ => hA i _
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun n => Finset.prod_le_prod fun i _ => ?_
        exact Finset.single_le_sum (f := fun q => Awt P r γ q (n.1 i)) (fun _ _ => zero_le)
          (Finset.mem_range.2 (by have := hk i; omega))

/-- **One split.** The pieces that arise by one split weigh at most a subexponential factor times
the weights of the children. -/
theorem step_le {𝒢 : GClass} (h : ExpCount 𝒢) (t b : ℕ) {r γ : ℝ≥0∞} (hγ : 1 ≤ γ)
    (hρ : r * γ < 1) (hR : ∑' c : Col 𝒢, r ^ c.size ≠ ⊤) :
    ∃ (α L : ℝ) (C W : ℕ), 0 < α ∧ α < 1 ∧ 0 ≤ L ∧
      ∀ (P : ∀ H : Host 𝒢, Set H.V → ℕ → Prop) (Sz : ℕ → (Fin np → ℕ) → Prop) (q N : ℕ), q ≤ b →
        Awt (StepP t b Sz P) r γ q N ≤
          C * ((N + b + 1 : ℕ) : ℝ≥0∞) ^ W * ENNReal.ofReal (Real.exp (L * (N : ℝ) ^ α)) *
            ∑' n : {n : Fin np → ℕ // (∀ i, n i ≤ N) ∧ Sz N n},
              ∏ i, ∑ q ∈ Finset.range (b + 1), Awt P r γ q (n.1 i) := by
  classical
  let M := cS t + b
  let W := 2 * (b + cS t)
  obtain ⟨α, L, h1, h2, h3, hsel⟩ := selection' h hρ W
  -- constants
  let R : ℝ≥0∞ := max 1 (∑' c : Col 𝒢, r ^ c.size)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRt : R ≠ ⊤ := by simp only [R]; exact (max_lt ENNReal.one_lt_top hR.lt_top).ne
  have hft : ∀ q, Fintype (Sk q M b W) := fun q => Fintype.ofFinite _
  let c₀ : ℝ≥0∞ := (∑ q ∈ Finset.range (b + 1), Fintype.card (Sk q M b W) : ℕ) * R ^ M
  have hc₀ : c₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hRt)
  obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt hc₀
  refine ⟨α, L, C, W, h1, h2, h3, fun P Sz q N hq => ?_⟩
  set B := ∑' n : {n : Fin np → ℕ // (∀ i, n i ≤ N) ∧ Sz N n},
    ∏ i, ∑ q ∈ Finset.range (b + 1), Awt P r γ q (n.1 i) with hB
  set S₀ : ℝ≥0∞ := ((N + b + 1 : ℕ) : ℝ≥0∞) ^ W * ENNReal.ofReal (Real.exp (L * (N : ℝ) ^ α))
    with hS₀
  -- choose data
  choose d hd hdo using fun x : {x : (Σ n, PCl 𝒢 n q) × ℕ // Itm (StepP t b Sz P) q x ∧ x.1.1 = N} =>
    exists_dat (M := M) (W := W) hq le_rfl le_rfl x.2.1
  have hdN : ∀ x, (d x).Ok Sz P N := fun x => by have := hd x; rwa [x.2.2] at this
  have hinj : Function.Injective fun x => (⟨d x, hdN x⟩ : {d : Dat 𝒢 q M b W // d.Ok Sz P N}) := by
    intro x x' hxx
    have h4 : d x = d x' := congrArg Subtype.val hxx
    exact Subtype.ext (by rw [← hdo x, ← hdo x', h4])
  let w : Dat 𝒢 q M b W → ℝ≥0∞ := fun d => (∏ a, r ^ (d.2.1 a).size) *
    ((∏ i, ((d.2.2.1 i).1.2.wt r * γ ^ (d.2.2.1 i).2)) * d.2.2.2.2.wt (r * γ))
  have hw : ∀ d : Dat 𝒢 q M b W, d.out.1.2.wt r * γ ^ d.out.2 ≤ w d := by
    intro d
    rw [Dat.wt_eq]
    have h4 : γ ^ d.out.2 = γ ^ d.2.2.2.1 * ∏ i, γ ^ (d.2.2.1 i).2 := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; rfl
    have h5 : d.2.2.2.2.wt r * γ ^ d.2.2.2.1 ≤ d.2.2.2.2.wt (r * γ) := by
      rw [PCl.wt_eq, PCl.wt_eq, mul_pow]
      refine mul_le_mul' le_rfl (pow_le_pow_right₀ hγ ?_)
      have h6 : ∀ {n q : ℕ} (c : PCl 𝒢 n q), n ≤ c.total := by
        intro n q c
        induction c using Quotient.inductionOn with
        | h p =>
          change n ≤ ∑ u, (p.col u).size
          calc n = ∑ _u : Fin n, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun u _ => Col.one_le_size _
      exact h6 _
    calc _ = (∏ a, r ^ (d.2.1 a).size) * ((∏ i, ((d.2.2.1 i).1.2.wt r * γ ^ (d.2.2.1 i).2)) *
          (d.2.2.2.2.wt r * γ ^ d.2.2.2.1)) := by
          rw [h4, Finset.prod_mul_distrib]; ring
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl h5)
  -- the sum for a fixed skeleton
  have hsk : ∀ s : Sk q M b W, ∑' z : (Fin s.1 → Col 𝒢) ×
      (Σ _ : ∀ i, (Σ n, PCl 𝒢 n (s.k i)) × ℕ, Σ n, PCl 𝒢 n s.w),
      (if Dat.Ok Sz P N ⟨s, z⟩ then w ⟨s, z⟩ else 0) ≤ R ^ M * (B * S₀) := by
    intro s
    rw [ENNReal.tsum_prod']
    have h4 : ∀ col : Fin s.1 → Col 𝒢, ∑' z : (Σ _ : ∀ i, (Σ n, PCl 𝒢 n (s.k i)) × ℕ,
        Σ n, PCl 𝒢 n s.w), (if Dat.Ok Sz P N ⟨s, col, z⟩ then w ⟨s, col, z⟩ else 0) ≤
        (∏ a, r ^ (col a).size) * (B * S₀) := by
      intro col
      rw [ENNReal.tsum_sigma']
      have h5 : ∀ ch : ∀ i, (Σ n, PCl 𝒢 n (s.k i)) × ℕ, ∑' x : Σ n, PCl 𝒢 n s.w,
          (if Dat.Ok Sz P N ⟨s, col, ch, x⟩ then w ⟨s, col, ch, x⟩ else 0) ≤
          (∏ a, r ^ (col a).size) * ((if (∀ i, Itm P (s.k i) (ch i)) ∧
            (∀ i, (ch i).1.1 ≤ N) ∧ Sz N (fun i => (ch i).1.1) then
              ∏ i, ((ch i).1.2.wt r * γ ^ (ch i).2) else 0) * S₀) := by
        intro ch
        split_ifs with hch
        · have h6 : ∀ x : Σ n, PCl 𝒢 n s.w,
              (if Dat.Ok Sz P N ⟨s, col, ch, x⟩ then w ⟨s, col, ch, x⟩ else 0) =
              ((∏ a, r ^ (col a).size) * ∏ i, ((ch i).1.2.wt r * γ ^ (ch i).2)) *
                (if SelD (ch s.don).1 s.w x then x.2.wt (r * γ) else 0) := by
            intro x
            by_cases hx : SelD (ch s.don).1 s.w x
            · rw [ite_eq_left hx, ite_eq_left (show Dat.Ok Sz P N ⟨s, col, ch, x⟩ from
                ⟨hch.1, hch.2.1, hch.2.2, hx⟩)]
              simp only [w]; ring
            · rw [ite_eq_right hx, ite_eq_right fun h : Dat.Ok Sz P N ⟨s, col, ch, x⟩ => hx h.2.2.2,
                mul_zero]
          rw [tsum_congr h6, ENNReal.tsum_mul_left, mul_assoc]
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
          have h7 : ∑' x : Σ n, PCl 𝒢 n s.w, (if SelD (ch s.don).1 s.w x then x.2.wt (r * γ) else 0)
              = ∑' x : {x // SelD (ch s.don).1 s.w x}, x.1.2.wt (r * γ) :=
            tsum_ite' (fun x => SelD (ch s.don).1 s.w x) fun x => x.2.wt (r * γ)
          rw [h7]
          refine (selD_le hsel (Nat.lt_succ_iff.1 s.2.2.1.2) _ (hch.1 s.don).mem).trans ?_
          have h8 : (ch s.don).1.1 ≤ N := hch.2.1 _
          have h9 : s.k s.don ≤ b := Nat.lt_succ_iff.1 (s.2.1 s.don).2
          simp only [hS₀]
          gcongr
        · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun x => ite_eq_right fun h => hch ?_) zero_le
          exact ⟨h.1, h.2.1, h.2.2.1⟩
      refine (ENNReal.tsum_le_tsum h5).trans ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
      refine le_trans (le_of_eq ?_) (children_le P Sz r γ N b s.k
        fun i => Nat.lt_succ_iff.1 (s.2.1 i).2)
      exact tsum_ite' (fun ch : ∀ i, (Σ n, PCl 𝒢 n (s.k i)) × ℕ => (∀ i, Itm P (s.k i) (ch i)) ∧
        (∀ i, (ch i).1.1 ≤ N) ∧ Sz N fun i => (ch i).1.1)
        fun ch => ∏ i, ((ch i).1.2.wt r * γ ^ (ch i).2)
    refine (ENNReal.tsum_le_tsum h4).trans ?_
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul' ((tsum_prod_pow (fun c : Col 𝒢 => r ^ c.size) s.1).le.trans ?_) le_rfl
    calc (∑' c : Col 𝒢, r ^ c.size) ^ (s.1 : ℕ) ≤ R ^ (s.1 : ℕ) :=
          pow_le_pow_left' (le_max_right _ _) _
      _ ≤ R ^ M := pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.1 s.1.2)
  calc Awt (StepP t b Sz P) r γ q N
      ≤ ∑' x : {x : (Σ n, PCl 𝒢 n q) × ℕ // Itm (StepP t b Sz P) q x ∧ x.1.1 = N},
          (fun d : {d : Dat 𝒢 q M b W // d.Ok Sz P N} => w d.1) ⟨d x, hdN x⟩ := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        have := hw (d x)
        rwa [hdo] at this
    _ ≤ ∑' d : {d : Dat 𝒢 q M b W // d.Ok Sz P N}, w d.1 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          fun d : {d : Dat 𝒢 q M b W // d.Ok Sz P N} => w d.1
    _ = ∑' d : Dat 𝒢 q M b W, if d.Ok Sz P N then w d else 0 :=
        (tsum_ite' (fun d : Dat 𝒢 q M b W => d.Ok Sz P N) w).symm
    _ = ∑ s : Sk q M b W, ∑' z : (Fin s.1 → Col 𝒢) ×
          (Σ _ : ∀ i, (Σ n, PCl 𝒢 n (s.k i)) × ℕ, Σ n, PCl 𝒢 n s.w),
          (if Dat.Ok Sz P N ⟨s, z⟩ then w ⟨s, z⟩ else 0) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
    _ ≤ ∑ _s : Sk q M b W, R ^ M * (B * S₀) := Finset.sum_le_sum fun s _ => hsk s
    _ = (Fintype.card (Sk q M b W) * R ^ M) * (B * S₀) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
    _ ≤ C * (B * S₀) := by
        refine mul_le_mul' (le_trans ?_ hC.le) le_rfl
        refine mul_le_mul' (Nat.cast_le.2 ?_) le_rfl
        exact Finset.single_le_sum (f := fun q => Fintype.card (Sk q M b W))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    _ = _ := by rw [hS₀]; ring

end BTW
