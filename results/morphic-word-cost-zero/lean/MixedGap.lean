import Challenge

namespace MorphicWordCost

universe u

variable {A : Type u}

/-- Every letter of a word lies in the polynomial alphabet. -/
def AllPolynomial (P : A → Prop) (w : List A) : Prop :=
  ∀ a ∈ w, P a

theorem allPolynomial_append {P : A → Prop} {x y : List A} :
    AllPolynomial P (x ++ y) ↔ AllPolynomial P x ∧ AllPolynomial P y := by
  simp only [AllPolynomial, List.mem_append]
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨hx, hy⟩ a (ha | ha)
    · exact hx a ha
    · exact hy a ha

theorem allPolynomial_flatMap {P : A → Prop} {T : A → List A}
    (hT : ∀ a, AllPolynomial P (T a) ↔ P a) (w : List A) :
    AllPolynomial P (w.flatMap T) ↔ AllPolynomial P w := by
  induction w with
  | nil => simp [AllPolynomial]
  | cons a w ih =>
    rw [List.flatMap_cons, allPolynomial_append, hT, ih]
    simp [AllPolynomial]

private theorem splitBeforeLast {x y middle : List A} {b : A}
    (hy : y ≠ []) (h : x ++ y = middle ++ [b]) :
    ∃ tail, middle = x ++ tail ∧ y = tail ++ [b] := by
  rcases List.append_eq_append_iff.mp h with h | ⟨extra, hx, he⟩
  · exact h
  · rcases List.singleton_eq_append_iff.mp he with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨[], by simpa using hx.symm, rfl⟩
    · exact (hy rfl).elim

/-- Locate the child containing the first nonpolynomial leaf of a prefix. -/
private theorem markedPrefix_flatMap {P : A → Prop} {T : A → List A}
    (hT : ∀ a, AllPolynomial P (T a) ↔ P a) {b : A} (hb : ¬ P b)
    {children initial : List A}
    (hp : AllPolynomial P initial) (h : initial ++ [b] <+: children.flatMap T) :
    ∃ (before : List A) (c : A) (after head : List A),
      children = before ++ c :: after ∧ AllPolynomial P before ∧ ¬ P c ∧
        initial = before.flatMap T ++ head ∧ head ++ [b] <+: T c := by
  induction children generalizing initial with
  | nil => simp at h
  | cons a children ih =>
    obtain ⟨rest, hrest⟩ := List.prefix_iff_exists_eq_append.mp h
    rw [List.flatMap_cons] at hrest
    rcases List.append_eq_append_iff.mp hrest with ⟨cross, hcross, htiles⟩ |
      ⟨inside, hinside, _⟩
    · by_cases hnil : cross = []
      · have htile : initial ++ [b] <+: T a := by
          exact List.prefix_iff_exists_eq_append.mpr ⟨[], by simpa [hnil] using hcross.symm⟩
        have ha : ¬ P a := fun ha =>
          hb ((hT a).2 ha b (htile.sublist.subset (by simp)))
        exact ⟨[], a, children, initial, rfl, by simp [AllPolynomial], ha, rfl, htile⟩
      · obtain ⟨tail, hprefix, htail⟩ := splitBeforeLast hnil hcross.symm
        have ha : P a := (hT a).mp
          (allPolynomial_append.mp (hprefix ▸ hp)).1
        have htailP : AllPolynomial P tail :=
          (allPolynomial_append.mp (hprefix ▸ hp)).2
        have htailPrefix : tail ++ [b] <+: children.flatMap T :=
          List.prefix_iff_exists_eq_append.mpr ⟨rest, by rw [htiles, htail]⟩
        obtain ⟨before, c, after, head, rfl, hbefore, hc, heq, hhead⟩ :=
          ih htailP htailPrefix
        refine ⟨a :: before, c, after, head, rfl, ?_, hc, ?_, hhead⟩
        · simpa [AllPolynomial] using And.intro ha hbefore
        · rw [hprefix, heq, List.flatMap_cons, List.append_assoc]
    · have htile : initial ++ [b] <+: T a :=
        List.prefix_iff_exists_eq_append.mpr ⟨inside, hinside⟩
      have ha : ¬ P a := fun ha =>
        hb ((hT a).2 ha b (htile.sublist.subset (by simp)))
      exact ⟨[], a, children, initial, rfl, by simp [AllPolynomial], ha, rfl, htile⟩

/-- The two marked leaves straddle consecutive nonpolynomial children. -/
def SiblingGap (P : A → Prop) (T : A → List A) (children : List A)
    (b : A) (gap : List A) (d : A) : Prop :=
  ∃ (leftChild rightChild : A) (between leftRun rightRun : List A),
    (leftChild :: between ++ [rightChild]) <:+: children ∧
    ¬ P leftChild ∧ ¬ P rightChild ∧ AllPolynomial P between ∧
    (b :: leftRun) <:+ T leftChild ∧ (rightRun ++ [d]) <+: T rightChild ∧
    AllPolynomial P leftRun ∧ AllPolynomial P rightRun ∧
    gap = leftRun ++ between.flatMap T ++ rightRun

/-- A gap either stays in a tile or splits into its two boundary runs
    and the images of the intervening polynomial siblings. -/
theorem gap_flatMap {P : A → Prop} {T : A → List A}
    (hT : ∀ a, AllPolynomial P (T a) ↔ P a)
    {b d : A} (hb : ¬ P b) (hd : ¬ P d) {gap children : List A}
    (hg : AllPolynomial P gap) (h : (b :: gap ++ [d]) <:+: children.flatMap T) :
    (∃ c ∈ children, ¬ P c ∧ (b :: gap ++ [d]) <:+: T c) ∨
      SiblingGap P T children b gap d := by
  induction children with
  | nil => simp at h
  | cons a children ih =>
    rw [List.flatMap_cons, List.infix_append_iff_ne_nil] at h
    rcases h with hin | hin | ⟨x, y, hx, hy, heq, hsuf, hpref⟩
    · exact Or.inl ⟨a, by simp, fun ha =>
        hb ((hT a).2 ha b (hin.sublist.subset (by simp))), hin⟩
    · rcases ih hin with ⟨c, hc, hpc, hin⟩ | hsplit
      · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, hpc, hin⟩
      · obtain ⟨l, r, mid, lrun, rrun, hinfix, hr⟩ := hsplit
        exact Or.inr ⟨l, r, mid, lrun, rrun, List.infix_cons hinfix, hr⟩
    · rcases List.cons_eq_append_iff.mp heq with ⟨rfl, _⟩ | ⟨leftRun, rfl, hrest⟩
      · exact (hx rfl).elim
      obtain ⟨initial, hgap, rfl⟩ := splitBeforeLast hy hrest.symm
      obtain ⟨hlP, hrP⟩ := allPolynomial_append.mp (hgap ▸ hg)
      obtain ⟨between, rightChild, after, rightRun, hchildren, hbetween, hright,
        he, hrightRun⟩ := markedPrefix_flatMap hT hd hrP hpref
      have hrightP : AllPolynomial P rightRun :=
        (allPolynomial_append.mp (he ▸ hrP)).2
      have ha : ¬ P a := fun ha => hb ((hT a).2 ha b (hsuf.sublist.subset (by simp)))
      refine Or.inr ⟨a, rightChild, between, leftRun, rightRun, ?_, ha, hright,
        hbetween, hsuf, hrightRun, hlP, hrightP, ?_⟩
      · exact ⟨[], after, by simp [hchildren, List.append_assoc]⟩
      · rw [hgap, he, List.append_assoc]


theorem iterate_substitute (σ : Substitution A) (n : ℕ) (w : List A) :
    (substitute σ)^[n] w = w.flatMap (tile σ n) := by
  induction n with
  | zero =>
    change w = w.flatMap (fun a => [a])
    induction w with
    | nil => rfl
    | cons a w ih => simpa only [List.flatMap_cons, List.singleton_append, List.cons.injEq,
        true_and] using ih
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (w.flatMap (tile σ n)).flatMap σ = w.flatMap (tile σ (n + 1))
    rw [List.flatMap_assoc]
    congr 1
    funext a
    simp only [tile, Function.iterate_succ_apply']
    rfl

theorem tile_succ (σ : Substitution A) (n : ℕ) (a : A) :
    tile σ (n + 1) a = (σ a).flatMap (tile σ n) := by
  rw [tile, Function.iterate_succ_apply]
  simpa [substitute] using iterate_substitute σ n (σ a)

theorem allPolynomial_tile {P : A → Prop} {σ : Substitution A}
    (hσ : ∀ a, AllPolynomial P (σ a) ↔ P a) (n : ℕ) (a : A) :
    AllPolynomial P (tile σ n a) ↔ P a := by
  induction n generalizing a with
  | zero => simp [tile, AllPolynomial]
  | succ n ih => rw [tile_succ, allPolynomial_flatMap ih, hσ]

/-- Descend to a node where the two marked leaves first occupy different children. -/
theorem gap_tile {P : A → Prop} {σ : Substitution A}
    (hσ : ∀ a, AllPolynomial P (σ a) ↔ P a)
    {b d : A} (hb : ¬ P b) (hd : ¬ P d) {gap : List A} (hg : AllPolynomial P gap)
    {a : A} {t : ℕ} (h : (b :: gap ++ [d]) <:+: tile σ t a) :
    ∃ s < t, ∃ c, ¬ P c ∧ SiblingGap P (tile σ s) (σ c) b gap d := by
  induction t generalizing a with
  | zero =>
    have hlen := h.sublist.length_le
    simp [tile] at hlen
  | succ t ih =>
    have ha : ¬ P a := fun ha =>
      hb ((allPolynomial_tile hσ t.succ a).2 ha b (h.sublist.subset (by simp)))
    rw [tile_succ] at h
    rcases gap_flatMap (allPolynomial_tile hσ t) hb hd hg h with
      ⟨c, _, _, hc⟩ | hsplit
    · obtain ⟨s, hs, c, hc, hsplit⟩ := ih hc
      exact ⟨s, by omega, c, hc, hsplit⟩
    · exact ⟨t, Nat.lt_succ_self t, a, ha, hsplit⟩


/-- Locate a nonempty prefix's last tile, retaining the full tiles to its left. -/
private theorem prefix_flatMap_cut {C : Type*} {T : C → List A} {children : List C} {w : List A}
    (hne : w ≠ []) (h : w <+: children.flatMap T) :
    ∃ (before : List C) (c : C) (after : List C) (right : List A),
      children = before ++ c :: after ∧ w = before.flatMap T ++ right ∧ right <+: T c := by
  induction children generalizing w with
  | nil => exact (hne (by simpa using h)).elim
  | cons a children ih =>
    obtain ⟨rest, hrest⟩ := List.prefix_iff_exists_eq_append.mp h
    rw [List.flatMap_cons] at hrest
    rcases List.append_eq_append_iff.mp hrest with
      ⟨cross, hcross, htiles⟩ | ⟨inside, hinside, _⟩
    · by_cases hnil : cross = []
      · exact ⟨[], a, children, w, rfl, rfl,
          List.prefix_iff_exists_eq_append.mpr ⟨[], by simpa [hnil] using hcross.symm⟩⟩
      · have hprefix := List.prefix_iff_exists_eq_append.mpr ⟨rest, htiles⟩
        obtain ⟨before, c, after, right, rfl, hw, hr⟩ := ih hnil hprefix
        refine ⟨a :: before, c, after, right, rfl, ?_, hr⟩
        rw [hcross, hw, List.flatMap_cons, List.append_assoc]
    · exact ⟨[], a, children, w, rfl, rfl,
        List.prefix_iff_exists_eq_append.mpr ⟨inside, hinside⟩⟩

/-- A nonempty factor is contained in one tile or cuts a suffix, an interval
    of complete tiles, and a prefix. -/
theorem factor_flatMap_cut {C : Type*} {T : C → List A} {children : List C} {w : List A} (hne : w ≠ [])
    (h : w <:+: children.flatMap T) :
    (∃ c ∈ children, w <:+: T c) ∨
      ∃ (b d : C) (middle : List C) (left right : List A),
        (b :: middle ++ [d]) <:+: children ∧ left <:+ T b ∧ right <+: T d ∧
          w = left ++ middle.flatMap T ++ right := by
  induction children with
  | nil => exact (hne (by simpa using h)).elim
  | cons a children ih =>
    rw [List.flatMap_cons, List.infix_append_iff_ne_nil] at h
    rcases h with hin | hin | ⟨left, cut, _, hcut, hw, hleft, hp⟩
    · exact Or.inl ⟨a, by simp, hin⟩
    · rcases ih hin with ⟨c, hc, hin⟩ | ⟨b, d, middle, left, right, hin, hr⟩
      · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, hin⟩
      · exact Or.inr ⟨b, d, middle, left, right, List.infix_cons hin, hr⟩
    · obtain ⟨middle, d, after, right, hc, hright, hpref⟩ := prefix_flatMap_cut hcut hp
      refine Or.inr ⟨a, d, middle, left, right, ⟨[], after, ?_⟩, hleft, hpref, ?_⟩
      · simp [hc, List.append_assoc]
      · rw [hw, hright, List.append_assoc]

/-- A factor with at least two letters crosses children somewhere in its derivation. -/
theorem factor_tile_cut {σ : Substitution A} {w : List A} (hlen : 2 ≤ w.length)
    {a : A} {t : ℕ} (h : w <:+: tile σ t a) :
    ∃ (s : ℕ) (_ : s < t) (c b d : A) (middle left right : List A),
      (b :: middle ++ [d]) <:+: σ c ∧ left <:+ tile σ s b ∧ right <+: tile σ s d ∧
        w = left ++ middle.flatMap (tile σ s) ++ right ∧ w <:+: tile σ (s + 1) c := by
  induction t generalizing a with
  | zero =>
    have hshort := h.sublist.length_le
    simp [tile] at hshort
    omega
  | succ t ih =>
    have hne : w ≠ [] := by
      intro he
      simp [he] at hlen
    have h' := h
    rw [tile_succ] at h'
    rcases factor_flatMap_cut hne h' with ⟨b, _, hb⟩ | ⟨b, d, middle, left, right, hc⟩
    · obtain ⟨s, hs, c, b, d, middle, left, right, hr⟩ := ih hb
      exact ⟨s, by omega, c, b, d, middle, left, right, hr⟩
    · exact ⟨t, Nat.lt_succ_self t, a, b, d, middle, left, right,
        hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩


/-- Once the polynomial factors and exponential edges are covered, each general factor
    uses at most one edge budget per child at the first branching node. -/
theorem covers_of_tile_covers {P : A → Prop} {σ : Substitution A} {a : A}
    {x : InfiniteWord A} (hgen : Generates σ a x) (ha : ¬ P a)
    (hσ : ∀ a, AllPolynomial P (σ a) ↔ P a)
    (D : Dictionary A) (K B : ℕ) (hK : 1 ≤ K) (hB : 2 ≤ B)
    (hchildren : ∀ b, ¬ P b → (σ b).length ≤ B)
    (hnil : [] ∈ D) (hsingle : ∀ b, [b] ∈ D)
    (hpoly : ∀ {t b w}, ¬ P b → w <:+: tile σ t b → AllPolynomial P w → UsesPieces D K w)
    (hedge : ∀ {t b w}, ¬ P b → (w <+: tile σ t b ∨ w <:+ tile σ t b) → UsesPieces D K w) :
    DictionaryCovers x D (B * K) := by
  classical
  have hbound : K ≤ B * K := by
    simpa using Nat.mul_le_mul_right K (by omega : 1 ≤ B)
  apply DictionaryCovers.of_usesPieces hnil
  intro w hw
  obtain ⟨t, htile⟩ := hgen.factor_in_tile hw
  by_cases hp : AllPolynomial P w
  · exact (hpoly ha htile hp).mono hbound
  by_cases hlen : 2 ≤ w.length
  · obtain ⟨s, _, c, b, d, middle, left, right, hc, hleft, hright, hw, htile'⟩ :=
      factor_tile_cut hlen htile
    have hpc : ¬ P c := fun hpc =>
      hp (fun e he => (allPolynomial_tile hσ (s + 1) c).mpr hpc e (htile'.sublist.subset he))
    have useChild (e : A) (he : e ∈ b :: middle ++ [d]) (v : List A)
        (hv : v <+: tile σ s e ∨ v <:+ tile σ s e) : UsesPieces D K v := by
      by_cases hpe : P e
      · have ht : tile σ s e <:+: tile σ (s + 1) c := by
          rw [tile_succ]
          exact List.infix_of_mem_flatten (List.mem_map_of_mem (hc.sublist.subset he))
        have hinfix : v <:+: tile σ s e := hv.elim List.IsPrefix.isInfix List.IsSuffix.isInfix
        exact hpoly hpc (hinfix.trans ht) fun l hl =>
          (allPolynomial_tile hσ s e).mpr hpe l (hinfix.sublist.subset hl)
      · exact hedge hpe hv
    have hl := useChild b (by simp) left (Or.inr hleft)
    have hr := useChild d (by simp) right (Or.inl hright)
    have hm : UsesPieces D (middle.length * K) (middle.flatMap (tile σ s)) :=
      UsesPieces.flatMap fun e he => useChild e (by simp [he]) (tile σ s e) (Or.inl (by simp))
    have hwidth := hc.sublist.length_le.trans (hchildren c hpc)
    rw [hw]
    apply ((hl.append hm).append hr).mono
    calc
      _ = (middle.length + 2) * K := by ring
      _ ≤ B * K := Nat.mul_le_mul_right K (by simp at hwidth; omega)
  · cases w with
    | nil => exact (UsesPieces.of_mem hnil).mono (hK.trans hbound)
    | cons b rest =>
      cases rest with
      | nil => exact (UsesPieces.of_mem (hsingle b)).mono (hK.trans hbound)
      | cons d rest => simp at hlen


theorem split_first_nonpolynomial {P : A → Prop} {w : List A}
    (h : ¬ AllPolynomial P w) :
    ∃ (l : List A) (b : A) (r : List A), w = l ++ b :: r ∧ AllPolynomial P l ∧ ¬ P b := by
  classical
  induction w with
  | nil => exact (h (by simp [AllPolynomial])).elim
  | cons a w ih =>
    by_cases ha : P a
    · have hn : ¬ AllPolynomial P w := fun hw => h (by simpa [AllPolynomial] using And.intro ha hw)
      obtain ⟨l, b, r, rfl, hl, hb⟩ := ih hn
      exact ⟨a :: l, b, r, rfl, by simpa [AllPolynomial] using And.intro ha hl, hb⟩
    · exact ⟨[], a, w, rfl, by simp [AllPolynomial], ha⟩

theorem split_last_nonpolynomial {P : A → Prop} {w : List A}
    (h : ¬ AllPolynomial P w) :
    ∃ (l : List A) (b : A) (r : List A), w = l ++ b :: r ∧ ¬ P b ∧ AllPolynomial P r := by
  have hre : ¬ AllPolynomial P w.reverse := by simpa [AllPolynomial] using h
  obtain ⟨r, b, l, he, hr, hb⟩ := split_first_nonpolynomial hre
  refine ⟨l.reverse, b, r.reverse, ?_, hb, by simpa [AllPolynomial] using hr⟩
  simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
    congrArg List.reverse he

/-- Every polynomial-only factor lies in a polynomial boundary run or in a gap
    bracketed by two consecutive nonpolynomial letters. -/
theorem polynomial_infix_placement {P : A → Prop} {w v : List A}
    (hv : AllPolynomial P v) (h : v <:+: w) :
    (∃ init, init <+: w ∧ AllPolynomial P init ∧ v <:+: init) ∨
    (∃ tail, tail <:+ w ∧ AllPolynomial P tail ∧ v <:+: tail) ∨
    (∃ (b : A) (gap : List A) (d : A),
      (b :: gap ++ [d]) <:+: w ∧ ¬ P b ∧ ¬ P d ∧ AllPolynomial P gap ∧ v <:+: gap) := by
  classical
  obtain ⟨l, r, rfl⟩ := h
  by_cases hl : AllPolynomial P l
  · exact Or.inl ⟨l ++ v, List.prefix_append _ _, allPolynomial_append.mpr ⟨hl, hv⟩,
        (List.suffix_append _ _).isInfix⟩
  by_cases hr : AllPolynomial P r
  · exact Or.inr (Or.inl ⟨v ++ r, ⟨l, by simp [List.append_assoc]⟩,
        allPolynomial_append.mpr ⟨hv, hr⟩, (List.prefix_append _ _).isInfix⟩)
  obtain ⟨l₀, b, l₁, rfl, hb, hl₁⟩ := split_last_nonpolynomial hl
  obtain ⟨r₀, d, r₁, rfl, hr₀, hd⟩ := split_first_nonpolynomial hr
  refine Or.inr (Or.inr ⟨b, l₁ ++ v ++ r₀, d, ⟨l₀, r₁, ?_⟩, hb, hd, ?_, ⟨l₁, r₀, rfl⟩⟩)
  · simp [List.append_assoc]
  · exact allPolynomial_append.mpr ⟨allPolynomial_append.mpr ⟨hl₁, hv⟩, hr₀⟩

theorem infix_append_usesPieces {D : Dictionary A} {K L : ℕ} {v l r : List A}
    (hl : ∀ w, w <:+: l → UsesPieces D K w)
    (hr : ∀ w, w <:+: r → UsesPieces D L w)
    (hv : v <:+: l ++ r) : UsesPieces D (K + L) v := by
  rw [List.infix_append_iff_ne_nil] at hv
  rcases hv with h | h | ⟨p, q, _, _, rfl, hp, hq⟩
  · exact (hl _ h).mono (by omega)
  · exact (hr _ h).mono (by omega)
  · exact (hl _ hp.isInfix).append (hr _ hq.isInfix)

/-- The placement and lowest branching gap give the overall polynomial factor budget. -/
theorem usesPieces_of_polynomialFactor {P : A → Prop} {σ : Substitution A}
    (hσ : ∀ a, AllPolynomial P (σ a) ↔ P a)
    (D : Dictionary A) (K : ℕ)
    (hrun : ∀ {t a run}, ¬ P a → AllPolynomial P run →
      (run <+: tile σ t a ∨ run <:+ tile σ t a) →
        ∀ v, v <:+: run → UsesPieces D (2 * K) v)
    (hmiddle : ∀ {s c b d middle}, ¬ P c → ¬ P b → ¬ P d → AllPolynomial P middle →
      (b :: middle ++ [d]) <:+: σ c →
        ∀ v, v <:+: middle.flatMap (tile σ s) → UsesPieces D K v)
    {t : ℕ} {a : A} (ha : ¬ P a) {v : List A}
    (hv : AllPolynomial P v) (hin : v <:+: tile σ t a) :
    UsesPieces D (5 * K) v := by
  rcases polynomial_infix_placement hv hin with ⟨init, hinit, hp, hi⟩ |
    ⟨tail, htail, hp, hi⟩ | ⟨b, gap, d, hgap, hb, hd, hgp, hi⟩
  · exact (hrun ha hp (Or.inl hinit) _ hi).mono (by omega)
  · exact (hrun ha hp (Or.inr htail) _ hi).mono (by omega)
  · obtain ⟨s, _, c, hc, split⟩ := gap_tile hσ hb hd hgp hgap
    obtain ⟨l, r, mid, lr, rr, hchildren, hl, hr, hmid, hls, hrs, hlrp, hrrp, rfl⟩ := split
    have hleft := hrun hl hlrp (Or.inr ((List.suffix_cons _ _).trans hls))
    have hright := hrun hr hrrp (Or.inl ((List.prefix_append _ _).trans hrs))
    have hinside := hmiddle (s := s) hc hl hr hmid hchildren
    exact (infix_append_usesPieces (fun _ => infix_append_usesPieces hleft hinside) hright hi).mono
      (by omega)


/-- Descend through first nonpolynomial children while the endpoint lies in their tile. -/
theorem prefix_descent {P : A → Prop} {σ : Substitution A}
    (hσ : ∀ a, AllPolynomial P (σ a) ↔ P a) (D : Dictionary A)
    (hsingle : ∀ a, [a] ∈ D)
    (hlong : ∀ {t a before b after w}, σ a = before ++ b :: after →
      AllPolynomial P before → ¬ P b → w <+: tile σ (t + 1) a →
      (tile σ t b).length ≤ w.length → w ∈ D)
    {t : ℕ} {a : A} (ha : ¬ P a) {w : List A} (hw : w <+: tile σ t a)
    (hp : ¬ AllPolynomial P w) :
    ∃ l r, AllPolynomial P l ∧ l <+: w ∧ r ∈ D ∧ w = l ++ r := by
  induction t generalizing a w with
  | zero =>
    have he : w = [a] := by
      have hn : w ≠ [] := fun h => hp (by simp [h, AllPolynomial])
      have hi : w <+: [a] := by simpa [tile] using hw
      have hlen := hi.length_le
      apply hi.isInfix.eq_of_length
      cases w with
      | nil => exact (hn rfl).elim
      | cons b l => simp at hlen ⊢; omega
    exact ⟨[], w, by simp [AllPolynomial], by simp, he ▸ by exact hsingle a, rfl⟩
  | succ t ih =>
    obtain ⟨before, b, after, hs, hbefore, hb⟩ :=
      split_first_nonpolynomial (fun h => ha ((hσ a).mp h))
    let lead := before.flatMap (tile σ t)
    have hlead : AllPolynomial P lead := (allPolynomial_flatMap (allPolynomial_tile hσ t) _).2 hbefore
    have htile : tile σ (t + 1) a =
        lead ++ (tile σ t b ++ after.flatMap (tile σ t)) := by
      simp [tile_succ, hs, lead]
    obtain ⟨extra, he⟩ := List.prefix_iff_exists_eq_append.mp hw
    rw [htile] at he
    rcases List.append_eq_append_iff.mp he with ⟨cross, hcross, hrest⟩ |
      ⟨inside, hinside, _⟩
    · have hn : ¬ AllPolynomial P cross := fun h =>
        hp (hcross ▸ allPolynomial_append.mpr ⟨hlead, h⟩)
      rcases List.append_eq_append_iff.mp hrest with ⟨_, hcross', _⟩ | ⟨part, hpart, _⟩
      · have hlen : (tile σ t b).length ≤ w.length := by
          rw [hcross, hcross']
          simp
          omega
        exact ⟨[], w, by simp [AllPolynomial], by simp, hlong hs hbefore hb hw hlen, rfl⟩
      · have hprefix : cross <+: tile σ t b :=
          List.prefix_iff_exists_eq_append.mpr ⟨part, hpart⟩
        obtain ⟨l, r, hl, _, hr, hsplit⟩ := ih hb hprefix hn
        have heq : w = (lead ++ l) ++ r := by rw [hcross, hsplit, List.append_assoc]
        exact ⟨lead ++ l, r, allPolynomial_append.mpr ⟨hlead, hl⟩, ⟨r, heq.symm⟩, hr, heq⟩
    · exact (hp (fun b hb => hlead b (hinside ▸ List.mem_append_left _ hb))).elim


theorem tile_reverse (σ : Substitution A) (t : ℕ) (a : A) :
    tile (fun b => (σ b).reverse) t a = (tile σ t a).reverse := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [tile_succ, tile_succ, List.reverse_flatMap]
    congr 1
    funext b
    exact ih b

/-- Reversal gives the corresponding descent through last nonpolynomial children. -/
theorem suffix_descent {P : A → Prop} {σ : Substitution A}
    (hσ : ∀ a, AllPolynomial P (σ a) ↔ P a) (D : Dictionary A)
    (hsingle : ∀ a, [a] ∈ D)
    (hlong : ∀ {t a before b after w}, σ a = before ++ b :: after →
      AllPolynomial P after → ¬ P b → w <:+ tile σ (t + 1) a →
      (tile σ t b).length ≤ w.length → w ∈ D)
    {t : ℕ} {a : A} (ha : ¬ P a) {w : List A} (hw : w <:+ tile σ t a)
    (hp : ¬ AllPolynomial P w) :
    ∃ l r, l ∈ D ∧ AllPolynomial P r ∧ r <:+ w ∧ w = l ++ r := by
  let τ : Substitution A := fun b => (σ b).reverse
  let E : Dictionary A := {v | v.reverse ∈ D}
  have hτ (b : A) : AllPolynomial P (τ b) ↔ P b :=
    by simpa [τ, AllPolynomial] using hσ b
  have hsingle' (a : A) : [a] ∈ E := hsingle a
  have hlong' {t a before b after v} (he : τ a = before ++ b :: after)
      (hbefore : AllPolynomial P before) (hb : ¬ P b)
      (hv : v <+: tile τ (t + 1) a) (hlen : (tile τ t b).length ≤ v.length) : v ∈ E := by
    have hrev : σ a = after.reverse ++ b :: before.reverse := by
      simpa [τ, List.reverse_append, List.reverse_cons, List.append_assoc] using
        congrArg List.reverse he
    have hv' : v.reverse <:+ tile σ (t + 1) a := by
      simpa [τ, tile_reverse] using hv.reverse
    exact hlong hrev (by simpa [AllPolynomial] using hbefore) hb hv'
      (by simpa [τ, tile_reverse] using hlen)
  have hw' : w.reverse <+: tile τ t a := by
    simpa [τ, tile_reverse] using hw
  have hp' : ¬ AllPolynomial P w.reverse := by simpa [AllPolynomial] using hp
  obtain ⟨r, l, hr, hprefix, hl, he⟩ := prefix_descent hτ E hsingle' @hlong' ha hw' hp'
  exact ⟨l.reverse, r.reverse, hl, by simpa [AllPolynomial] using hr,
    by simpa using hprefix.reverse,
    by simpa [List.reverse_append] using congrArg List.reverse he⟩


/-- Combines the mixed-growth cuts with the dictionary bounds and polynomial-run covers. -/
theorem subpowerCover_of_polynomial_runs {P : A → Prop} {σ : Substitution A} {a : A}
    {x : InfiniteWord A} (hgen : Generates σ a x) (ha : ¬ P a)
    (hσ : ∀ a, AllPolynomial P (σ a) ↔ P a)
    (D : Dictionary A) (K B : ℕ) (hB : 2 ≤ B)
    (hchildren : ∀ b, ¬ P b → (σ b).length ≤ B)
    (hnil : [] ∈ D) (hsingle : ∀ b, [b] ∈ D)
    (hgrowth : ∀ ε : ℝ, 0 < ε → HasGrowth D ε)
    (hrun : ∀ {t a run}, ¬ P a → AllPolynomial P run →
      (run <+: tile σ t a ∨ run <:+ tile σ t a) →
        ∀ v, v <:+: run → UsesPieces D (2 * K) v)
    (hmiddle : ∀ {s c b d middle}, ¬ P c → ¬ P b → ¬ P d → AllPolynomial P middle →
      (b :: middle ++ [d]) <:+: σ c →
        ∀ v, v <:+: middle.flatMap (tile σ s) → UsesPieces D K v)
    (hprefix : ∀ {t a before b after w}, σ a = before ++ b :: after →
      AllPolynomial P before → ¬ P b → w <+: tile σ (t + 1) a →
      (tile σ t b).length ≤ w.length → w ∈ D)
    (hsuffix : ∀ {t a before b after w}, σ a = before ++ b :: after →
      AllPolynomial P after → ¬ P b → w <:+ tile σ (t + 1) a →
      (tile σ t b).length ≤ w.length → w ∈ D) :
    HasSubpowerCover x := by
  classical
  have hpoly {t b w} (hb : ¬ P b) (hw : w <:+: tile σ t b) (hp : AllPolynomial P w) :
      UsesPieces D (5 * K) w := usesPieces_of_polynomialFactor hσ D K @hrun @hmiddle hb hp hw
  have hone : 1 ≤ 5 * K + 1 := by omega
  have hpieces : 1 ≤ B * (5 * K + 1) := Nat.mul_pos (by omega) hone
  refine ⟨_, D, hpieces, hnil, ?_, hgrowth⟩
  apply covers_of_tile_covers hgen ha hσ D (5 * K + 1) B hone hB hchildren hnil hsingle
  · intro t b w hb hw hp
    exact (hpoly hb hw hp).mono (by omega)
  · intro t b w hb hw
    by_cases hp : AllPolynomial P w
    · exact (hpoly hb (hw.elim List.IsPrefix.isInfix List.IsSuffix.isInfix) hp).mono (by omega)
    · rcases hw with hpref | hsuf
      · obtain ⟨l, r, hl, hw', hr, rfl⟩ := prefix_descent hσ D hsingle @hprefix hb hpref hp
        have hleft := hpoly hb (hw'.trans hpref).isInfix hl
        exact hleft.append (UsesPieces.of_mem hr)
      · obtain ⟨l, r, hl, hr, hw', rfl⟩ := suffix_descent hσ D hsingle @hsuffix hb hsuf hp
        have hright := hpoly hb (hw'.trans hsuf).isInfix hr
        simpa only [Nat.add_comm (1 : ℕ)] using (UsesPieces.of_mem hl).append hright

end MorphicWordCost
