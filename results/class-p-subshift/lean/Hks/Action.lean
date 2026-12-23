import Hks.Language

/-! The competing rule acts on symmetric points. -/

namespace HKS.Proof
open HKS

theorem legal_left (w : W) (hw : legal s w) : ∃ c, legal s (c :: w) := by
  obtain ⟨n, l, r, t, hb⟩ := (A1_encode w).1 hw
  have pre : ∃ m l', [m, l] <:+: h l' := by
    cases l
    · exact ⟨.j, .i, by decide⟩
    · exact ⟨.i, .i, by decide⟩
    · exact ⟨.i, .i, by decide⟩
    · exact ⟨.i, .j, by decide⟩
  obtain ⟨m, l', q1, q2, hq⟩ := pre
  have big : legal s (block n m ++ block n l) := by
    rw [A1_encode]
    refine ⟨n + 1, l', (q1.flatMap (it h n)).flatMap e, (q2.flatMap (it h n)).flatMap e, ?_⟩
    simp only [block, it, ← hq]; simp
  have ne : block n m ≠ [] := by
    intro h0
    have key : ∀ (n : ℕ) (l : Y), 0 < (block n l).length := by
      intro n l
      have h1 := up_length n [l] (by simp)
      have h2 : ∀ (v : List Y), v.length ≤ (v.flatMap e).length := by
        intro v
        induction v with
        | nil => simp
        | cons a v iv =>
          have : 1 ≤ (e a).length := List.length_pos_iff.2 (e_ne a)
          simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
      have h3 : up n [l] = it h n l := by
        clear * -
        induction n with
        | zero => rfl
        | succ n ih => rw [up, ih, iterSucc]
      have := h2 (it h n l)
      rw [h3] at h1
      simp only [block]; omega
    have := key n m
    rw [h0] at this; simp at this
  rw [hb] at big
  by_cases hr : r = []
  · subst hr
    refine ⟨(block n m).getLast ne, legal_infix big ⟨(block n m).dropLast, t, ?_⟩⟩
    conv_rhs => rw [← List.dropLast_append_getLast ne]
    simp
  · refine ⟨r.getLast hr, legal_infix big ⟨block n m ++ r.dropLast, t, ?_⟩⟩
    conv_rhs => rw [← List.dropLast_append_getLast hr]
    simp

theorem F1_suffixToPrefix :
    ∀ (p : W) (q : Rule), Keeps (fun l => q l ++ p) → Keeps (fun l => p ++ q l) := by
  intro p q hk w hw
  obtain ⟨c, hc⟩ := legal_left w hw
  have sw : ∀ w : W, p ++ w.flatMap (fun l => q l ++ p) = w.flatMap (fun l => p ++ q l) ++ p := by
    intro w
    induction w with
    | nil => simp
    | cons l w ih => simp only [List.flatMap_cons, List.append_assoc]; rw [ih]
  refine legal_infix (hk _ hc) ⟨q c, p, ?_⟩
  rw [List.flatMap_cons, List.append_assoc, List.append_assoc, ← sw]

/-- Windows of an image lie in images of windows. -/
theorem cover {α β : Type} {φ : α → List β} (ne : ∀ l, φ l ≠ []) {z : ℤ → α} {x : ℤ → β}
    {κ : ℤ → ℤ} (I : Img φ z x κ) (c : ℤ) (n : ℕ) :
    ∃ (k : ℤ) (N : ℕ), seg x c n <:+: (seg z k N).flatMap φ := by
  have m := I.strictMono ne
  obtain ⟨k0, a1, a2⟩ := I.tile ne c
  obtain ⟨k1, b1, b2⟩ := I.tile ne (c + n)
  have o : k0 ≤ k1 := by
    have := m.lt_iff_lt.1 (show κ k0 < κ (k1 + 1) by omega); omega
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k1 + 1 - k0 by omega)
  obtain ⟨w1, w2⟩ := I.window k0 N
  have : k0 + (N : ℤ) = k1 + 1 := by omega
  rw [this] at w1
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - κ k0 by omega)
  have := seg_infix x (κ k0) ((seg z k0 N).flatMap φ).length d n (by omega)
  rw [show κ k0 + (d : ℤ) = c by omega, w2] at this
  exact ⟨k0, N, this⟩

theorem F2_keepsPt :
    ∀ f z x κ, Nonerasing f → Keeps f → Pt s z → Img f z x κ → Pt s x := by
  intro f z x κ ne keep hz I c n
  obtain ⟨k, N, hi⟩ := cover ne I c n
  exact legal_infix (keep _ (hz k N)) hi

theorem encPt {y : ℤ → Y} {x : ℤ → X} {κ : ℤ → ℤ} (hy : Pt h y) (I : Img e y x κ) : Pt s x := by
  intro c n
  obtain ⟨k, N, hi⟩ := cover e_ne I c n
  obtain ⟨m, l, r, t, hb⟩ := hy k N
  refine legal_infix ((A1_encode ((seg y k N).flatMap e)).2
    ⟨m, l, r.flatMap e, t.flatMap e, ?_⟩) hi
  simp only [block, hb]; simp

/-- `φ l = p ++ (palindrome)` with `p` a palindrome, over any alphabets. -/
def PreG {α β : Type} (φ : α → List β) (p : List β) : Prop :=
  p.reverse = p ∧ ∃ q : α → List β, (∀ l, (q l).reverse = q l) ∧ ∀ l, φ l = p ++ q l

theorem pal_image {α β : Type} {φ : α → List β} {p : List β} (hf : PreG φ p) (w : List α) :
    (w.flatMap φ ++ p).reverse = w.reverse.flatMap φ ++ p := by
  obtain ⟨hp, q, hq, e⟩ := hf
  induction w with
  | nil => simpa using hp
  | cons l w ih =>
    have h1 : (φ l).reverse = q l ++ p := by
      rw [e, List.reverse_append, hq l, hp]
    rw [List.flatMap_cons, List.append_assoc, List.reverse_append, ih, h1]
    simp [e]

theorem sum_const {α β : Type} {φ : α → List β} {z : ℤ → α} {x : ℤ → β} {κ : ℤ → ℤ} {σ : ℤ}
    (I : Img φ z x κ) (S : Sym z σ) (c : ℤ) : κ c + κ (σ + 1 - c) = κ 0 + κ (σ + 1) := by
  have st : ∀ c, κ (c + 1) + κ (σ + 1 - (c + 1)) = κ c + κ (σ + 1 - c) := by
    intro c
    have h1 := I.step c
    have h2 := I.step (σ - c)
    rw [S c, show σ - c + 1 = σ + 1 - c by ring] at h2
    rw [show σ + 1 - (c + 1) = σ - c by ring]; omega
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih => rw [st, ih]
  | pred n ih => have := st (-n - 1); rw [sub_add_cancel] at this; rw [← this, ih]

/-- Every raw cut is followed by the common palindrome. -/
theorem reads_p {α β : Type} {φ : α → List β} {p : List β} (hf : PreG φ p)
    {z : ℤ → α} {x : ℤ → β} {κ : ℤ → ℤ} (I : Img φ z x κ)
    (c : ℤ) : seg x (κ c) p.length = p := by
  obtain ⟨-, q, -, e⟩ := hf
  have r := I.read c
  have l : (φ (z c)).length = p.length + (q (z c)).length := by rw [e, List.length_append]
  have := seg_sub x (κ c) (φ (z c)).length 0 p.length (by omega)
  rw [r] at this
  simp only [List.drop_zero, Nat.cast_zero, add_zero] at this
  rw [← this, e]; simp

theorem mirrorSym {α β : Type} {φ : α → List β} {p : List β} {z : ℤ → α} {x : ℤ → β}
    {κ : ℤ → ℤ} {σ : ℤ} (hf : PreG φ p) (ne : ∀ l, φ l ≠ []) (I : Img φ z x κ) (S : Sym z σ) :
    Sym x (κ 0 + κ (σ + 1) - 1 + p.length) := by
  intro j
  have m := I.strictMono ne
  obtain ⟨k, h1, h2⟩ := I.tile ne j
  obtain ⟨a, ha⟩ : ∃ a, a = min k (σ - k) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ σ + 1 - a - a by omega)
  have ka : κ a ≤ κ k := m.monotone (by omega)
  have kb : κ (k + 1) ≤ κ (σ + 1 - a) := m.monotone (by omega)
  obtain ⟨w1, w2⟩ := I.window a n
  have ean : a + (n : ℤ) = σ + 1 - a := by omega
  rw [ean] at w1
  have hrev : (seg z a n).reverse = seg z a n := by
    rw [← seg_reverse z σ a n S]; congr 1; omega
  set w := (seg z a n).flatMap φ ++ p with hw
  have hpal : w.reverse = w := by rw [hw, pal_image hf, hrev]
  have hread : seg x (κ a) w.length = w := by
    rw [hw, List.length_append, seg_add, w2, ← w1, reads_p hf I]
  have hlen : (w.length : ℤ) = κ (σ + 1 - a) - κ a + p.length := by
    rw [hw, List.length_append]; push_cast; omega
  have sc := sum_const I S a
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - κ a by omega)
  have hil : i < w.length := by omega
  rw [seg_eq_list] at hread
  have e1 := hread i hil
  have e2 := hread (w.length - 1 - i) (by omega)
  have e3 : w[w.length - 1 - i]'(by omega) = w[i] := by
    have := List.getElem_reverse (l := w) (i := i) (by simpa using hil)
    simp only [hpal] at this
    exact this.symm
  rw [e3, ← e1] at e2
  rw [show κ a + (i : ℤ) = j by omega] at e2
  rw [← e2]; congr 1; omega

theorem Pre.g {f : Rule} {p : W} (hf : Pre f p) : PreG f p := hf

theorem F3_mirrorSym :
    ∀ f p z x κ σ, Pre f p → Nonerasing f → Img f z x κ → Sym z σ →
      Sym x (κ 0 + κ (σ + 1) - 1 + p.length) :=
  fun _ _ _ _ _ _ hf ne I S => mirrorSym hf.g ne I S

/-! ### A symmetric point exists -/

theorem it_rev (n : ℕ) (l : Y) : (it h n l).reverse = it h n l := by
  have hm : ∀ l, (h l).reverse = h l := fun l => (basePal l).1
  induction n with
  | zero => rfl
  | succ n ih => rw [iterSucc, palMap h hm, ih]

theorem it_nest (n : ℕ) : ∃ r t : List Y, r.length = t.length ∧
    it h (n + 1) .i = r ++ it h n .i ++ t := by
  let r := ((h .i).take 8).flatMap (it h n)
  refine ⟨r, r.reverse, by simp, ?_⟩
  have e1 : it h (n + 1) .i = r ++ it h n .i ++ ((h .i).drop 9).flatMap (it h n) := by
    change (h .i).flatMap (it h n) = _
    have : h .i = (h .i).take 8 ++ [.i] ++ (h .i).drop 9 := by decide
    conv_lhs => rw [this]
    simp [r]
  rw [e1]
  congr 1
  simp only [r]
  rw [palMap (it h n) (it_rev n)]
  congr 1

theorem sym_point_exists : ∃ y : ℤ → Y, Pt h y ∧ Sym y 0 := by
  let w := fun n => it h n .i
  have odd : ∀ n, ∃ C : ℕ, (w n).length = 2 * C + 1 ∧ n ≤ C := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp [w, it], le_rfl⟩
    | succ n ih =>
      obtain ⟨C, hC, hn⟩ := ih
      obtain ⟨r, t, hl, e⟩ := it_nest n
      have hr : 1 ≤ r.length := by
        by_contra h0
        have r0 : r = [] := List.length_eq_zero_iff.1 (by omega)
        have t0 : t = [] := List.length_eq_zero_iff.1 (by omega)
        have h4 : 4 * (w n).length ≤ (w (n + 1)).length := by
          have key : ∀ v : List Y, 4 * v.length ≤ (v.flatMap h).length := by
            intro v
            induction v with
            | nil => simp
            | cons l v iv =>
              have : 4 ≤ (h l).length := by cases l <;> decide
              simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
          simp only [w]; rw [iterSucc]; exact key _
        simp only [w, e, r0, t0, List.nil_append, List.append_nil] at h4 hC
        omega
      refine ⟨C + r.length, ?_, by omega⟩
      simp only [w] at hC ⊢
      rw [e]; simp only [List.length_append]; omega
  choose C hC hCn using odd
  let y : ℤ → Y := fun c => (w c.natAbs).getD (C c.natAbs + c).toNat .i
  have step : ∀ n (c : ℤ), c.natAbs ≤ C n →
      (w (n + 1)).getD (C (n + 1) + c).toNat .i = (w n).getD (C n + c).toNat .i := by
    intro n c hc
    obtain ⟨r, t, hl, e⟩ := it_nest n
    have h1 := hC n
    have h2 := hC (n + 1)
    simp only [w] at h1 h2 ⊢
    rw [e] at h2 ⊢
    simp only [List.length_append] at h2
    have e1 : (C (n + 1) + c).toNat = r.length + (C n + c).toNat := by omega
    rw [e1, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by omega)]
  have lev : ∀ n (c : ℤ), c.natAbs ≤ n → y c = (w n).getD (C n + c).toNat .i := by
    intro n c hc
    induction n, hc using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [ih, step n c (hn.trans (hCn n))]
  have win : ∀ n : ℕ, seg y (-(n : ℤ)) (2 * n + 1) <:+: w n := by
    intro n
    have h1 := hC n
    have h2 := hCn n
    have : seg y (-(n : ℤ)) (2 * n + 1) = ((w n).drop (C n - n)).take (2 * n + 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro k a1 a2
        rw [seg_length] at a1
        rw [seg_getElem, lev n _ (by omega), List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem _ _ (by omega)]
        congr 1; omega
    rw [this]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  refine ⟨y, fun c n => ?_, fun c => ?_⟩
  · let N := c.natAbs + n
    have h1 : Legal h (w N) := ⟨N, .i, [], [], by simp [w]⟩
    refine legal_infix h1 (List.IsInfix.trans ?_ (win N))
    have := seg_infix y (-N) (2 * N + 1) (N + c).toNat n (by omega)
    rwa [show -(N : ℤ) + ((N + c).toNat : ℤ) = c by omega] at this
  · rw [lev c.natAbs (0 - c) (by omega), lev c.natAbs c le_rfl]
    set n := c.natAbs
    have h1 := hC n
    have h2 := hCn n
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have hr := it_rev n .i
    have := List.getElem_reverse (l := w n) (i := (C n + c).toNat) (by simp; omega)
    simp only [w, hr] at this
    rw [this]
    congr 1
    simp only [w] at h1
    omega

/-! ### Returning points -/

/-- `x'` with axis `τ'` is the image of `x` with axis `τ` under `f^m`, corrected by `p_m`. -/
def Rel (f : Rule) (p : W) (m : ℕ) (x : ℤ → X) (τ : ℤ) (x' : ℤ → X) (τ' : ℤ) : Prop :=
  ∃ κ, Img (it f m) x x' κ ∧ (∀ c, κ c + κ (τ + 1 - c) + (corr f p m).length = τ' + 1) ∧
    ∀ c, seg x' (κ c) (corr f p m).length = corr f p m

theorem Rel.zero (f : Rule) (p : W) (x : ℤ → X) (τ : ℤ) : Rel f p 0 x τ x τ :=
  ⟨id, ⟨fun c => by simp [it], fun c => by simp [it, seg]⟩, fun c => by simp [corr],
    fun c => by simp [corr, seg]⟩

theorem it_one (f : Rule) : it f 1 = f := by funext l; simp [it]

theorem Rel.succ {f : Rule} {p : W} (hf : Pre f p) {m : ℕ} {x x' x'' : ℤ → X} {τ τ' τ'' : ℤ}
    (R : Rel f p m x τ x' τ') (R1 : Rel f p 1 x' τ' x'' τ'') : Rel f p (m + 1) x τ x'' τ'' := by
  obtain ⟨κ, I, h1, h2⟩ := R
  obtain ⟨κ', I', h1', -⟩ := R1
  have I1 : Img f x' x'' κ' := by
    have : it f 1 = f := by funext l; simp [it]
    rwa [this] at I'
  have c1 : corr f p 1 = p := by simp [corr]
  rw [c1] at h1'
  have wn : ∀ c, κ' (κ c + (corr f p m).length) =
      κ' (κ c) + ((corr f p m).flatMap f).length ∧
      seg x'' (κ' (κ c)) ((corr f p m).flatMap f).length = (corr f p m).flatMap f := by
    intro c
    have := I1.window (κ c) (corr f p m).length
    rwa [h2 c] at this
  refine ⟨κ' ∘ κ, ?_, fun c => ?_, fun c => ?_⟩
  · have := B2_imgComp _ _ _ _ _ _ _ _ _ _ I I1
    have e : it f (m + 1) = fun l => (it f m l).flatMap f := by funext l; exact iterSucc f m l
    rw [e]; exact this
  · have a1 := h1 c
    have a2 := h1' (κ c)
    have a3 := (wn (τ + 1 - c)).1
    rw [show κ (τ + 1 - c) + ((corr f p m).length : ℤ) = τ' + 1 - κ c by omega] at a3
    simp only [Function.comp, corr, List.length_append]
    push_cast; omega
  · simp only [Function.comp, corr, List.length_append]
    rw [seg_add, (wn c).2, ← (wn c).1, reads_p hf.g I1]

theorem target_unique {α β : Type} {φ : α → List β} (ne : ∀ l, φ l ≠ []) {y : ℤ → α}
    {x x' : ℤ → β} {κ κ' : ℤ → ℤ} (I : Img φ y x κ) (I' : Img φ y x' κ') :
    ∃ t, ∀ c, κ' c = κ c + t ∧ x' (c + t) = x c := by
  have h1 : ∀ c, κ' c = κ c + (κ' 0 - κ 0) := by
    intro c
    induction c using Int.induction_on with
    | zero => ring
    | succ n ih => rw [I.step, I'.step, ih]; ring
    | pred n ih =>
      have a := I.step (-n - 1); have b := I'.step (-n - 1)
      rw [sub_add_cancel] at a b; omega
  refine ⟨κ' 0 - κ 0, fun c => ⟨h1 c, ?_⟩⟩
  obtain ⟨k, a1, a2⟩ := I.tile ne c
  have s := I.step k
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - κ k by omega)
  have e1 := I.at k j (by omega)
  have e2 := I'.at k j (by omega)
  rw [show κ k + (j : ℤ) = c by omega] at e1
  rw [show κ' k + (j : ℤ) = c + (κ' 0 - κ 0) by rw [h1]; omega] at e2
  rw [e1, e2]

theorem Img.shift {α β : Type} {φ : α → List β} {y : ℤ → α} {x : ℤ → β} {κ : ℤ → ℤ}
    (I : Img φ y x κ) (t : ℤ) : Img φ (fun c => y (c + t)) x (fun c => κ (c + t)) :=
  ⟨fun c => by simp only [show c + 1 + t = c + t + 1 by ring]; exact I.step _, fun c => I.read _⟩

theorem e_local4 : Local e (fun w => w.length = 4 ∧ (w[1]? ≠ some X.v ∧ w[2]? ≠ some X.v)) where
  ne := e_local.ne
  inj := e_local.inj
  cut := fun y x κ I c => by rw [e_local.cut y x κ I c]; simp

theorem descendE {x : ℤ → X} {y : ℤ → Y} {κ : ℤ → ℤ} {σ : ℤ} (I : Img e y x κ) (S : Sym x σ) :
    ∃ σ', Sym y σ' ∧ ∀ c, κ c + κ (σ' + 1 - c) = σ + 1 := by
  refine e_local4.descend (fun w => ?_) (fun l => (basePal l).2) I S
  by_cases hw : w.length = 4
  · match w, hw with
    | [a, b, c, d], _ => simp; tauto
  · simp [hw]

theorem F4_return :
    ∀ f p, Pre f p → Nonerasing f → Keeps f →
      ∃ y x κe σ τ ell, Return f p y x κe σ τ ell := by
  intro f p hf ne keep
  -- marked symmetric points, normalised
  let T := {t : (ℤ → Y) × ℤ // Pt h t.1 ∧ Sym t.1 t.2 ∧ (t.2 = 0 ∨ t.2 = -1)}
  have fin : Finite T := by
    apply Set.Finite.to_subtype (s := {t : (ℤ → Y) × ℤ | Pt h t.1 ∧ Sym t.1 t.2 ∧
      (t.2 = 0 ∨ t.2 = -1)})
    refine (C2_axesFinite.prod (Set.toFinite ({0, -1} : Set ℤ))).subset ?_
    rintro ⟨y, σ⟩ ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, by simpa using h3⟩
    rcases h3 with rfl | rfl
    · exact .inl h2
    · exact .inr h2
  have enc : ∀ t : T, ∃ x κ, Img e t.1.1 x κ := fun t => by
    obtain ⟨x, κ, -, I⟩ := B1_imgExists _ _ e t.1.1 0 e_ne
    exact ⟨x, κ, I⟩
  choose X0 K0 I0 using enc
  let τ : T → ℤ := fun t => K0 t 0 + K0 t (t.1.2 + 1) - 1
  have ax : ∀ t c, K0 t c + K0 t (t.1.2 + 1 - c) = τ t + 1 := fun t c => by
    rw [sum_const (I0 t) t.2.2.1 c]; simp only [τ]; ring
  have eG : PreG e [] := ⟨rfl, e, fun l => (basePal l).2, fun l => rfl⟩
  have symX : ∀ t, Sym (X0 t) (τ t) := by
    intro t
    have := mirrorSym eG e_ne (I0 t) t.2.2.1
    simpa [τ] using this
  -- the rule sends each one to another
  have next : ∀ t : T, ∃ t' : T, Rel f p 1 (X0 t) (τ t) (X0 t') (τ t') := by
    intro t
    obtain ⟨x', κ', -, I'⟩ := B1_imgExists _ _ f (X0 t) 0 ne
    have L' := F2_keepsPt f _ _ _ ne keep (encPt t.2.1 (I0 t)) I'
    have S' := mirrorSym hf.g ne I' (symX t)
    obtain ⟨y1, κ1, hy1, I1⟩ := B5_liftE x' L'
    obtain ⟨σ1, S1, c1⟩ := descendE I1 S'
    set τ' := κ' 0 + κ' (τ t + 1) - 1 + (p.length : ℤ)
    obtain ⟨r, hr⟩ : ∃ r : ℤ, σ1 - 2 * r = 0 ∨ σ1 - 2 * r = -1 := ⟨(σ1 + 1) / 2, by omega⟩
    let t' : T := ⟨(fun c => y1 (c + r), σ1 - 2 * r), fun c n => by
      have := hy1 (c + r) n
      have q : seg (fun c => y1 (c + r)) c n = seg y1 (c + r) n := by
        rw [seg_eq_iff]; intro k _; congr 1; ring
      rw [q]; exact this, fun c => by
        change y1 (σ1 - 2 * r - c + r) = y1 (c + r)
        rw [← S1 (c + r)]; congr 1; ring, hr⟩
    obtain ⟨u, hu⟩ := target_unique e_ne (I1.shift r) (I0 t')
    refine ⟨t', fun c => κ' c + u, ⟨fun c => ?_, fun c => ?_⟩, fun c => ?_, fun c => ?_⟩
    · have := I'.step c; simp only [it_one]; rw [this]; ring
    · simp only [it_one]
      have q : seg (X0 t') (κ' c + u) (f (X0 t c)).length = seg x' (κ' c) (f (X0 t c)).length := by
        rw [seg_eq_iff]; intro k _; rw [← (hu (κ' c + k)).2]; congr 1; ring
      rw [q]; exact I'.read c
    · have a1 := sum_const I' (symX t) c
      have a2 := ax t' 0
      have a3 := (hu 0).1
      have a4 := (hu (t'.1.2 + 1 - 0)).1
      have a5 := c1 r
      have a6 : t'.1.2 = σ1 - 2 * r := rfl
      rw [show t'.1.2 + 1 - 0 + r = σ1 + 1 - r by rw [a6]; ring] at a4
      have a7 : (corr f p 1).length = p.length := by simp [corr]
      rw [a7]; beta_reduce; beta_reduce at a3 a4; rw [zero_add] at a3
      simp only [sub_zero] at a2 a4 ⊢; omega
    · have a7 : corr f p 1 = p := by simp [corr]
      rw [a7]
      have q : seg (X0 t') (κ' c + u) p.length = seg x' (κ' c) p.length := by
        rw [seg_eq_iff]; intro k _; rw [← (hu (κ' c + k)).2]; congr 1; ring
      rw [q]; exact reads_p hf.g I' c
  choose g hg using next
  have iter : ∀ t j, Rel f p j (X0 t) (τ t) (X0 (g^[j] t)) (τ (g^[j] t)) := by
    intro t j
    induction j with
    | zero => exact Rel.zero f p _ _
    | succ j ih => rw [Function.iterate_succ_apply']; exact Rel.succ hf ih (hg _)
  obtain ⟨y0, hy0, S0⟩ := sym_point_exists
  let t0 : T := ⟨(y0, 0), hy0, S0, .inl rfl⟩
  obtain ⟨a, b, hab, hE⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] t0)
  have : ∃ t : T, ∃ l, 0 < l ∧ g^[l] t = t := by
    rcases lt_or_gt_of_ne hab with H | H
    · refine ⟨g^[a] t0, b - a, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel H.le]; exact hE.symm
    · refine ⟨g^[b] t0, a - b, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel H.le]; exact hE
  obtain ⟨t, ell, hl, ht⟩ := this
  refine ⟨t.1.1, X0 t, K0 t, t.1.2, τ t, ell, t.2.1, I0 t, t.2.2.1, ax t, hl, ?_⟩
  rintro m ⟨q, rfl⟩
  have fix : g^[ell * q] t = t := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed ht q
  have := iter t (ell * q)
  rw [fix] at this
  obtain ⟨κ, I, h1, -⟩ := this
  exact ⟨κ, I, h1⟩

end HKS.Proof
