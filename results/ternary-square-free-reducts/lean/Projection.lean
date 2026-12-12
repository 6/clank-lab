import Transfer

set_option autoImplicit false

namespace TernaryReducts

private theorem mem_letters (a : Fin 4) : a ∈ letters := by
  fin_cases a <;> decide

@[simp] theorem block_length (a : Fin 4) : (block a).length = 18 := by
  fin_cases a <;> decide

theorem block_injective : Function.Injective block := by
  intro a b
  revert a b
  decide

@[simp] theorem encode_nil : encode [] = [] := rfl

@[simp] theorem encode_cons (a : Fin 4) (w : List (Fin 4)) :
    encode (a :: w) = block a ++ encode w := by
  simp [encode]

@[simp] theorem encode_append (u v : List (Fin 4)) :
    encode (u ++ v) = encode u ++ encode v := by
  simp [encode]

@[simp] theorem encode_length (w : List (Fin 4)) : (encode w).length = 18 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [ih]
    omega

theorem encode_take (w : List (Fin 4)) (n : Nat) :
    (encode w).take (18 * n) = encode (w.take n) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons a w =>
      have hs : 18 * (n + 1) = (block a).length + 18 * n := by simp; omega
      rw [encode_cons, hs, List.take_length_add_append, ih]
      rfl

theorem encode_drop (w : List (Fin 4)) (n : Nat) :
    (encode w).drop (18 * n) = encode (w.drop n) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp
    | cons a w =>
      have hs : 18 * (n + 1) = (block a).length + 18 * n := by simp; omega
      rw [encode_cons, hs, List.drop_length_add_append, ih]
      rfl

theorem encode_injective : Function.Injective encode := by
  intro u
  induction u with
  | nil =>
    intro v h
    have hv := congrArg List.length h
    simp only [encode_nil, List.length_nil, encode_length] at hv
    exact (List.length_eq_zero_iff.mp (by omega)).symm
  | cons a u ih =>
    intro v h
    cases v with
    | nil =>
      have hu := congrArg List.length h
      simp at hu
    | cons b v =>
      have hhead := congrArg (List.take (18 * 1)) h
      change (encode (a :: u)).take (18 * 1) = (encode (b :: v)).take (18 * 1) at hhead
      rw [encode_take, encode_take] at hhead
      simp only [List.take_succ_cons, List.take_zero, encode_cons,
        encode_nil, List.append_nil] at hhead
      have htail := congrArg (List.drop (18 * 1)) h
      change (encode (a :: u)).drop (18 * 1) = (encode (b :: v)).drop (18 * 1) at htail
      rw [encode_drop, encode_drop] at htail
      simp only [List.drop_succ_cons, List.drop_zero] at htail
      rw [block_injective hhead, ih htail]

theorem lift_step {u v : List (Fin 4)} (h : List.SquareStep u v) :
    List.SquareStep (encode u) (encode v) := by
  obtain ⟨a, x, b, hx, rfl, rfl⟩ := h
  refine ⟨encode a, encode x, encode b, ?_, by simp, by simp⟩
  intro he
  exact hx (encode_injective (he.trans encode_nil.symm))

private def slice {α : Type} (w : List α) (i n : Nat) : List α :=
  (w.drop i).take n

private def squareAt {α : Type} (w : List α) (i p : Nat) : Prop :=
  0 < p ∧ i + p + p ≤ w.length ∧ slice w i p = slice w (i + p) p

private def deleteHalf {α : Type} (w : List α) (i p : Nat) : List α :=
  w.take i ++ w.drop (i + p)

private theorem slice_shift {α : Type} (u v : List α) (i n : Nat) :
    slice (u ++ v) (u.length + i) n = slice v i n := by
  simp [slice, ← List.drop_drop]

private theorem slice_append {α : Type} (u v : List α) {i n : Nat}
    (h : i + n ≤ u.length) : slice (u ++ v) i n = slice u i n := by
  rw [slice, List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  · rfl
  · simp; omega

private theorem slice_take {α : Type} (u : List α) {i n k : Nat}
    (h : i + n ≤ k) : slice (u.take k) i n = slice u i n := by
  simp [slice, List.drop_take, List.take_take, Nat.min_eq_left (by omega : n ≤ k - i)]

private theorem slice_slice {α : Type} (w : List α) {i p j n : Nat} (h : j + n ≤ p) :
    slice (slice w i p) j n = slice w (i + j) n := by
  simp [slice, List.drop_take, List.take_take, Nat.min_eq_left (by omega : n ≤ p - j)]

private theorem subsquare_eq {α : Type} {w : List α} {i p j n : Nat}
    (h : squareAt w i p) (hj : j + n ≤ p) :
    slice w (i + j) n = slice w (i + j + p) n := by
  have h' := congrArg (fun v => slice v j n) h.2.2
  rw [slice_slice w hj, slice_slice w hj] at h'
  simpa [Nat.add_right_comm i j p] using h'

private theorem slice_encode (w : List (Fin 4)) (i n : Nat) :
    slice (encode w) (18 * i) (18 * n) = encode (slice w i n) := by
  simp only [slice, encode_drop, encode_take]

private theorem squareAt_shift {α : Type} (u v : List α) (i p : Nat) :
    squareAt (u ++ v) (u.length + i) p ↔ squareAt v i p := by
  unfold squareAt
  rw [List.length_append, slice_shift,
    show u.length + i + p = u.length + (i + p) by omega, slice_shift]
  constructor <;> rintro ⟨hp, hl, he⟩ <;> exact ⟨hp, by omega, he⟩

private theorem deleteHalf_shift {α : Type} (u v : List α) (i p : Nat) :
    deleteHalf (u ++ v) (u.length + i) p = u ++ deleteHalf v i p := by
  rw [deleteHalf, deleteHalf, List.take_length_add_append, Nat.add_assoc,
    List.drop_length_add_append, List.append_assoc]

private theorem split_at {α : Type} (w : List α) (i p : Nat) :
    w.take i ++ slice w i p ++ slice w (i + p) p ++ w.drop (i + p + p) = w := by
  simp [slice, ← List.drop_drop, List.append_assoc]

private theorem step_of_squareAt {α : Type} {w : List α} {i p : Nat}
    (h : squareAt w i p) : List.SquareStep w (deleteHalf w i p) := by
  refine ⟨w.take i, slice w i p, w.drop (i + p + p), ?_, ?_, ?_⟩
  · intro hx
    have hb := h.2.1
    have hl : (slice w i p).length = p := by
      simp [slice, Nat.min_eq_left (by omega : p ≤ w.length - i)]
    simp [hx] at hl
    exact (Nat.ne_of_gt h.1) hl.symm
  · simpa only [← h.2.2] using (split_at w i p).symm
  · rw [deleteHalf, List.append_assoc, h.2.2, slice, ← List.drop_drop (j := i + p)]
    rw [List.take_append_drop]

private theorem squareAt_of_step {α : Type} {w v : List α} (h : List.SquareStep w v) :
    ∃ i p, squareAt w i p ∧ deleteHalf w i p = v := by
  obtain ⟨a, x, b, hx, rfl, rfl⟩ := h
  refine ⟨a.length, x.length, ⟨List.length_pos_iff.mpr hx, ?_, ?_⟩, ?_⟩
  · simp; omega
  · simp only [List.append_assoc]
    change slice (a ++ (x ++ (x ++ b))) (a.length + 0) x.length =
      slice (a ++ (x ++ (x ++ b))) (a.length + (x.length + 0)) x.length
    rw [slice_shift, slice_shift, slice_shift]
    simp [slice]
  · simp only [List.append_assoc]
    change deleteHalf (a ++ (x ++ (x ++ b))) (a.length + 0) x.length = _
    rw [deleteHalf_shift]
    simp [deleteHalf]

private theorem windows_cert (a b : Fin 4) : windowsOK a b = true := by
  fin_cases a <;> fin_cases b
  · exact windows_cert_00
  · exact windows_cert_01
  · exact windows_cert_02
  · exact windows_cert_03
  · exact windows_cert_10
  · exact windows_cert_11
  · exact windows_cert_12
  · exact windows_cert_13
  · exact windows_cert_20
  · exact windows_cert_21
  · exact windows_cert_22
  · exact windows_cert_23
  · exact windows_cert_30
  · exact windows_cert_31
  · exact windows_cert_32
  · exact windows_cert_33

private theorem window_noRun (a b c d e : Fin 4) {p : Nat}
    (hp : 0 < p) (hl : p < 36) (hne : p ≠ 18) :
    noRun p 0 (encode [a,b,c,d,e]) ((encode [a,b,c,d,e]).drop p) = true := by
  have h := windows_cert a b
  unfold windowsOK at h
  have hc := List.all_eq_true.mp h c (mem_letters c)
  have hd := List.all_eq_true.mp hc d (mem_letters d)
  have he := List.all_eq_true.mp hd e (mem_letters e)
  have hr : p - 1 ∈ List.range 35 := List.mem_range.mpr (by omega)
  have htest := List.all_eq_true.mp he (p - 1) hr
  simpa [show p - 1 + 1 = p by omega, hne, encode] using htest

private theorem noRun_drop (p r : Nat) (x y : List (Fin 3)) (i : Nat)
    (h : noRun p r x y = true) :
    ∃ s, noRun p s (x.drop i) (y.drop i) = true := by
  induction i generalizing r x y with
  | zero => exact ⟨r, h⟩
  | succ i ih =>
    cases x with
    | nil => exact ⟨0, by simp [noRun]⟩
    | cons a x =>
      cases y with
      | nil => exact ⟨0, by simp [noRun]⟩
      | cons b y =>
        by_cases hab : a == b
        · have hh : noRun p (r + 1) x y = true := by
            have hh : r + 1 < p ∧ noRun p (r + 1) x y = true := by
              simpa [noRun, hab] using h
            exact hh.2
          simpa using ih (r + 1) x y hh
        · have hh : noRun p 0 x y = true := by simpa [noRun, hab] using h
          simpa using ih 0 x y hh

private theorem noRun_take (p n : Nat) (hn : 0 < n) (r : Nat)
    (x y : List (Fin 3)) (hx : n ≤ x.length) (hy : n ≤ y.length)
    (h : noRun p r x y = true) (he : x.take n = y.take n) : r + n < p := by
  induction n generalizing r x y with
  | zero => omega
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        have ⟨hab, htail⟩ : a = b ∧ x.take n = y.take n := List.cons.inj he
        subst b
        have ⟨hbound, hrun⟩ :
            r + 1 < p ∧ noRun p (r + 1) x y = true := by
          simpa [noRun] using h
        by_cases hn' : n = 0
        · simpa [hn'] using hbound
        · have hh := ih (by omega) (r + 1) x y (by simpa using hx) (by simpa using hy) hrun htail
          omega

private theorem not_squareAt_of_noRun (w : List (Fin 3)) {i p : Nat}
    (h : noRun p 0 w (w.drop p) = true) (hs : squareAt w i p) : False := by
  obtain ⟨r, hr⟩ := noRun_drop p 0 w (w.drop p) i h
  have hb : p ≤ (w.drop i).length := by simp; have := hs.2.1; omega
  have hc : p ≤ ((w.drop p).drop i).length := by simp; have := hs.2.1; omega
  have he : (w.drop i).take p = ((w.drop p).drop i).take p := by
    simpa [slice, Nat.add_comm p i] using hs.2.2
  have hh := noRun_take p p hs.1 r _ _ hb hc hr he
  omega

private theorem window_no_square (a b c d e : Fin 4) {i p : Nat}
    (hl : p < 36) (hne : p ≠ 18) :
    ¬ squareAt (encode [a,b,c,d,e]) i p := by
  intro h
  exact not_squareAt_of_noRun _ (window_noRun a b c d e h.1 hl hne) h


private theorem list_length_five {α : Type} {w : List α} (h : w.length = 5) :
    ∃ a b c d e, w = [a,b,c,d,e] := by
  match w with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: tl => simp at h

private theorem short_period (w : List (Fin 4)) {t p : Nat} (ht : t < 18)
    (h : squareAt (encode w) t p) (hp : p < 36) : p = 18 := by
  by_contra hne
  let padded := w ++ List.replicate 5 0
  have hlen : (padded.take 5).length = 5 := by
    simp [padded]
  obtain ⟨a,b,c,d,e,hword⟩ := list_length_five hlen
  have hbound := h.2.1
  have hwindow : squareAt (encode (padded.take 5)) t p := by
    refine ⟨h.1, by simp [hlen]; omega, ?_⟩
    rw [← encode_take, slice_take _ (by omega), slice_take _ (by omega)]
    simp only [padded, encode_append]
    rw [slice_append _ _ (by omega), slice_append _ _ (by omega)]
    exact h.2.2
  rw [hword] at hwindow
  exact window_no_square a b c d e hp hne hwindow

private theorem sync_ne (a b c : Fin 4) {t : Nat} (ht : 0 < t) (ht' : t < 18) :
    slice (block a ++ block b) t 18 ≠ block c := by
  have h := sync_cert
  unfold syncOK at h
  have ha := List.all_eq_true.mp h a (mem_letters a)
  have hb := List.all_eq_true.mp ha b (mem_letters b)
  have hc := List.all_eq_true.mp hb c (mem_letters c)
  have hr : t - 1 ∈ List.range 17 := List.mem_range.mpr (by omega)
  have hv := List.all_eq_true.mp hc (t - 1) hr
  simpa [slice, show t - 1 + 1 = t by omega] using hv

private theorem align_factor (w : List (Fin 4)) (c : Fin 4) {i : Nat}
    (hb : i + 18 ≤ (encode w).length) (h : slice (encode w) i 18 = block c) :
    i % 18 = 0 := by
  by_contra hne
  let q := i / 18
  let t := i % 18
  let u := w.take q
  let v := w.drop q
  have ht : t < 18 := Nat.mod_lt _ (by decide)
  have hp : 0 < t := by omega
  have hi : i = 18 * q + t := by dsimp [q, t]; omega
  have henco := congrArg encode (List.take_append_drop q w)
  rw [encode_append] at henco
  have hu : u.length = q := by
    simp only [u, List.length_take]
    simp only [encode_length] at hb
    dsimp [q]
    omega
  change encode u ++ encode v = encode w at henco
  rw [← henco, hi, ← hu, ← encode_length, slice_shift] at h
  have hv : 2 ≤ v.length := by
    rw [← henco, List.length_append, encode_length, encode_length, hu, hi] at hb
    omega
  match v, hv, h with
  | [], hv, _ => simp at hv
  | [_], hv, _ => simp at hv
  | a :: b :: z, _, h =>
    simp only [encode_cons, ← List.append_assoc] at h
    rw [slice_append _ _ (by simp; omega)] at h
    exact sync_ne a b c hp ht h


private theorem eraseDups_sublist {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.Sublist xs := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons]
    exact ((eraseDups_sublist (xs.filter fun b => !(b == a))).trans
      List.filter_sublist).cons_cons a
termination_by xs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem nodup_of_length_eraseDups {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (h : xs.eraseDups.length = xs.length) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons, Nat.succ_inj] at h
    have hf : (xs.filter fun b => !(b == a)) = xs :=
      List.filter_sublist.eq_of_length (by
        have hl := (eraseDups_sublist (xs.filter fun b => !(b == a))).length_le
        have hu := List.length_filter_le (fun b => !(b == a)) xs
        omega)
    rw [hf] at h
    refine List.nodup_cons.mpr ⟨?_, ih h⟩
    intro ha
    have hf' : a ∈ xs.filter (fun b => !(b == a)) := by rw [hf]; exact ha
    simpa using (List.mem_filter.mp hf').2

private theorem cut_inj (f : Fin 4 → List (Fin 3)) (h : (letters.map f).eraseDups.length == 4) :
    Function.Injective f := by
  have hn : (letters.map f).eraseDups.length = (letters.map f).length := by
    simpa [letters] using beq_iff_eq.mp h
  intro a b hab
  exact ((List.nodup_map_iff_inj_on (show letters.Nodup by decide)).mp (nodup_of_length_eraseDups _ hn))
    a (mem_letters a) b (mem_letters b) hab

private theorem cut_choice {t : Nat} (ht : 0 < t) (ht' : t < 18) :
    Function.Injective (fun a => (block a).take t) ∨
      Function.Injective (fun a => (block a).drop t) := by
  have hc := List.all_eq_true.mp cuts_cert (t - 1)
    (List.mem_range.mpr (by omega))
  rw [show t - 1 + 1 = t by omega] at hc
  obtain hp | hs := Bool.or_eq_true_iff.mp hc
  · exact Or.inl (cut_inj _ hp)
  · exact Or.inr (cut_inj _ hs)

private theorem multiple_period (w : List (Fin 4)) {t p : Nat} (ht : t < 18)
    (h : squareAt (encode w) t p) : p % 18 = 0 := by
  by_cases hp : p < 36
  · rw [short_period w ht h hp]
  have hb := h.2.1
  have hw : 2 ≤ w.length := by simp only [encode_length] at hb; omega
  have hs := subsquare_eq h (j := 18 - t) (n := 18) (by omega)
  rw [show t + (18 - t) = 18 by omega] at hs
  match w, hw, h, hb, hs with
  | [], hw, _, _, _ => simp at hw
  | [_], hw, _, _, _ => simp at hw
  | a :: b :: z, _, _, hb, hs =>
    have hf : slice (encode (a :: b :: z)) 18 18 = block b := by
      simp [slice]
    have ha := align_factor (a :: b :: z) b (i := 18 + p) (by omega) (hs.symm.trans hf)
    omega

private theorem offset_slice (a b : Fin 4) (u v : List (Fin 4)) {t : Nat}
    (ht : t < 18) :
    slice (encode (a :: (u ++ b :: v))) t (18 * (u.length + 1)) =
      (block a).drop t ++ (encode u ++ (block b).take t) := by
  simp only [slice, encode_cons, encode_append]
  rw [List.drop_append_of_le_length (by simp; omega)]
  have hsum : 18 * (u.length + 1) =
      ((block a).drop t).length + ((encode u).length + t) := by simp; omega
  rw [hsum, List.take_length_add_append, List.take_length_add_append,
    List.take_append_of_le_length (by simp; omega)]

private theorem eq_parts {α : Type} {a b c d e f : List α}
    (ha : a.length = d.length) (hb : b.length = e.length)
    (h : a ++ (b ++ c) = d ++ (e ++ f)) : a = d ∧ b = e ∧ c = f := by
  have h₁ := congrArg (List.take a.length) h
  rw [List.take_append_length, ha, List.take_append_length] at h₁
  have h₂ := congrArg (List.drop a.length) h
  rw [List.drop_left, ha, List.drop_left] at h₂
  have h₃ := congrArg (List.take b.length) h₂
  rw [List.take_append_length, hb, List.take_append_length] at h₃
  have h₄ := congrArg (List.drop b.length) h₂
  rw [List.drop_left, hb, List.drop_left] at h₄
  exact ⟨h₁, h₃, h₄⟩

private theorem offset_delete (a b : Fin 4) (u v : List (Fin 4)) {t : Nat}
    (ht : t < 18) (he : (block a).drop t = (block b).drop t) :
    deleteHalf (encode (a :: (u ++ b :: v))) t (18 * (u.length + 1)) =
      encode (a :: v) := by
  simp only [deleteHalf, encode_cons, encode_append]
  rw [List.take_append_of_le_length (by simp; omega), ← List.append_assoc (block a)]
  have hpos : t + 18 * (u.length + 1) = (block a ++ encode u).length + t := by simp; omega
  rw [hpos, List.drop_length_add_append, List.drop_append_of_le_length (by simp; omega),
    ← he, ← List.append_assoc, List.take_append_drop]

private theorem split_cons {α : Type} (w : List α) (n : Nat) (h : n < w.length) :
    ∃ a b c, w = a ++ b :: c ∧ a.length = n := by
  have hne : w.drop n ≠ [] := by
    intro hnil
    have hl := congrArg List.length hnil
    simp at hl
    omega
  obtain ⟨b,c,hbc⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨w.take n,b,c,?_, ?_⟩
  · rw [← hbc, List.take_append_drop]
  · simp [Nat.min_eq_left (Nat.le_of_lt h)]

private theorem project_aligned (w : List (Fin 4)) {d : Nat}
    (h : squareAt (encode w) 0 (18 * d)) :
    ∃ v, List.SquareStep w v ∧ encode v = deleteHalf (encode w) 0 (18 * d) := by
  have hb := h.2.1
  have he := h.2.2
  simp only [Nat.zero_add, encode_length] at hb
  simp only [Nat.zero_add] at he
  change slice (encode w) (18 * 0) (18 * d) = slice (encode w) (18 * d) (18 * d) at he
  rw [slice_encode, slice_encode] at he
  have hs : squareAt w 0 d := ⟨by have := h.1; omega, by omega, by simpa only [Nat.zero_add] using encode_injective he⟩
  refine ⟨deleteHalf w 0 d, step_of_squareAt hs, ?_⟩
  simp [deleteHalf, encode_drop]

private theorem project_offset (w : List (Fin 4)) {t d : Nat} (ht : 0 < t) (ht' : t < 18)
    (h : squareAt (encode w) t (18 * d)) :
    ∃ v, List.SquareStep w v ∧ encode v = deleteHalf (encode w) t (18 * d) := by
  have hb := h.2.1
  have hp := h.1
  simp only [encode_length] at hb
  cases w with
  | nil => simp at hb; omega
  | cons a z =>
    have hz : d - 1 < z.length := by simp at hb; omega
    obtain ⟨u,b,z',rfl,hu⟩ := split_cons z (d - 1) hz
    have hz' : d - 1 < z'.length := by simp [hu] at hb; omega
    obtain ⟨u',c,v,rfl,hu'⟩ := split_cons z' (d - 1) hz'
    have hd : 18 * d = 18 * (u.length + 1) := by omega
    have hd' : 18 * d = 18 * (u'.length + 1) := by omega
    have he := h.2.2
    rw [hd, offset_slice a b u (u' ++ c :: v) ht'] at he
    have hshift : t + 18 * (u.length + 1) = (encode (a :: u)).length + t := by simp; omega
    rw [hshift] at he
    have hword : encode (a :: (u ++ b :: (u' ++ c :: v))) =
        encode (a :: u) ++ encode (b :: (u' ++ c :: v)) :=
      encode_append (a :: u) (b :: (u' ++ c :: v))
    rw [hword, slice_shift, ← hd, hd', offset_slice b c u' v ht'] at he
    obtain ⟨hs,hm,hf⟩ := eq_parts (by simp)
      (by simp [hu,hu']) he
    have hm' := encode_injective hm
    have hf' : encode (a :: (u' ++ c :: v)) =
        deleteHalf (encode (a :: (u ++ b :: (u' ++ c :: v)))) t (18 * d) := by
      rw [hd, offset_delete a b u (u' ++ c :: v) ht' hs]
    refine ⟨a :: (u' ++ c :: v), ?_, hf'⟩
    obtain hl | hr := cut_choice ht ht'
    · have hbc : b = c := hl hf
      refine ⟨[a], u ++ [b], v, ?_, ?_, ?_⟩
      · simp
      · simp [hm', hbc, List.append_assoc]
      · simp [hm', hbc, List.append_assoc]
    · have hab : a = b := hr hs
      refine ⟨[], a :: u, c :: v, by simp, ?_, ?_⟩
      · simp [hm', hab, List.append_assoc]
      · simp [hm']

private theorem project_local (w : List (Fin 4)) {t p : Nat} (ht : t < 18)
    (h : squareAt (encode w) t p) :
    ∃ v, List.SquareStep w v ∧ encode v = deleteHalf (encode w) t p := by
  have hm := multiple_period w ht h
  have he : p = 18 * (p / 18) := by omega
  rw [he] at h ⊢
  by_cases ht' : t = 0
  · subst t
    exact project_aligned w h
  · exact project_offset w (by omega) ht h

/-- Every ternary contraction from an encoded word is an encoded source contraction. -/
theorem project_step {u : List (Fin 4)} {v : List (Fin 3)} (h : List.SquareStep (encode u) v) :
    ∃ u', List.SquareStep u u' ∧ encode u' = v := by
  obtain ⟨i,p,hs,hv⟩ := squareAt_of_step h
  let q := i / 18
  let t := i % 18
  let x := u.take q
  let y := u.drop q
  have ht : t < 18 := Nat.mod_lt _ (by decide)
  have hi : i = 18 * q + t := by dsimp [q,t]; omega
  have hb := hs.2.1
  simp only [encode_length] at hb
  have hx : x.length = q := by
    simp only [x, List.length_take]
    dsimp [q]
    omega
  have henc : encode x ++ encode y = encode u := by
    rw [← encode_append, List.take_append_drop]
  rw [← henc, hi, ← hx, ← encode_length] at hs hv
  obtain ⟨z,hz,he⟩ := project_local y ht ((squareAt_shift (encode x) (encode y) t p).mp hs)
  rw [deleteHalf_shift] at hv
  refine ⟨x ++ z, ?_, by rw [encode_append, he, hv]⟩
  obtain ⟨a,b,c,hb',hy,hresult⟩ := hz
  have hu : x ++ y = u := List.take_append_drop q u
  refine ⟨x ++ a,b,c,hb',?_,?_⟩
  · rw [← hu, hy]
    simp only [List.append_assoc]
  · rw [hresult]
    simp only [List.append_assoc]

theorem inputs : Inputs := ⟨encode_injective, lift_step, project_step⟩

/-- Encoding identifies the sets of distinct terminal square reducts. -/
theorem squareReducts_eq_image (u : List (Fin 4)) :
    (encode u).squareReducts = encode '' u.squareReducts := reducts_encode inputs u

/-- Every positive integer occurs as an exact ternary terminal reduct count. -/
theorem all_positive : Claim := main_of_inputs inputs

theorem has_eighty : List.TernaryReductMissingCountProblem80 :=
  all_positive 80 (by decide)

theorem no_missing_positive : ¬ List.TernaryReductMissingValuesConjecture := by
  intro h
  have he : {k : ℕ | 0 < k ∧ ¬ ∃ w : List (Fin 3), w.squareReductCount = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hk, hmiss⟩ => hmiss (all_positive k (by omega))
  rw [List.TernaryReductMissingValuesConjecture, he] at h
  exact h Set.finite_empty

#print axioms cuts_cert
#print axioms sync_cert
#print axioms windows_cert_00
#print axioms project_step
#print axioms squareReducts_eq_image
#print axioms all_positive
#print axioms has_eighty
#print axioms no_missing_positive

end TernaryReducts
