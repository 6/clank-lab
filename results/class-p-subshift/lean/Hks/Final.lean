import Hks.Action
import Hks.Squares
import Hks.Ratio
import Hks.NoSplit

/-! Exact lengths, cut transfer and the headline theorems. -/

namespace HKS.Proof
open HKS

/-! ### The two tilings of one symmetric point -/

theorem foldH {y : ℤ → Y} {σ : ℤ} (hy : Pt h y) (S : Sym y σ) (n : ℕ) :
    ∃ κ, Img (it h n) y y κ ∧ ∀ c, κ c + κ (σ + 1 - c) = σ + 1 := by
  induction n with
  | zero => exact ⟨id, ⟨fun c => by simp [it], fun c => by simp [it, seg]⟩, fun c => by simp⟩
  | succ n ih =>
    obtain ⟨κ, I, hc⟩ := ih
    obtain ⟨κ1, I1, h1⟩ := C1_symFixed y σ hy S
    refine ⟨κ1 ∘ κ, ?_, fun c => ?_⟩
    · have := B2_imgComp _ _ _ _ _ _ _ _ _ _ I I1
      have e : it h (n + 1) = fun l => (it h n l).flatMap h := by funext l; exact iterSucc h n l
      rw [e]; exact this
    · have a := h1 (κ c); have b := hc c
      simp only [Function.comp]
      rw [show κ (σ + 1 - c) = σ + 1 - κ c by omega]; exact a

section
variable {f : Rule} {p : W} {y : ℤ → Y} {x : ℤ → X} {κe : ℤ → ℤ} {σ τ : ℤ} {ell : ℕ}

theorem Return.blocks (R : Return f p y x κe σ τ ell) (n : ℕ) :
    ∃ κ, Img (block n) y x κ ∧ ∀ c, κ c + κ (σ + 1 - c) = τ + 1 := by
  obtain ⟨κ, I, hc⟩ := foldH R.point R.symY n
  refine ⟨κe ∘ κ, B2_imgComp _ _ _ _ _ _ _ _ _ _ I R.enc, fun c => ?_⟩
  have a := R.axis (κ c); have b := hc c
  simp only [Function.comp]
  rw [show κ (σ + 1 - c) = σ + 1 - κ c by omega]; exact a

theorem Return.images (R : Return f p y x κe σ τ ell) {φ : Y → W} {κ0 : ℤ → ℤ}
    (I0 : Img φ y x κ0) (h0 : ∀ c, κ0 c + κ0 (σ + 1 - c) = τ + 1) {m : ℕ} (hm : ell ∣ m) :
    ∃ κ', Img (it f m) x x κ' ∧ Img (fun l => (φ l).flatMap (it f m)) y x (κ' ∘ κ0) ∧
      ∀ c, κ' (κ0 c) + κ' (κ0 (σ + 1 - c)) + (corr f p m).length = τ + 1 := by
  obtain ⟨κ, I, hc⟩ := R.back m hm
  refine ⟨κ, I, B2_imgComp _ _ _ _ _ _ _ _ _ _ I0 I, fun c => ?_⟩
  have a := h0 c; have b := hc (κ0 c)
  rw [show κ0 (σ + 1 - c) = τ + 1 - κ0 c by omega]; exact b

theorem doubled (hy : Pt h y) :
    ∃ B : ℕ, ∀ l, ∃ c : ℤ, |c| ≤ B ∧ y c = l ∧ y (c + 1) = l := by
  have K : ∀ n l (w : List Y), w <:+: it h n l → Legal h w := by
    rintro n l w ⟨r, t, e⟩; exact ⟨n, l, r, t, e.symm⟩
  have L : ∀ l : Y, Legal h [l, l] := by
    intro l
    cases l
    · exact K 1 .i _ (by decide)
    · exact K 1 .j _ (by decide)
    · exact K 1 .i _ (by decide)
    · exact K 1 .j _ (by decide)
  have H : ∀ l, ∃ c : ℤ, y c = l ∧ y (c + 1) = l := by
    intro l
    obtain ⟨c, hc⟩ := A2_everyWord y hy _ (L l)
    rw [seg_eq_list] at hc
    exact ⟨c, by simpa using hc 0 (by simp), by simpa using hc 1 (by simp)⟩
  choose c h1 h2 using H
  refine ⟨∑ l, (c l).natAbs, fun l => ⟨c l, ?_, h1 l, h2 l⟩⟩
  have := Finset.single_le_sum (f := fun l => (c l).natAbs) (fun i _ => Nat.zero_le _)
    (Finset.mem_univ l)
  have : (c l).natAbs ≤ ∑ l, (c l).natAbs := this
  rw [Int.abs_eq_natAbs]; exact_mod_cast this
end

theorem len_sum (A : Y → W) (w : List Y) :
    ((w.flatMap A).length : ℤ) = (w.map fun l => ((A l).length : ℤ)).sum := by
  induction w with
  | nil => simp
  | cons l w ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
                   push_cast; rw [ih]

theorem it_add (n k : ℕ) (l : Y) : it h (n + k) l = (it h k l).flatMap (it h n) := by
  rw [← up_single, ← up_single, ← up_flat]
  have : ∀ (w : List Y), up (n + k) w = up n (up k w) := by
    intro w
    induction n with
    | zero => simp [up]
    | succ n ih => rw [Nat.succ_add]; simp only [up]; rw [ih]
  exact this _

theorem G4_lengths :
    ∀ f p y x κe σ τ ell, Pre f p → Nonerasing f → Keeps f → Expands f →
      Return f p y x κe σ τ ell →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ell ∣ m ∧
        ∀ l, ((e l).flatMap (it f m)).length = (block n l).length := by
  intro f p y x κe σ τ ell _ ne keep ex R
  obtain ⟨ν, F⟩ := E2_freq
  obtain ⟨lam, E⟩ := E3_eigen ν f F ne keep ex
  obtain ⟨K, hK, runs⟩ := D2_runsS
  have hx : Pt s x := encPt R.point R.enc
  obtain ⟨B, hB⟩ := doubled R.point
  let M := σ.natAbs + 2
  obtain ⟨k, hk⟩ := G4b_close ν f p lam F E ell (10 * K * (B + 2) * M) R.pos
  obtain ⟨m, n, δ, -, m0, n0, hd, hp, H⟩ := hk 0
  refine ⟨m, n, m0, n0, hd, ?_⟩
  obtain ⟨κ1, I1, c1⟩ := R.blocks k
  obtain ⟨κ', -, I1', c1'⟩ := R.images I1 c1 hd
  obtain ⟨κ2, I2, c2⟩ := R.blocks (n + k)
  have start : |(κ' ∘ κ1) 0 - κ2 0| ≤ ((M * δ : ℕ) : ℤ) := by
    have d := drift I1' I2 δ (fun l => (H l).1) (σ + 1)
    have a1 := c1' 0; have a2 := c2 0
    simp only [sub_zero, Function.comp] at a1 a2 d ⊢
    have hs : |σ + 1| ≤ (σ.natAbs : ℤ) + 1 := by
      rw [abs_le]; omega
    have d2 : |σ + 1| * (δ : ℤ) ≤ ((σ.natAbs : ℤ) + 1) * δ :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    have hp' : ((corr f p m).length : ℤ) ≤ δ := by exact_mod_cast hp
    have hp0 : (0 : ℤ) ≤ (corr f p m).length := by positivity
    have w0 : (0 : ℤ) ≤ (σ.natAbs : ℤ) * δ := by positivity
    have eM : ((M * δ : ℕ) : ℤ) = (σ.natAbs : ℤ) * δ + 2 * δ := by simp only [M]; push_cast; ring
    rw [eM]
    have d := abs_le.1 (d.trans d2)
    rw [abs_le]; constructor <;> linarith
  have mono : ∀ l, |(((block k l).flatMap (it f m)).length : ℤ) - (block (n + k) l).length| ≤
      ((M * δ : ℕ) : ℤ) := fun l => (H l).1.trans (by
    have : δ ≤ M * δ := Nat.le_mul_of_pos_left _ (by simp [M])
    exact_mod_cast this)
  have eq := G4a_rigid y x K B (M * δ) _ _ _ _ hK
    (fun c n t ht hp => by simpa using runs _ t (hx c n) ht hp) hB I1' I2 start mono (fun l => by
      calc _ = 10 * K * (B + 2) * M * δ := by ring
        _ < _ := (H l).2)
  have := G3_cancel k (fun l => (((e l).flatMap (it f m)).length : ℤ))
    (fun l => ((block n l).length : ℤ)) fun l => by
      rw [← len_sum, ← len_sum]
      have h1 := eq l
      simp only [block] at h1 ⊢
      rw [it_add n k l, List.flatMap_assoc, List.flatMap_assoc] at h1
      exact_mod_cast h1
  intro l
  exact_mod_cast congrFun this l

/-! ### Moving the cuts by half the correction word -/

/-- With equal tile lengths the two tilings differ by one constant. -/
theorem const_drift {y : ℤ → Y} {x : ℤ → X} {φ ψ : Y → W} {κ κ' : ℤ → ℤ} (I : Img φ y x κ)
    (I' : Img ψ y x κ') (H : ∀ l, (φ l).length = (ψ l).length) (c : ℤ) :
    κ c - κ' c = κ 0 - κ' 0 := by
  have := drift I I' 0 (fun l => by simp [H l]) c
  simp at this; omega

theorem half {f : Rule} {p : W} {y : ℤ → Y} {x : ℤ → X} {κe : ℤ → ℤ} {σ τ : ℤ} {ell m n : ℕ}
    (R : Return f p y x κe σ τ ell) (hm : ell ∣ m)
    (H : ∀ l, ((e l).flatMap (it f m)).length = (block n l).length) :
    ∃ κ' κ2 : ℤ → ℤ, Img (it f m) x x κ' ∧
      Img (fun l => (e l).flatMap (it f m)) y x (κ' ∘ κe) ∧ Img (block n) y x κ2 ∧
      ∀ c, 2 * (κ2 c - κ' (κe c)) = (corr f p m).length := by
  obtain ⟨κ', I0, I1, c1⟩ := R.images R.enc R.axis hm
  obtain ⟨κ2, I2, c2⟩ := R.blocks n
  refine ⟨κ', κ2, I0, I1, I2, fun c => ?_⟩
  have a := c1 c; have b := c2 c
  have d1 := const_drift I1 I2 H c
  have d2 := const_drift I1 I2 H (σ + 1 - c)
  simp only [Function.comp] at d1 d2
  omega

theorem H1_even :
    ∀ f p y x κe σ τ ell m n, Return f p y x κe σ τ ell → ell ∣ m →
      (∀ l, ((e l).flatMap (it f m)).length = (block n l).length) →
      Even (corr f p m).length := by
  intro f p y x κe σ τ ell m n R hm H
  obtain ⟨κ', κ2, -, -, -, hc⟩ := half R hm H
  have := hc 0
  rw [← Int.even_coe_nat]
  exact ⟨κ2 0 - κ' (κe 0), by omega⟩

/-- Every image under `f^m`, followed by `p_m`, begins with `p_m`. -/
theorem corr_prefix {f : Rule} {p : W} (hf : Pre f p) (m : ℕ) (w : W) :
    corr f p m <+: w.flatMap (it f m) ++ corr f p m := by
  obtain ⟨-, q, -, e⟩ := hf
  have beg : ∀ t : W, p <+: t.flatMap f ++ p := by
    intro t
    cases t with
    | nil => simp
    | cons l t => rw [List.flatMap_cons, e]; exact ⟨q l ++ t.flatMap f ++ p, by simp⟩
  induction m with
  | zero => simp [corr]
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := beg t
    refine ⟨u, ?_⟩
    have e1 : w.flatMap (it f (m + 1)) = (w.flatMap (it f m)).flatMap f := by
      rw [List.flatMap_assoc]; congr 1; funext l; exact iterSucc f m l
    calc corr f p (m + 1) ++ u = (corr f p m).flatMap f ++ (p ++ u) := by simp [corr]
      _ = (corr f p m ++ t).flatMap f ++ p := by rw [hu]; simp
      _ = _ := by rw [ht, e1]; simp [corr]

theorem take_prefix_self {r w : W} {c : W} (hr : r <+: c) (hc : c <+: w ++ c) : r <+: w ++ r :=
  List.prefix_of_prefix_length_le (hr.trans hc) ((List.prefix_append_right_inj w).2 hr) (by simp)

theorem H2_recentre :
    ∀ f p m k, Pre f p → 2 * k = (corr f p m).length →
      ∃ g : Rule, ∀ l, (corr f p m).take k ++ g l = it f m l ++ (corr f p m).take k := by
  intro f p m k hf _
  have : ∀ l, (corr f p m).take k <+: it f m l ++ (corr f p m).take k := fun l =>
    take_prefix_self (List.take_prefix _ _) (by simpa using corr_prefix hf m [l])
  choose g hg using this
  exact ⟨g, hg⟩

theorem it_ne {f : Rule} (ne : Nonerasing f) (m : ℕ) (l : X) : it f m l ≠ [] := by
  induction m with
  | zero => simp [it]
  | succ m ih =>
    rw [iterSucc]
    intro h0
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ih
    exact ne a (List.flatMap_eq_nil_iff.1 h0 a ha)

theorem len_le_flat {f : Rule} (ne : Nonerasing f) (w : W) : w.length ≤ (w.flatMap f).length := by
  have := flatMap_len_ge (φ := f) (M := 1) (fun l => List.length_pos_iff.2 (ne l)) w
  omega

/-- After every raw cut the point reads `p_m`. -/
theorem reads_corr {f : Rule} {p : W} (hf : Pre f p) (ne : Nonerasing f) {m : ℕ}
    {x x' : ℤ → X} {κ : ℤ → ℤ} (I : Img (it f m) x x' κ) (c : ℤ) :
    seg x' (κ c) (corr f p m).length = corr f p m := by
  set N := (corr f p m).length
  obtain ⟨w1, w2⟩ := I.window c N
  set w := (seg x c N).flatMap (it f m)
  have hl : N ≤ w.length := by
    have := len_le_flat (f := it f m) (it_ne ne m) (seg x c N)
    rwa [seg_length] at this
  have pre : corr f p m <+: w :=
    List.prefix_of_prefix_length_le (corr_prefix hf m _) (List.prefix_append _ _) hl
  have h1 := seg_sub x' (κ c) w.length 0 N (by omega)
  rw [w2] at h1
  simp only [List.drop_zero, Nat.cast_zero, add_zero] at h1
  rw [← h1]; exact (List.prefix_iff_eq_take.1 pre).symm

theorem forcePre {f : Rule} {p : W} (hf : Pre f p) (ne : Nonerasing f) (keep : Keeps f)
    (ex : Expands f) : ∃ (n : ℕ) (g : Rule), ∀ l, (e l).flatMap g = block (n + 1) l := by
  obtain ⟨y, x, κe, σ, τ, ell, R⟩ := F4_return f p hf ne keep
  obtain ⟨m, n, -, n0, hd, H⟩ := G4_lengths f p y x κe σ τ ell hf ne keep ex R
  obtain ⟨k, hk⟩ := H1_even f p y x κe σ τ ell m n R hd H
  obtain ⟨g, hg⟩ := H2_recentre f p m k hf (by omega)
  obtain ⟨κ', κ2, I0, I1, I2, hc⟩ := half R hd H
  set r := (corr f p m).take k with hr
  have rl : r.length = k := by rw [hr, List.length_take]; omega
  have hG : ∀ w : W, r ++ w.flatMap g = w.flatMap (it f m) ++ r := by
    intro w
    induction w with
    | nil => simp
    | cons l w ih => rw [List.flatMap_cons, ← List.append_assoc, hg, List.append_assoc, ih]; simp
  refine ⟨n - 1, g, fun l => ?_⟩
  rw [Nat.sub_add_cancel n0]
  obtain ⟨B, hB⟩ := doubled R.point
  obtain ⟨c, -, hy, -⟩ := hB l
  have rd2 := I2.read c
  have rd1 := I1.read c
  rw [hy] at rd1 rd2
  have len : ((e l).flatMap g).length = (block n l).length := by
    have := congrArg List.length (hG (e l))
    simp only [List.length_append] at this
    have := H l; omega
  have rdr : seg x (κ' (κe c) + ((e l).flatMap (it f m)).length) k = r := by
    have h1 := I1.step c
    simp only [Function.comp, hy] at h1
    rw [← h1]
    have h2 := reads_corr hf ne I0 (κe (c + 1))
    have h3 := seg_sub x (κ' (κe (c + 1))) (corr f p m).length 0 k (by omega)
    rw [h2] at h3
    simpa using h3.symm
  have whole : seg x (κ' (κe c)) (((e l).flatMap (it f m)).length + k) = r ++ (e l).flatMap g := by
    rw [seg_add, rdr, hG]; congr 1
  have h4 := seg_sub x (κ' (κe c)) (((e l).flatMap (it f m)).length + k) k (block n l).length
    (by rw [H l]; omega)
  rw [whole] at h4
  have e1 : κ' (κe c) + (k : ℤ) = κ2 c := by have := hc c; omega
  rw [e1, rd2] at h4
  rw [← h4, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append, ← len, List.take_length]

theorem H3_forceCutsGen :
    ∀ f, Nonerasing f → mirror f → Keeps f → Expands f →
      ∃ (n : ℕ) (g : Rule), ∀ l, (e l).flatMap g = block (n + 1) l := by
  rintro f ne ⟨p, hp, q, hq, h1 | h1⟩ keep ⟨l, hl⟩
  · exact forcePre ⟨hp, q, hq, h1⟩ ne keep ⟨l, hl⟩
  · have ef : f = fun l => q l ++ p := funext h1
    have len : ∀ l, (p ++ q l).length = (f l).length := by
      intro l; rw [h1]; simp only [List.length_append]; omega
    refine forcePre (f := fun l => p ++ q l) ⟨hp, q, hq, fun _ => rfl⟩ (fun l => ?_)
      (F1_suffixToPrefix p q (ef ▸ keep)) ⟨l, by rw [len]; exact hl⟩
    exact List.length_pos_iff.1 (by rw [len]; exact List.length_pos_iff.2 (ne l))

/-! ### Rules with the same language -/

theorem keeps_of_lang {f : Rule} (hl : ∀ w, legal f w ↔ legal s w) : Keeps f := by
  intro w hw
  obtain ⟨n, l, r, t, e⟩ := (hl w).2 hw
  refine (hl _).1 ⟨n + 1, l, r.flatMap f, t.flatMap f, ?_⟩
  rw [iterSucc, e]; simp

/-- If every image is one letter then no word of length two is legal. -/
theorem not_unit {f : Rule} (hl : ∀ w, legal f w ↔ legal s w) (h1 : ∀ l, (f l).length = 1) :
    False := by
  have len : ∀ n l, (it f n l).length = 1 := by
    intro n l
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 ih
      rw [iterSucc, ha]; simpa using h1 a
  obtain ⟨w, hw, -, h2⟩ := longPal 2
  obtain ⟨n, l, r, t, e⟩ := (hl w).2 hw
  have := congrArg List.length e
  rw [len] at this
  simp only [List.length_append] at this
  omega

theorem expands_of {f : Rule} (ne : Nonerasing f) (h : ¬ ∀ l, (f l).length = 1) : Expands f := by
  push Not at h
  obtain ⟨l, hl⟩ := h
  have := List.length_pos_iff.2 (ne l)
  exact ⟨l, by omega⟩

theorem H4_primitiveCase :
    ∀ f, prim f → (∀ w, legal f w ↔ legal s w) → Nonerasing f ∧ Keeps f ∧ Expands f := by
  rintro f ⟨n, hn, H⟩ hl
  have ne : Nonerasing f := by
    intro l h0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have := H l .z
    simp [it, h0] at this
  exact ⟨ne, keeps_of_lang hl, expands_of ne fun h => not_unit hl h⟩

theorem H5_forceCuts :
    ∀ f, prim f → mirror f → (∀ w, legal f w ↔ legal s w) →
      ∃ (n : ℕ) (g : Rule), ∀ l, (e l).flatMap g = block (n + 1) l := by
  intro f hf hm hl
  obtain ⟨a, b, c⟩ := H4_primitiveCase f hf hl
  exact H3_forceCutsGen f a hm b c

theorem inputs : Inputs := ⟨H5_forceCuts, N3_noSplit⟩

/-- The headline theorem, for the frozen definition `HKS.Claim`. -/
theorem claim : Claim := main_of_inputs inputs

/-- The last step of the frozen `main_of_inputs`, for any `g`. -/
theorem no_cuts (n : ℕ) (g : Rule) (he : ∀ l, (e l).flatMap g = block (n + 1) l) : False := by
  have ha : (g .u ++ g .v) ++ (g .v ++ g .u) = (Q n ++ P n) ++ (P n ++ Q n) := by
    simpa [block, it, e, A, h, Q, P, List.append_assoc] using he .a
  have hb : g .d ++ (g .v ++ g .d) = (Q n ++ P n) ++ (Q n ++ (P n ++ Q n)) := by
    simpa [block, it, e, B, h, Q, P, List.append_assoc] using he .b
  obtain ⟨hw, hwpos, _⟩ := balance n
  have neP : P n ≠ [] := by intro eq; simp [eq, wt] at hwpos
  have neQ : Q n ≠ [] := by intro eq; simp [eq, wt] at hw; omega
  have len := congrArg List.length ha
  simp only [List.length_append] at len
  obtain ⟨hh, ht⟩ := List.append_inj ha (by simp only [List.length_append]; omega)
  have vv := rotate neQ neP (N3_noSplit n) hh ht
  rw [vv] at hb
  have hw' := congrArg wt hb
  simp only [wtApp] at hw'
  have mid := (splitWt hb (by simp only [wtApp]; omega)).2
  have same := (splitWt mid hw).1
  exact (N3_noSplit n (P n) (Q n) rfl (by rw [same])).elim neP neQ

theorem S1_strong :
    ∀ f, Nonerasing f → mirror f → Keeps f → ∀ l, (f l).length = 1 := by
  intro f ne hm keep
  by_contra h
  obtain ⟨n, g, he⟩ := H3_forceCutsGen f ne hm keep (expands_of ne h)
  exact no_cuts n g he

theorem S2_generators :
    ¬ ∃ f, Nonerasing f ∧ mirror f ∧ ∀ w, legal f w ↔ legal s w := by
  rintro ⟨f, ne, hm, hl⟩
  exact not_unit hl (S1_strong f ne hm (keeps_of_lang hl))

theorem keeps_it {f : Rule} (keep : Keeps f) (m : ℕ) : Keeps (it f m) := by
  induction m with
  | zero => intro w hw; simpa [it] using hw
  | succ m ih =>
    intro w hw
    have := keep _ (ih w hw)
    rw [List.flatMap_assoc] at this
    have e : it f (m + 1) = fun l => (it f m l).flatMap f := by funext l; exact iterSucc f m l
    rw [e]; exact this

/-- Legal words extend on both sides as far as wanted. -/
theorem extend (w : W) (hw : legal s w) (N : ℕ) :
    ∃ a b : W, a.length = N ∧ b.length = N ∧ legal s (a ++ w ++ b) := by
  obtain ⟨y, hy, -⟩ := sym_point_exists
  obtain ⟨x, κ, -, I⟩ := B1_imgExists _ _ e y 0 e_ne
  obtain ⟨n, l, r, t, hb⟩ := (A1_encode w).1 hw
  obtain ⟨c, hc⟩ := A2_everyWord y hy (it h n l) ⟨n, l, [], [], by simp⟩
  obtain ⟨-, w2⟩ := I.window c (it h n l).length
  rw [hc] at w2
  change seg x (κ c) (block n l).length = block n l at w2
  rw [hb] at w2
  have h1 := seg_sub x (κ c) (r ++ w ++ t).length r.length w.length (by simp)
  rw [w2] at h1
  have h2 : seg x (κ c + r.length) w.length = w := by rw [← h1]; simp
  set z := κ c + (r.length : ℤ)
  refine ⟨seg x (z - N) N, seg x (z + w.length) N, by simp, by simp, ?_⟩
  have := encPt hy I (z - N) (N + w.length + N)
  rw [seg_add, seg_add, sub_add_cancel, h2] at this
  rw [show z - (N : ℤ) + ((N + w.length : ℕ) : ℤ) = z + w.length by push_cast; ring] at this
  exact this

theorem S3_powerConjugate :
    ¬ ∃ (f f' : Rule) (m : ℕ) (c : W), Nonerasing f ∧ 0 < m ∧ mirror f' ∧
      ((∀ l, c ++ it f m l = f' l ++ c) ∨ (∀ l, it f m l ++ c = c ++ f' l)) ∧
      ∀ w, legal f w ↔ legal s w := by
  rintro ⟨f, f', m, c, ne, m0, hm, hc, hl⟩
  have keep := keeps_it (keeps_of_lang hl) m
  have ne' := it_ne ne m
  have len : ∀ l, (f' l).length = (it f m l).length := by
    intro l
    rcases hc with hc | hc <;>
    · have := congrArg List.length (hc l)
      simp only [List.length_append] at this; omega
  have nef : Nonerasing f' := fun l => List.length_pos_iff.1 (by
    rw [len]; exact List.length_pos_iff.2 (ne' l))
  have keep' : Keeps f' := by
    intro w hw
    obtain ⟨a, b, ha, hb, L⟩ := extend w hw c.length
    have L' := keep _ L
    rcases hc with hc | hc
    · have H : ∀ w : W, c ++ w.flatMap (it f m) = w.flatMap f' ++ c := by
        intro w
        induction w with
        | nil => simp
        | cons l w ih =>
          rw [List.flatMap_cons, ← List.append_assoc, hc, List.append_assoc, ih]; simp
      have h1 := H (a ++ w)
      rw [List.flatMap_append (f := f'), List.append_assoc] at h1
      have h2 := len_le_flat nef a
      obtain ⟨u, hu⟩ : c <+: a.flatMap f' := List.prefix_of_prefix_length_le
        (List.prefix_append c ((a ++ w).flatMap (it f m)))
        (by rw [h1]; exact List.prefix_append _ _) (by omega)
      rw [← hu, List.append_assoc] at h1
      have h3 := List.append_cancel_left h1
      refine legal_infix L' ⟨u, c ++ b.flatMap (it f m), ?_⟩
      rw [List.flatMap_append, h3]; simp
    · have H : ∀ w : W, w.flatMap (it f m) ++ c = c ++ w.flatMap f' := by
        intro w
        induction w with
        | nil => simp
        | cons l w ih =>
          rw [List.flatMap_cons, List.append_assoc, ih, ← List.append_assoc, hc]; simp
      have h1 := H (w ++ b)
      rw [List.flatMap_append (f := f'), ← List.append_assoc] at h1
      have h2 := len_le_flat nef b
      obtain ⟨u, hu⟩ : c <:+ b.flatMap f' := List.suffix_of_suffix_length_le
        (h1 ▸ List.suffix_append _ _) (List.suffix_append _ _) (by omega)
      rw [← hu, ← List.append_assoc] at h1
      have h3 := List.append_cancel_right h1
      refine legal_infix L' ⟨a.flatMap (it f m) ++ c, u, ?_⟩
      rw [List.append_assoc a, List.flatMap_append, h3]; simp
  have one := S1_strong f' nef hm keep'
  refine not_unit hl fun l => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have h1 : (it f (m + 1) l).length = 1 := by rw [← len]; exact one l
  have h2 : (it f (m + 1) l).length = ((f l).flatMap (it f m)).length := rfl
  have h3 := len_le_flat (it_ne ne m) (f l)
  have h4 := List.length_pos_iff.2 (ne l)
  omega

/-- Everything together. -/
theorem headline :
    Claim ∧
    (∀ f : Rule, Nonerasing f → mirror f → Keeps f → ∀ l, (f l).length = 1) ∧
    ¬ ∃ (f f' : Rule) (m : ℕ) (c : W), Nonerasing f ∧ 0 < m ∧ mirror f' ∧
      ((∀ l, c ++ it f m l = f' l ++ c) ∨ (∀ l, it f m l ++ c = c ++ f' l)) ∧
      ∀ w, legal f w ↔ legal s w :=
  ⟨claim, S1_strong, S3_powerConjugate⟩

end HKS.Proof
