import EPattern.Kinds

/-! If the machine does not halt, every candidate word is caught by a test. -/

namespace EPattern
open List

/-- Values for the five unary variables of a body. -/
def asg (n0 n1 c r s : ℕ) : ℕ → ℕ
  | 0 => n0 | 1 => n1 | 2 => c | 3 => r | _ => s

theorem lab_lt {h q : ℕ} (hq : q < h) : lab h q = q + 1 := by unfold lab; omega

theorem pre_eval {h q a b : ℕ} (hq : q < h) {ρ : ℕ → ℕ} {o p : List Sym} (r : List Sym)
    (ho : evB ρ o = rep 1 (a + 1)) (hp : evB ρ p = rep 1 (b + 1)) :
    evB ρ (pre h q o p ++ r) = 1 :: (cfg h (q, a, b) ++ evB ρ r) := by
  rw [evB_append, pre, evB_one, evB_append, evB_append, evB_append, evB_zs, evB_zs, ho, hp]
  simp [cfg, lab_lt hq, rep_succ 1 0]

theorem step_lt {M : Machine} {q a b : ℕ} {d : Config} (h : step M (q, a, b) = some d) :
    q < M.length := by
  by_contra hq
  have : M[q]? = none := getElem?_eq_none (by omega)
  simp [step, this] at h

theorem mem_tests_branch {M : Machine} {c : Config} {q : ℕ} {ins : Bool × Option ℕ}
    (hq : M[q]? = some ins) {br : Branch} (hb : br ∈ branches q ins) {t : Test}
    (ht : t ∈ branchTests M.length q br) : t ∈ tests M c := by
  have hl : q < M.length := (List.getElem?_eq_some_iff.mp hq).1
  simp only [tests, mem_append, mem_flatMap, mem_range, instrTests]
  exact .inr (.inr (.inr (.inr ⟨q, hl, br, ⟨ins, by simp [hq], hb⟩, ht⟩)))

theorem mem_tests_end {M : Machine} {c : Config} {i : ℕ} (hi : i < M.length + 2) :
    (true, false, one :: (zs (i + 1) ++ [ones 0])) ∈ tests M c := by
  simp only [tests, mem_append, mem_map, mem_range]
  exact .inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))

theorem cfg_last (h : ℕ) (c : Config) : ∃ u, cfg h c = u ++ [1] :=
  ⟨rep 0 (lab h c.1) ++ (rep 1 (c.2.1 + 1) ++ (rep 0 (h + 2) ++ rep 1 c.2.2)), by
    simp [cfg, rep_succ' 1 c.2.2]⟩

theorem Zo.length {Z : W} (h : Zo Z) : 0 < Z.length := by
  obtain ⟨⟨u, rfl⟩, -⟩ := h; simp

theorem walk {M : Machine} {c0 : Config} {D : W} (no : ∀ t ∈ tests M c0, ¬ Matches t D) :
    ∀ N : ℕ, ∀ Z : W, Z.length ≤ N → Zo Z → ∀ q a b X,
      D = X ++ 1 :: (cfg M.length (q, a, b) ++ Z) → Halts M (q, a, b) := by
  intro N
  induction N with
  | zero => intro Z h1 h2; have := h2.length; omega
  | succ N ih =>
    intro Z hN hZ q a b X hD
    cases hs : step M (q, a, b) with
    | none => exact .stop hs
    | some d =>
      refine .more hs ?_
      have hq := step_lt hs
      obtain ⟨ins, hins, br, hbr, hd, RA, RB, gA, gB, rA, rB⟩ := branch_cov hs
      have mem : ∀ {t}, t ∈ branchTests M.length q br → t ∈ tests M c0 :=
        fun ht => mem_tests_branch hins hbr ht
      -- a factor test after the current configuration
      have hit : ∀ (ρ : ℕ → ℕ) (o p r : List Sym) (Y : W),
          full (pre M.length q o p ++ r) ∈ branchTests M.length q br →
          evB ρ o = rep 1 (a + 1) → evB ρ p = rep 1 (b + 1) → Z = evB ρ r ++ Y → False := by
        intro ρ o p r Y hm ho hp hz
        refine no _ (mem hm) ⟨ρ, X, Y, ?_, by simp [full], by simp [full]⟩
        rw [full, pre_eval hq r ho hp, hD, hz]; simp
      -- the word cannot end with a label other than the final one
      have hend : ∀ (U : W) (i n : ℕ), i < M.length + 2 →
          D = U ++ 1 :: (rep 0 (i + 1) ++ rep 1 (n + 1)) → False := by
        intro U i n hi e
        refine no _ (mem_tests_end hi) ⟨fun _ => n, U, [], ?_, by simp, by simp⟩
        rw [e, evB_one, evB_append, evB_zs, evB_ones]; simp [rep_succ 1 0]
      obtain ⟨n0, bA⟩ := gA.base_ex _ _ rA
      obtain ⟨n1, bB⟩ := gB.base_ex _ _ rB
      have hlab : lab M.length br.2.2 = lab M.length d.1 := by rw [hd]
      have hlabC : lab M.length d.1 ≤ M.length + 1 := by unfold lab; omega
      obtain ⟨i, n, R, rfl, hR⟩ := cell hZ
      -- the next label
      have hi : i + 1 = lab M.length d.1 := by
        rcases Nat.lt_trichotomy (i + 1) (lab M.length d.1) with g | g | g
        · exfalso
          refine hit (asg n0 n1 0 0 0) _ _ (zs (i + 1) ++ [one]) (rep 1 n ++ R) ?_ (bA _ rfl)
            (bB _ rfl) (by rw [evB_append, evB_zs, evB_one]; simp [rep_succ 1])
          simp only [branchTests, mem_append, mem_map, mem_range]
          exact .inl ⟨i, by rw [hd]; unfold lab at g; omega, rfl⟩
        · exact g
        · exfalso
          refine hit (asg n0 n1 0 0 0) _ _ (zs (lab M.length br.2.2 + 1))
            (rep 0 (i + 1 - (lab M.length d.1 + 1)) ++ (rep 1 (n + 1) ++ R)) ?_ (bA _ rfl)
            (bB _ rfl) ?_
          · simp only [branchTests, mem_append, mem_singleton]
            exact .inr (.inl trivial)
          · rw [evB_zs, hlab, rep_add']; congr 2; omega
      rcases hR with rfl | hR
      · exact (hend (X ++ 1 :: rep 0 (lab M.length q) ++ (rep 1 (a + 1) ++
          (rep 0 (M.length + 2) ++ rep 1 b))) i n (by omega) (by
            rw [hD]; simp [cfg, rep_succ' 1 b])).elim
      -- the first counter
      have hn : n + 1 = d.2.1 + 1 := by
        by_contra hne
        obtain ⟨ow, how, r, s, hrs⟩ := gA.dev_ex _ _ (n + 1) rA (by omega) hne
        obtain ⟨h1, h2⟩ := hrs (asg n0 n1 0 r s) rfl rfl
        have hm : full (pre M.length q ow.1 br.2.1.1 ++ (zs (lab M.length br.2.2) ++ ow.2)) ∈
            branchTests M.length q br := by
          simp only [branchTests, mem_append, mem_map]
          exact .inr (.inr (.inl ⟨ow, how, rfl⟩))
        obtain ⟨u, hu⟩ := hR.1
        rcases h2 with h2 | ⟨hlt, h2⟩
        · exact hit _ _ _ _ u hm h1 (bB _ rfl) (by
            rw [evB_append, evB_zs, h2, hlab, hi, hu]; simp)
        · exact hit _ _ _ _ (rep 1 (n + 1 - (d.2.1 + 1 + 1)) ++ R) hm h1 (bB _ rfl) (by
            rw [evB_append, evB_zs, h2, hlab, hi, append_assoc, rep_add']; congr 3; omega)
      obtain ⟨i', n', R', rfl, hR'⟩ := cell hR
      -- the counter separator
      have hi' : i' = M.length + 1 := by
        rcases Nat.lt_trichotomy i' (M.length + 1) with g | g | g
        · exfalso
          refine hit (asg n0 n1 n 0 0) _ _
            (zs (lab M.length br.2.2) ++ (ones 2 :: (zs (i' + 1) ++ [one])))
            (rep 1 n' ++ R') ?_ (bA _ rfl) (bB _ rfl) ?_
          · simp only [branchTests, mem_append, mem_map, mem_range]
            exact .inr (.inr (.inr (.inl ⟨i', g, rfl⟩)))
          · rw [evB_append, evB_zs, evB_ones, evB_append, evB_zs, evB_one, hlab, hi]
            simp [asg, rep_succ 1 n', rep_succ 1 0]
        · exact g
        · exfalso
          refine hit (asg n0 n1 n 0 0) _ _
            (zs (lab M.length br.2.2) ++ (ones 2 :: zs (M.length + 3)))
            (rep 0 (i' + 1 - (M.length + 3)) ++ (rep 1 (n' + 1) ++ R')) ?_
            (bA _ rfl) (bB _ rfl) ?_
          · simp only [branchTests, mem_append, mem_singleton]
            exact .inr (.inr (.inr (.inr (.inl trivial))))
          · rw [evB_append, evB_zs, evB_ones, evB_zs, hlab, hi, append_assoc, append_assoc,
              rep_add']
            simp only [asg]; congr 4; omega
      rcases hR' with rfl | hR'
      · exact (hend (X ++ 1 :: (cfg M.length (q, a, b) ++ (rep 0 (i + 1) ++ rep 1 n)))
          i' n' (by omega) (by rw [hD]; simp [rep_succ' 1 n])).elim
      -- the second counter
      have hn' : n' + 1 = d.2.2 + 1 := by
        by_contra hne
        obtain ⟨ow, how, r, s, hrs⟩ := gB.dev_ex _ _ (n' + 1) rB (by omega) hne
        obtain ⟨h1, h2⟩ := hrs (asg n0 n1 n r s) rfl rfl
        have hm : full (pre M.length q br.1.1 ow.1 ++ (zs (lab M.length br.2.2) ++
            (ones 2 :: (zs (M.length + 2) ++ ow.2)))) ∈ branchTests M.length q br := by
          simp only [branchTests, mem_append, mem_map]
          exact .inr (.inr (.inr (.inr (.inr ⟨ow, how, rfl⟩))))
        obtain ⟨u, hu⟩ := hR'.1
        rcases h2 with h2 | ⟨hlt, h2⟩
        · exact hit _ _ _ _ u hm (bA _ rfl) h1 (by
            rw [evB_append, evB_zs, evB_ones, evB_append, evB_zs, h2, hlab, hi, hu, hi']
            simp [asg])
        · exact hit _ _ _ _ (rep 1 (n' + 1 - (d.2.2 + 1 + 1)) ++ R') hm (bA _ rfl) h1 (by
            rw [evB_append, evB_zs, evB_ones, evB_append, evB_zs, h2, hlab, hi, hi']
            simp only [append_assoc, rep_add', asg]; congr 5; omega)
      -- the next configuration has been read
      obtain ⟨u, hu⟩ := cfg_last M.length (q, a, b)
      refine ih R' ?_ hR' d.1 d.2.1 d.2.2 (X ++ 1 :: u) ?_
      · simp only [length_append, rep_length] at hN; omega
      · rw [hD, hu, hi, hn, hi', hn']; simp [cfg]

theorem flip_of_ne {a b : Fin 2} (h : a ≠ b) : flip b = a := by
  revert a b; decide

/-- A nonempty word compared with a fixed one: extension, prefix, or first difference. -/
theorem compare (w D : W) : (∃ Y, D = w ++ Y) ∨ (∃ n ≤ w.length, D = w.take n) ∨
    ∃ n < w.length, ∃ Y, D = w.take n ++ flip (w.getD n 0) :: Y := by
  induction w generalizing D with
  | nil => exact .inl ⟨D, rfl⟩
  | cons a w ih =>
    cases D with
    | nil => exact .inr (.inl ⟨0, by simp, rfl⟩)
    | cons b D =>
      by_cases hab : b = a
      · subst hab
        rcases ih D with ⟨Y, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, Y, h⟩
        · exact .inl ⟨Y, by rw [h]; rfl⟩
        · exact .inr (.inl ⟨n + 1, by simpa using hn, by rw [h]; simp⟩)
        · exact .inr (.inr ⟨n + 1, by simpa using hn, Y, by simp [h]⟩)
      · exact .inr (.inr ⟨0, by simp, D, by simp [flip_of_ne hab]⟩)

/-- Without halting, some test matches any given word that begins with `0` and ends with `1`. -/
theorem detect {M : Machine} {c : Config} (hc : ¬ Halts M c) {D : W} (hD : Zo D) :
    ∃ t ∈ tests M c, Matches t D := by
  by_contra hno
  push Not at hno
  rcases compare (start M.length c) D with ⟨Y, h⟩ | ⟨n, hn, h⟩ | ⟨n, hn, Y, h⟩
  · refine hc (walk hno _ (0 :: Y) le_rfl ⟨⟨_, rfl⟩, ?_⟩ c.1 c.2.1 c.2.2 (rep 0 (M.length + 4)) ?_)
    · obtain ⟨u, hu⟩ := hD.2
      rcases eq_nil_or_concat Y with rfl | ⟨Y', a, rfl⟩
      · have := congrArg reverse (h.symm.trans hu); simp [start] at this
      · have := congrArg reverse (h.symm.trans hu)
        simp [start] at this
        exact ⟨0 :: Y', by simp [← this.1]⟩
    · rw [h]; simp [start]
  · cases n with
    | zero => have := hD.length; simp [h] at this
    | succ n =>
      refine hno (true, false, lit ((start M.length c).take (n + 1))) ?_
        ⟨fun _ => 0, [], [], by simp [evB_lit, h], by simp, by simp⟩
      simp only [tests, mem_append, mem_map, mem_range]
      exact .inr (.inr (.inl ⟨n, by omega, rfl⟩))
  · refine hno (false, true,
        lit ((start M.length c).take n ++ [flip ((start M.length c).getD n 0)])) ?_
      ⟨fun _ => 0, [], Y, by simp only [evB_lit]; rw [h]; simp, by simp, by simp⟩
    simp only [tests, mem_append, mem_map, mem_range]
    exact .inr (.inl ⟨n, hn, rfl⟩)

end EPattern
