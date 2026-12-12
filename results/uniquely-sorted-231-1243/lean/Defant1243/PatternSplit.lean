import Defant1243.Patterns
import Mathlib.Tactic

namespace Defant1243

private theorem cut_sublist {p L R : List Nat} (hs : p.Sublist (L ++ R)) :
    ∃ i ≤ p.length, (p.take i).Sublist L ∧ (p.drop i).Sublist R := by
  obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp hs
  exact ⟨u.length, by simp, by simpa only [List.take_left], by simpa only [List.drop_left]⟩

private theorem pair_of_1243 {a b c d : Nat} :
    [a,b].Sublist [a,b,c,d] :=
  List.sublist_append_left [a,b] [c,d]

/-- Albert's split, stated for separated blocks of distinct labels. -/
theorem avoids1243_split {L R : List Nat} {M : Nat}
    (hl : ∀ x ∈ L, x < M) (hr : ∀ x ∈ R, x < M)
    (sep : ∀ x ∈ L, ∀ y ∈ R, x < y) (nd : L.Nodup) :
    avoids1243 (L ++ M :: R) ↔
      avoids1243 L ∧ avoids1243 R ∧
        (L ≠ [] → R ≠ [] → L.Pairwise (· > ·) ∧ avoids132 R) := by
  constructor
  · intro ha
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d hs
      exact ha a b c d (List.sublist_append_of_sublist_left hs)
    · intro a b c d hs
      exact ha a b c d (List.sublist_append_of_sublist_right (hs.cons M))
    · intro hln hrn
      obtain ⟨l, hml⟩ := List.exists_mem_of_ne_nil L hln
      obtain ⟨r, hmr⟩ := List.exists_mem_of_ne_nil R hrn
      constructor
      · apply List.pairwise_iff_forall_sublist.mpr
        intro a b hab
        have hma : a ∈ L := hab.subset (by simp)
        have hmb : b ∈ L := hab.subset (by simp)
        have hdiff : a ≠ b := by simpa using nd.sublist hab
        have hbr := sep b hmb r hmr
        have hrM := hr r hmr
        have h := ha a b M r (hab.append ((List.singleton_sublist.mpr hmr).cons_cons M))
        omega
      · intro a b c hs hac
        have hla := sep l hml a (hs.subset (by simp))
        exact ha l a b c ((List.singleton_sublist.mpr hml).append (hs.cons M))
          ⟨hla, hac.1, hac.2⟩
  · rintro ⟨hL, hR, hboth⟩ a b c d hs ⟨hab, hbd, hdc⟩
    obtain ⟨i, hi, hp, hq⟩ := cut_sublist hs
    change i ≤ 4 at hi
    interval_cases i
    · change [a,b,c,d].Sublist (M :: R) at hq
      rcases List.cons_sublist_cons'.mp hq with hsuffix | ⟨rfl, hsuffix⟩
      · exact hR a b c d hsuffix ⟨hab, hbd, hdc⟩
      · have := hr b (hsuffix.subset (by simp))
        omega
    · change [a].Sublist L at hp
      change [b,c,d].Sublist (M :: R) at hq
      rcases List.cons_sublist_cons'.mp hq with hsuffix | ⟨rfl, hsuffix⟩
      · have hln : L ≠ [] := by intro he; simp [he] at hp
        have hrn : R ≠ [] := by intro he; simp [he] at hsuffix
        exact (hboth hln hrn).2 b c d hsuffix ⟨hbd, hdc⟩
      · have := hr d (hsuffix.subset (by simp))
        omega
    · change [a,b].Sublist L at hp
      change [c,d].Sublist (M :: R) at hq
      have hln : L ≠ [] := by intro he; simp [he] at hp
      have hmr : d ∈ R := by
        rcases List.cons_sublist_cons'.mp hq with hq | ⟨_, hq⟩
        · exact hq.subset (by simp)
        · exact hq.subset (by simp)
      have hrn : R ≠ [] := by intro he; simp [he] at hmr
      have hba := (hboth hln hrn).1.forall_sublist hp
      omega
    · change [a,b,c].Sublist L at hp
      change [d].Sublist (M :: R) at hq
      have hmc : c ∈ L := hp.subset (by simp)
      rcases List.cons_sublist_cons'.mp hq with hq | ⟨rfl, _⟩
      · have := sep c hmc d (hq.subset (by simp))
        omega
      · have := hl c hmc
        omega
    · exact hL a b c d hp ⟨hab, hbd, hdc⟩

/-- For the auxiliary avoidance class, a separated split has an empty side. -/
theorem avoids132_split {L R : List Nat} {M : Nat}
    (hl : ∀ x ∈ L, x < M) (hr : ∀ x ∈ R, x < M)
    (sep : ∀ x ∈ L, ∀ y ∈ R, x < y) :
    avoids132 (L ++ M :: R) ↔
      avoids132 L ∧ avoids132 R ∧ (L = [] ∨ R = []) := by
  constructor
  · intro ha
    refine ⟨?_, ?_, ?_⟩
    · intro a b c hs
      exact ha a b c (List.sublist_append_of_sublist_left hs)
    · intro a b c hs
      exact ha a b c (List.sublist_append_of_sublist_right (hs.cons M))
    · by_contra hn
      push Not at hn
      obtain ⟨l, hml⟩ := List.exists_mem_of_ne_nil L hn.1
      obtain ⟨r, hmr⟩ := List.exists_mem_of_ne_nil R hn.2
      exact ha l M r ((List.singleton_sublist.mpr hml).append
        ((List.singleton_sublist.mpr hmr).cons_cons M)) ⟨sep l hml r hmr, hr r hmr⟩
  · rintro ⟨hL, hR, hside⟩ a b c hs ⟨hac, hcb⟩
    obtain ⟨i, hi, hp, hq⟩ := cut_sublist hs
    change i ≤ 3 at hi
    interval_cases i
    · change [a,b,c].Sublist (M :: R) at hq
      rcases List.cons_sublist_cons'.mp hq with hsuffix | ⟨rfl, hsuffix⟩
      · exact hR a b c hsuffix ⟨hac, hcb⟩
      · have := hr c (hsuffix.subset (by simp))
        omega
    · change [a].Sublist L at hp
      change [b,c].Sublist (M :: R) at hq
      have hml : a ∈ L := hp.subset (by simp)
      have hmr : c ∈ R := by
        rcases List.cons_sublist_cons'.mp hq with hq | ⟨_, hq⟩
        · exact hq.subset (by simp)
        · exact hq.subset (by simp)
      rcases hside with rfl | rfl <;> simp_all
    · change [a,b].Sublist L at hp
      change [c].Sublist (M :: R) at hq
      have hml : b ∈ L := hp.subset (by simp)
      rcases List.cons_sublist_cons'.mp hq with hq | ⟨rfl, _⟩
      · have hmr : c ∈ R := hq.subset (by simp)
        rcases hside with rfl | rfl <;> simp_all
      · have := hl b hml
        omega
    · exact hL a b c hp ⟨hac, hcb⟩

theorem descending_avoids132 {L : List Nat} (hd : L.Pairwise (· > ·)) : avoids132 L := by
  intro a b c hs hc
  have hab := hd.forall_sublist ((List.sublist_append_left [a,b] [c]).trans hs)
  omega

theorem descending_avoids1243 {L : List Nat} (hd : L.Pairwise (· > ·)) : avoids1243 L := by
  intro a b c d hs h
  have hab := hd.forall_sublist (pair_of_1243.trans hs)
  omega

theorem avoids132_add (w : List Nat) (k : Nat) :
    avoids132 (w.map (·+k)) ↔ avoids132 w := by
  constructor
  · intro ha a b c hs hh
    apply ha (a+k) (b+k) (c+k) (hs.map (·+k))
    omega
  · intro ha a b c hs hh
    have hmin (x : Nat) (hx : x ∈ [a,b,c]) : k ≤ x := by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs.subset hx)
      omega
    have hsub := hs.map (·-k)
    simp only [List.map_cons, List.map_nil] at hsub
    have hinv : ((·-k) : Nat → Nat) ∘ (·+k) = id := by
      funext x
      change x + k - k = x
      omega
    rw [List.map_map, hinv, List.map_id] at hsub
    have ha' := hmin a (by simp)
    have hb' := hmin b (by simp)
    have hc' := hmin c (by simp)
    exact ha _ _ _ hsub (by omega)

theorem avoids1243_add (w : List Nat) (k : Nat) :
    avoids1243 (w.map (·+k)) ↔ avoids1243 w := by
  constructor
  · intro ha a b c d hs hh
    apply ha (a+k) (b+k) (c+k) (d+k) (hs.map (·+k))
    omega
  · intro ha a b c d hs hh
    have hmin (x : Nat) (hx : x ∈ [a,b,c,d]) : k ≤ x := by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs.subset hx)
      omega
    have hsub := hs.map (·-k)
    simp only [List.map_cons, List.map_nil] at hsub
    have hinv : ((·-k) : Nat → Nat) ∘ (·+k) = id := by
      funext x
      change x + k - k = x
      omega
    rw [List.map_map, hinv, List.map_id] at hsub
    have ha' := hmin a (by simp)
    have hb' := hmin b (by simp)
    have hc' := hmin c (by simp)
    have hd' := hmin d (by simp)
    exact ha _ _ _ _ hsub (by omega)

end Defant1243
