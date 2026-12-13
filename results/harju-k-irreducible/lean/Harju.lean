import Std

namespace Harju

abbrev T := Fin 3
abbrev G := Sum T (Option T)

def SF {α : Type} (s : List α) : Prop :=
  ∀ p x q, s = p ++ x ++ x ++ q → x = []

def pref (w : Nat → T) (n : Nat) := (List.range n).map w

def Free (w : Nat → T) := ∀ n, SF (pref w n)

def erase (w : Nat → T) (i k : Nat) : Nat → T :=
  fun j => if j < i then w j else w (j+k)

def InfiniteCase (k : Nat) : Prop :=
  ∃ w : Nat → T, Free w ∧ ∀ i, 0 < i → ¬ Free (erase w i k)

def Safe (k : Nat) (s : List T) : Prop :=
  ∀ u v z, s = u ++ v ++ z → u ≠ [] → v.length = k → z ≠ [] → ¬ SF (u ++ z)

def Exceptional (k n : Nat) : Prop :=
  (k = 1 ∧ (n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 12)) ∨
  (k = 2 ∧ n = 6) ∨ (k = 4 ∧ (n = 8 ∨ n = 9))

def ExistsAt (k n : Nat) : Prop :=
  ∃ s : List T, s.length = n ∧ SF s ∧ Safe k s

def Claim : Prop :=
  ∀ k : Nat, 0 < k → InfiniteCase k ∧ ∀ n : Nat, ExistsAt k n ↔ ¬ Exceptional k n

def Test {α : Type} (h : α → List T) : Prop :=
  (∀ x : List α, x.length ≤ 3 → SF x → SF (x.flatMap h)) ∧
  (∀ a b u v, h b = u ++ h a ++ v → a = b)

/-- Published inputs. The first is restricted to our two finite alphabets. -/
axiom bean (α : Type) (alphabet : α = T ∨ α = G) (h : α → List T) :
  Test h → ∀ x, SF x → SF (x.flatMap h)

axiom thue : ∃ w : Nat → T, Free w

/-- Delete after j letters in the first of two images. -/
def Blocked (A B : List T) (k : Nat) : Prop :=
  ∀ j, 1 ≤ j → j ≤ A.length →
    ∃ u v z, A ++ B = u ++ v ++ z ∧ u.length = j ∧ v.length = k ∧ ¬ SF (u ++ z)

/-- In a marker pair the retained prefix and suffix overlap in column j-1. -/
def Shift (A B : List T) : Prop :=
  ∀ j, 1 ≤ j → j ≤ A.length →
    ∃ u v p q, A = u ++ v ∧ B = p ++ q ∧ u.length = j ∧ p.length + 1 = j ∧ ¬ SF (u ++ q)

def Pairs (k : Nat) (f g : T → List T) : Prop :=
  ∀ a b, a ≠ b → Safe k (f a ++ g b)

def Codes (C : (T → List T) → Prop) (tight : Prop) (k L : Nat) : Prop :=
  ∀ d, d < L → ∃ (f l r : T → List T) (p q : Nat),
    (∀ a, (f a).length = L) ∧ C f ∧ Pairs k f f ∧
    (p + q) % L = d ∧ (tight → p + q = d) ∧
    (∀ a, (l a).length = p ∧ ∃ x, f a = x ++ l a) ∧
    (∀ a, (r a).length = q ∧ ∃ x, f a = r a ++ x) ∧
    Pairs k l f ∧ Pairs k f r

def Family := Codes (fun f => ∀ x, SF x → SF (x.flatMap f))

def Small (k : Nat) : Prop :=
  ∃ L, k < L ∧ L ≤ max 34 (k+1) ∧ Codes Test False k L ∧
    ∀ n, k+1 < n → n ≤ 2*L → ¬ Exceptional k n → ExistsAt k n

def Row (r : Nat) : Prop :=
  ∃ h : G → List T, Test h ∧
    (∀ a, (h (.inl a)).length = 24) ∧
    (h (.inr none)).length = 24 + r ∧
    (∀ a, (h (.inr (some a))).length = 24) ∧
    ∀ a b, a ≠ b → Shift (h (.inl a)) (h (.inl b))

structure Inputs : Prop where
  small : ∀ k, 1 ≤ k → k ≤ 46 → Small k
  rows : ∀ r, r < 24 → Row r
  missing : ∀ k n, Exceptional k n → ¬ ExistsAt k n

variable {α β : Type}

theorem middle {x : List α} (p q : List α) (hs : SF (p ++ x ++ q)) : SF x := by
  intro u y v e
  apply hs (p ++ u) y (v ++ q)
  simp only [e, List.append_assoc]

theorem of_map (f : α → β) {l : List α} (hs : SF (l.map f)) : SF l := by
  intro p x q e
  have h := hs (p.map f) (x.map f) (q.map f) (by simp [e])
  simpa using h

def project : G → Option T
  | .inl a => some a
  | .inr _ => none

def mark (s : List G) (a : T) := Sum.inl a :: s

theorem decode {s : List G} (none : s.filterMap project = []) (w : List T) :
    (w.flatMap (mark s)).filterMap project = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [mark, project, none, ih]

/-- An unmarked square in a sequence of gaps lies in a single gap. -/
theorem gaps {s : List G} (hs : SF s) (w : List T)
    {p x q : List G} (hx : x.filterMap project = [])
    (e : s ++ w.flatMap (mark s) = p ++ x ++ x ++ q) : x = [] := by
  induction w generalizing p with
  | nil => exact hs p x q (by simpa using e)
  | cons a w ih =>
    change s ++ (.inl a :: (s ++ w.flatMap (mark s))) = _ at e
    rw [List.append_assoc, List.append_assoc] at e
    rcases List.append_eq_append_iff.mp e with ⟨t, _, ht⟩ | ⟨t, st, ht⟩
    · cases t with
      | nil =>
        cases x with
        | nil => rfl
        | cons b xs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht
          rw [← ht.1] at hx
          simp [project] at hx
      | cons b t =>
        simp only [List.cons_append, List.cons.injEq] at ht
        exact ih (p := t) (by simpa only [List.append_assoc] using ht.2)
    · rw [← List.append_assoc] at ht
      rcases List.append_eq_append_iff.mp ht with ⟨z, tz, _⟩ | ⟨z, tz, _⟩
      · apply hs p x z
        simp only [st, tz, List.append_assoc]
      · cases z with
        | nil =>
          apply hs p x []
          simp [st, tz]
        | cons b z =>
          have has := congrArg (List.filterMap project) tz
          simp [hx] at has
          grind [project]

theorem tags {s : List G} (hs : SF s) (hn : s.filterMap project = [])
    {w : List T} (hw : SF w) : SF (w.flatMap (mark s)) := by
  intro p x q e
  have hx := hw (p.filterMap project) (x.filterMap project) (q.filterMap project)
    (by rw [← decode hn w, e]; simp)
  exact gaps hs w (p := s ++ p) (q := q) hx (by simp [e])

theorem shift_extend {A B : List T} (ha : Shift A B) (hl : A.length = B.length) (s : List T) :
    Shift (A ++ s) (B ++ s) := by
  intro j hj h
  by_cases h' : j ≤ A.length
  · obtain ⟨u,v,p,q,hu,hp,le,lp,hs⟩ := ha j hj h'
    refine ⟨u,v ++ s,p,q ++ s,by simp [hu],by simp [hp],le,lp,fun he => hs ?_⟩
    exact middle [] s (by simpa using he)
  · let i := j - A.length - 1
    simp only [List.length_append] at h
    have hi : i < s.length := by unfold i; omega
    let x := s[i]
    let l := s.take i
    let r := s.drop (i+1)
    have eq : s = l ++ [x] ++ r := by
      unfold l x r
      rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop]
      exact (List.take_append_drop i s).symm
    have ll : l.length = i := by simp [l, Nat.min_eq_left (Nat.le_of_lt hi)]
    refine ⟨A ++ l ++ [x],r,B ++ l,[x] ++ r,?_,?_,?_,?_,?_⟩
    · conv => lhs; rw [eq]
      simp only [List.append_assoc]
    · conv => lhs; rw [eq]
      simp only [List.append_assoc]
    · simp only [List.length_append, List.length_singleton]
      unfold i at *
      omega
    · simp only [List.length_append]
      unfold i at *
      omega
    · intro hs
      have e := hs (A ++ l) [x] r (by simp)
      contradiction

theorem preflen (w : Nat → T) (n : Nat) : (pref w n).length = n := by simp [pref]

theorem extend (w : Nat → T) (n m : Nat) :
    pref w (n+m) = pref w n ++ (List.range m).map (fun j => w (n+j)) := by
  simp [pref, List.range_add, Function.comp_def]

theorem adj (w : Nat → T) (hw : Free w) (n : Nat) : w n ≠ w (n+1) := by
  intro e
  have : [w n] = [] := hw (n+2) (pref w n) [w n] []
    (by simp [pref, List.range_succ, e])
  contradiction

def out (w : Nat → T) (f : T → List T) (L j : Nat) : T :=
  ((f (w (j/L)))[j%L]?).getD 0

theorem image_pref {f : T → List T} {L : Nat} (hp : 0 < L)
    (len : ∀ a, (f a).length = L) (w : Nat → T) (n : Nat) :
    pref (out w f L) (L*n) = (pref w n).flatMap f := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have eq : pref w (n+1) = pref w n ++ [w n] := by simp [pref, List.range_succ]
    rw [Nat.mul_succ, extend, ih, eq, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_cancel_left_eq]
    apply List.ext_getElem (by simp [len])
    intro i hi hi'
    have il : i < L := by simpa [len] using hi'
    simp [out, Nat.mul_add_div hp, Nat.div_eq_of_lt il, Nat.mod_eq_of_lt il,
      List.getElem?_eq_getElem hi']

theorem after {w : Nat → T} {u v z : List T}
    (e : pref w (u.length + v.length + z.length) = u ++ v ++ z) :
    pref (erase w u.length v.length) (u.length + z.length) = u ++ z := by
  rw [extend, extend w u.length v.length] at e
  obtain ⟨e1,e2⟩ := List.append_inj e (by simp [pref])
  have eu := (List.append_inj e1 (preflen ..)).1
  rw [extend]
  conv => rhs; rw [← e2]
  congr 1
  · conv => rhs; rw [← eu]
    unfold pref
    apply List.map_congr_left
    intro i hi
    simp [erase, List.mem_range.mp hi]
  · apply List.map_congr_left
    intro i _
    simp [erase, Nat.add_right_comm u.length i v.length]
    omega

theorem infinite {k L : Nat} {f : T → List T} (hk : k < L)
    (len : ∀ a, (f a).length = L) (pres : ∀ x, SF x → SF (x.flatMap f))
    (cuts : ∀ a b, a ≠ b → Blocked (f a) (f b) k) :
    ∃ y, Free y ∧ ∀ i, 0 < i → ¬ Free (erase y i k) := by
  obtain ⟨w, hw⟩ := thue
  let y := out w f L
  have hp : 0 < L := by omega
  have block : ∀ n, pref y (L*n) = (pref w n).flatMap f := image_pref hp len w
  refine ⟨y, ?_, ?_⟩
  · intro n
    have hs := pres _ (hw n)
    have hn : n + (L*n-n) = L*n := by have := Nat.le_mul_of_pos_left n hp; omega
    rw [← block, ← hn, extend] at hs
    exact middle [] _ (by simpa only [List.nil_append] using hs)
  · intro i hi hf
    let n := (i-1)/L
    let j := (i-1)%L+1
    have hj : j ≤ (f (w n)).length := by rw [len]; exact Nat.mod_lt _ hp
    have ij : L*n + j = i := by
      unfold n j
      rw [← Nat.add_assoc, Nat.div_add_mod]; omega
    obtain ⟨u,v,z,hu,lu,lv,hs⟩ := cuts _ _ (adj w hw n) j (by unfold j; omega) hj
    let p := pref y (L*n)
    have e : pref y (L*(n+2)) = p ++ u ++ v ++ z := by
      have ew : pref w (n+2) = pref w n ++ [w n, w (n+1)] := by
        simp [pref, List.range_succ]
      unfold p
      rw [block, block, ew, List.flatMap_append]
      simp [hu]
    have le := congrArg List.length e
    rw [preflen, List.length_append, List.length_append] at le
    have ef := after (u:=p++u) (v:=v) (z:=z) (w:=y) (by rw [←le]; exact e)
    have li : (p ++ u).length = i := by rw [List.length_append, lu, preflen, ij]
    rw [li, lv] at ef
    have h := hf (i + z.length)
    rw [ef] at h
    exact hs (middle p [] (by simpa using h))

def filler (b : T) : G := .inr (some b)


theorem combine {k : Nat} {a b c : List T} (hb : k < b.length)
    (hl : Safe k (a ++ b)) (hr : Safe k (b ++ c)) : Safe k (a ++ b ++ c) := by
  intro u v z e hu hv hz hs
  by_cases h : u.length ≤ a.length
  · rcases List.append_eq_append_iff.mp e with ⟨t, hu', _⟩ | ⟨t, ht, ez⟩
    · have := congrArg List.length hu'
      simp only [List.length_append] at this
      omega
    · have len := congrArg List.length ht
      simp only [List.length_append] at len
      apply hl u v t ht hu hv (by intro he; simp [he] at len; omega)
      exact middle [] c (by simpa [ez] using hs)
  · rw [List.append_assoc, List.append_assoc u] at e
    rcases List.append_eq_append_iff.mp e with ⟨t, hu', et⟩ | ⟨t, ht, _⟩
    · have len := congrArg List.length hu'
      simp only [List.length_append] at len
      apply hr t v z (by simpa using et) (by intro he; simp [he] at len; omega) hv hz
      exact middle a [] (by simpa [hu'] using hs)
    · have := congrArg List.length ht
      simp only [List.length_append] at this
      omega

theorem toBlocked {A B : List T} {k : Nat} (h : Safe k (A ++ B)) (hb : k < B.length) :
    Blocked A B k := by
  intro j hj hja
  let w := A ++ B
  have hw : j+k < w.length := by rw [List.length_append]; omega
  refine ⟨w.take j, (w.drop j).take k, (w.drop j).drop k, ?_⟩
  have e : w = w.take j ++ (w.drop j).take k ++ (w.drop j).drop k := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have lu : (w.take j).length = j := by rw [List.length_take]; omega
  have lv : ((w.drop j).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  refine ⟨e, lu, lv, h _ _ _ e (by intro he; simp [he] at lu; omega) lv ?_⟩
  apply List.length_pos_iff.mp
  rw [List.length_drop, List.length_drop]
  omega

theorem first_two {a b : T} {s : List T} (h : SF (a :: b :: s)) : a ≠ b := by
  intro e
  have : [a] = [] := h [] [a] s (by simp [e])
  contradiction

theorem chain {k L : Nat} {f r : T → List T} (hk : k < L) (len : ∀ a, (f a).length = L)
    (pairs : Pairs k f f) (right : Pairs k f r)
    (b : T) (w : List T) (l : T → List T) (left : Pairs k l f)
    (a : T) (ne : w ≠ []) (hw : SF (a :: (w ++ [b]))) :
    Safe k (l a ++ w.flatMap f ++ r b) := by
  induction w generalizing l a with
  | nil => contradiction
  | cons x xs ih =>
    have h := first_two hw
    have hw' : SF (x :: (xs ++ [b])) := middle [a] [] (by simpa using hw)
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc (f x), ← List.append_assoc]
    apply combine (by rw [len]; exact hk) (left a x h)
    by_cases he : xs = []
    · subst xs
      exact right x b (first_two hw')
    · simpa using ih f pairs x he hw'

theorem finite {k L n : Nat} {tight : Prop} (hk : k < L) (fam : Family tight k L)
    (hn : 2*L < n ∨ (tight ∧ L ≤ n)) : ExistsAt k n := by
  have pos : 0 < L := by omega
  obtain ⟨f,l,r,p,q,len,test,ff,eq,st,hl,hr,lf,fr⟩ := fam _ (Nat.mod_lt n pos)
  obtain ⟨u, eu⟩ := (hl 0).2
  obtain ⟨v, ev⟩ := (hr 0).2
  have bp := len 0
  have bq := len 0
  rw [eu, List.length_append, (hl 0).1] at bp
  rw [ev, List.length_append, (hr 0).1] at bq
  have lt : p+q < n := by
    rcases hn with h | ⟨h,h'⟩
    · omega
    · rw [st h]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) h'
  obtain ⟨m, em⟩ : L ∣ n-(p+q) := by
    have hn' := Nat.mod_add_div n L
    have hp' := Nat.mod_add_div (p+q) L
    refine ⟨n/L - (p+q)/L, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hm : m ≠ 0 := by intro he; rw [he, Nat.mul_zero] at em; omega
  obtain ⟨y, hy⟩ := thue
  let a := y 0
  let b := y (1+m)
  let w := (List.range m).map (fun j => y (1+j))
  have ew : pref y (1+m+1) = a :: (w ++ [b]) := by
    rw [extend y (1+m), extend y 1]
    simp [pref, a, b, w, List.range_succ]
  have hw := hy (1+m+1)
  rw [ew] at hw
  have lw : w.length = m := by simp [w]
  obtain ⟨u', hu⟩ := (hl a).2
  obtain ⟨v', hv⟩ := (hr b).2
  refine ⟨l a ++ w.flatMap f ++ r b, ?_, ?_, chain hk len ff fr b w l lf a ?_ hw⟩
  · have aux : ∀ x : List T, (x.flatMap f).length = L*x.length := by
      intro x
      induction x with
      | nil => simp
      | cons c x ih => rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons,
          Nat.mul_succ, Nat.add_comm]
    rw [List.length_append,List.length_append,(hl a).1,(hr b).1,aux,lw]
    omega
  · have hs := test _ hw
    exact middle u' v' (by simpa [hu,hv] using hs)
  · intro he; simp [he] at lw; omega

/-- If the first and last blocks match the shift test, the middle
    can be arbitrary as long as the total length is right. -/
theorem seam {A B : List T} (s : List T) (k : Nat) (eq : A.length = B.length)
    (len : A.length + s.length = k+1) (sh : Shift A B) : Safe k (A ++ s ++ B) := by
  intro u v z e hu hv hz
  have len' := congrArg List.length e
  simp only [List.length_append] at len'
  have lu := List.length_pos_iff.mpr hu
  have lz := List.length_pos_iff.mpr hz
  obtain ⟨x,y,p,q,ex,ep,lx,lp,hx⟩ := sh u.length lu (by omega)
  have e' : u ++ v ++ z = x ++ (y ++ s ++ p) ++ q := by simp [← e, ex, ep]
  have el := congrArg List.length ex
  rw [List.length_append] at el
  obtain ⟨eu,ez⟩ := List.append_inj e' (by simp only [List.length_append]; omega)
  rw [(List.append_inj eu lx.symm).1, ez]
  exact hx

theorem vacuous {k : Nat} {w : List T} (h : w.length ≤ k+1) : Safe k w := by
  intro u v z e hu hv hz
  have := List.length_pos_iff.mpr hu
  have := List.length_pos_iff.mpr hz
  rw [e, List.length_append, List.length_append] at h
  omega

theorem cover {L : Nat} (hl : 48 ≤ L) {d : Nat} (hd : d < L) :
    ∃ p q, p ≤ L-24 ∧ (q = 0 ∨ 24 ≤ q) ∧ q ≤ L ∧ p+q = d := by
  by_cases h : d ≤ L-24
  · exact ⟨d,0,h,Or.inl rfl,by omega,rfl⟩
  · exact ⟨0,d,by omega,Or.inr (by omega),by omega,by omega⟩

theorem tail {r : Nat} (row : Row r) (n : Nat) :
    Family True (47+r+24*n) (48+r+24*n) := by
  obtain ⟨h,test,ma,dd,fill,sh⟩ := row
  obtain ⟨w,hw⟩ := thue
  let t := (List.range n).map (fun j => w (1+j))
  let s : List G := .inr none :: t.map filler
  have hs : SF s := by
    let read : G → T := Sum.elim id (fun v => v.getD (w 0))
    apply of_map read
    have e : s.map read = pref w (1+n) := by
      rw [extend]
      simp [s, t, pref, read, Function.comp_def, filler, List.range_succ]
    rw [e]
    exact hw _
  have hn : s.filterMap project = [] := by
    simp [s, filler, project]
  let f (a : T) := h (.inl a) ++ s.flatMap h
  have len : ∀ a, (f a).length = 48+r+24*n := by
    have aux : ∀ l : List T, ((l.map filler).flatMap h).length = 24*l.length := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        rw [List.map_cons, List.flatMap_cons, List.length_append, ih, filler, fill]
        rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    intro a
    simp only [f, s, List.flatMap_cons, List.length_append, ma, dd, aux]
    simp only [t, List.length_map, List.length_range]
    omega
  have pres : ∀ x, SF x → SF (x.flatMap f) := by
    intro x hx
    have hx' := bean G (.inr rfl) h test _ (tags hs hn hx)
    rw [List.flatMap_assoc] at hx'
    exact hx'
  intro d hd
  obtain ⟨p,q,hp,hq,hq',eq⟩ := cover (by omega : 48 ≤ 48+r+24*n) hd
  let gap := s.flatMap h
  have lg : gap.length = 24+r+24*n := by
    have h0 := len 0
    rw [show f 0 = h (.inl 0) ++ gap from rfl, List.length_append, ma] at h0
    omega
  let l (_ : T) := gap.drop (gap.length - p)
  let endp := gap.take (q-24)
  let last (a : T) := if q = 0 then [] else h (.inl a) ++ endp
  have ll (a : T) : (l a).length = p := by unfold l; rw [List.length_drop]; omega
  have le : endp.length = q-24 := by unfold endp; rw [List.length_take]; omega
  have el (a : T) : f a = (h (.inl a) ++ gap.take (gap.length - p)) ++ l a := by
    simp [l, f, gap]
  have er (a : T) (ne : q ≠ 0) : f a = last a ++ gap.drop (q-24) := by
    simp [last, ne, endp, f, gap]
  refine ⟨f,l,last,p,q,len,pres,?_,by rw [eq, Nat.mod_eq_of_lt hd],fun _ => eq,?_,?_,?_,?_⟩
  · intro a b hab
    have st : Shift (f a) (f b) := shift_extend (sh a b hab) (by rw [ma,ma]) gap
    simpa using seam [] (47+r+24*n) (by rw [len,len]) (by rw [len]; simp; omega) st
  · exact fun a => ⟨ll a, _, el a⟩
  · intro a
    by_cases he : q = 0
    · exact ⟨by simp [last, he], f a, by simp [last, he]⟩
    · exact ⟨by simp only [last, he, ite_false, List.length_append, ma, le]; omega, _, er a he⟩
  · intro a b _
    have st : Shift (l a) (l b) :=
      shift_extend (A:=[]) (B:=[]) (by intro j hj h; simp at h; omega) rfl (l a)
    rw [el b, ← List.append_assoc]
    apply seam _ _ rfl _ st
    rw [ll a, List.length_append, ma, List.length_take]
    omega
  · intro a b hab
    by_cases he : q = 0
    · apply vacuous
      simp [last, he, len]
      omega
    rw [er a he]
    apply seam _ _ (by simp only [last, he, ite_false, List.length_append, ma])
    · rw [← List.length_append, ← er a he, len]; omega
    · simp only [last, he, ite_false]
      exact shift_extend (sh a b hab) (by rw [ma,ma]) endp

theorem main_of_inputs (input : Inputs) : Claim := by
  intro k hk
  obtain ⟨L, tight, lt, fam, short⟩ : ∃ (L : Nat) (tight : Prop), k < L ∧ Family tight k L ∧
      ∀ n, k+1 < n → n ≤ 2*L → ¬ Exceptional k n → ExistsAt k n ∨ (tight ∧ L ≤ n) := by
    by_cases e : k ≤ 46
    · obtain ⟨L, lt, _, small, short⟩ := input.small k hk e
      refine ⟨L,False,lt,?_,fun n a b c => Or.inl (short n a b c)⟩
      intro d hd
      obtain ⟨f,l,r,p,q,len,test,cuts⟩ := small d hd
      exact ⟨f,l,r,p,q,len,bean T (.inl rfl) f test,cuts⟩
    · have eq : k = 47 + (k-47)%24 + 24*((k-47)/24) := by omega
      rw [eq]
      refine ⟨48 + (k-47)%24 + 24*((k-47)/24), True, by omega, ?_, ?_⟩
      · exact tail (input.rows _ (by omega)) _
      · exact fun _ _ _ _ => Or.inr ⟨trivial, by omega⟩
  constructor
  · obtain ⟨f,_,_,_,_,len,pres,ff,_⟩ := fam 0 (by omega)
    exact infinite lt len pres (fun a b h => toBlocked (ff a b h) (by rw [len]; exact lt))
  · intro n
    refine ⟨fun h he => input.missing k n he h, ?_⟩
    intro he
    by_cases h : n ≤ k+1
    · obtain ⟨w,hw⟩ := thue
      exact ⟨pref w n, preflen w n, hw n, vacuous (by rw [preflen]; exact h)⟩
    by_cases b : n ≤ 2*L
    · rcases short n (by omega) b he with h' | h'
      · exact h'
      · exact finite lt fam (Or.inr h')
    · exact finite lt fam (Or.inl (by omega))

end Harju

#print axioms Harju.main_of_inputs
