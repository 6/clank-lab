import EPattern.Build
import Mathlib.Computability.Primrec.List

/-! The two patterns are computed from the machine by a primitive recursive function. -/

namespace EPattern
open List

section
variable {α : Type} [Primcodable α]

theorem p_app {β : Type} [Primcodable β] {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ++ g a := Primrec.list_append.comp hf hg
theorem p_cons {β : Type} [Primcodable β] {f : α → β} {g : α → List β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a :: g a := Primrec.list_cons.comp hf hg
theorem p_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg
theorem p_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

theorem p_rep (c : Fin 2) {n : α → ℕ} (hn : Primrec n) : Primrec fun a => rep c (n a) :=
  (Primrec.list_map (Primrec.list_range.comp hn) (Primrec.const c).to₂).of_eq fun a => by
    simp [rep]
theorem p_lit {w : α → W} (hw : Primrec w) : Primrec fun a => lit (w a) :=
  Primrec.list_map hw (Primrec.sumInl.comp Primrec.snd).to₂
theorem p_zs {n : α → ℕ} (hn : Primrec n) : Primrec fun a => zs (n a) := p_lit (p_rep 0 hn)
theorem p_lab {h q : α → ℕ} (hh : Primrec h) (hq : Primrec q) : Primrec fun a => lab (h a) (q a) :=
  p_add (Primrec.nat_min.comp hq hh) (.const 1)
theorem p_full {b : α → List Sym} (hb : Primrec b) : Primrec fun a => full (b a) :=
  .pair (.const true) (.pair (.const true) hb)
theorem p_pre {h q : α → ℕ} {o p : α → List Sym} (hh : Primrec h) (hq : Primrec q)
    (ho : Primrec o) (hp : Primrec p) : Primrec fun a => pre (h a) (q a) (o a) (p a) :=
  p_cons (.const one) (p_app (p_zs (p_add hq (.const 1)))
    (p_app ho (p_app (p_zs (p_add hh (.const 2))) hp)))

theorem p_cfg {h : α → ℕ} {c : α → Config} (hh : Primrec h) (hc : Primrec c) :
    Primrec fun a => cfg (h a) (c a) :=
  p_app (p_rep 0 (p_lab hh (Primrec.fst.comp hc)))
    (p_app (p_rep 1 (p_add (Primrec.fst.comp (Primrec.snd.comp hc)) (.const 1)))
      (p_app (p_rep 0 (p_add hh (.const 2)))
        (p_rep 1 (p_add (Primrec.snd.comp (Primrec.snd.comp hc)) (.const 1)))))

theorem p_start {h : α → ℕ} {c : α → Config} (hh : Primrec h) (hc : Primrec c) :
    Primrec fun a => start (h a) (c a) :=
  p_app (p_rep 0 (p_add hh (.const 4)))
    (p_cons (.const 1) (p_app (p_cfg hh hc) (.const [0])))

theorem p_branches {q : α → ℕ} {i : α → Bool × Option ℕ} (hq : Primrec q) (hi : Primrec i) :
    Primrec fun a => branches (q a) (i a) := by
  have b1 : ∀ (A B : Kind) {s : α → ℕ}, Primrec s → Primrec fun a => ((A, B, s a) : Branch) :=
    fun A B _ hs => .pair (.const A) (.pair (.const B) hs)
  have b2 : ∀ (A B : Kind) {s : α × ℕ → ℕ}, Primrec s →
      Primrec fun a => ((A, B, s a) : Branch) :=
    fun A B _ hs => .pair (.const A) (.pair (.const B) hs)
  have hs : Primrec fun a => q a + 1 := p_add hq (.const 1)
  have hs' : Primrec fun a : α × ℕ => q a.1 + 1 := hs.comp .fst
  have hc : Primrec fun a => (i a).1 := Primrec.fst.comp hi
  refine (Primrec.option_casesOn (Primrec.snd.comp hi)
    (Primrec.cond hc (p_cons (b1 (kSame 0) (kInc 1) hs) (.const []))
      (p_cons (b1 (kInc 0) (kSame 1) hs) (.const [])))
    (Primrec.cond (hc.comp .fst)
      (p_cons (b2 (kSame 0) kZero hs') (p_cons (b2 (kSame 0) (kDec 1) .snd) (.const [])))
      (p_cons (b2 kZero (kSame 1) hs') (p_cons (b2 (kDec 0) (kSame 1) .snd)
        (.const [])))).to₂).of_eq ?_
  intro a
  rcases h : i a with ⟨c, _ | j⟩ <;> cases c <;> simp [h, branches]

theorem p_branchTests {h q : α → ℕ} {b : α → Branch} (hh : Primrec h) (hq : Primrec q)
    (hb : Primrec b) : Primrec fun a => branchTests (h a) (q a) (b a) := by
  have hA : Primrec fun a => (b a).1 := Primrec.fst.comp hb
  have hB : Primrec fun a => (b a).2.1 := Primrec.fst.comp (Primrec.snd.comp hb)
  have hs : Primrec fun a => (b a).2.2 := Primrec.snd.comp (Primrec.snd.comp hb)
  have hl : Primrec fun a => lab (h a) (b a).2.2 := p_lab hh hs
  have hA1 : Primrec fun a => (b a).1.1 := Primrec.fst.comp hA
  have hB1 : Primrec fun a => (b a).2.1.1 := Primrec.fst.comp hB
  have hp : Primrec fun a => pre (h a) (q a) (b a).1.1 (b a).2.1.1 := p_pre hh hq hA1 hB1
  refine p_app (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_min.comp hs hh)) ?_)
    (p_app (p_cons (p_full (p_app hp (p_zs (p_add hl (.const 1))))) (.const []))
    (p_app (Primrec.list_map (Primrec.snd.comp hA) ?_)
    (p_app (Primrec.list_map (Primrec.list_range.comp (p_add hh (.const 1))) ?_)
    (p_app (p_cons (p_full (p_app hp (p_app (p_zs hl) (p_cons (.const (ones 2))
      (p_zs (p_add hh (.const 3))))))) (.const []))
    (Primrec.list_map (Primrec.snd.comp hB) ?_)))))
  · exact (p_full (p_app (hp.comp .fst) (p_app (p_zs (p_add .snd (.const 1))) (.const [one])))).to₂
  · exact (p_full (p_app (p_pre (hh.comp .fst) (hq.comp .fst) (Primrec.fst.comp .snd)
      (hB1.comp .fst)) (p_app (p_zs (hl.comp .fst)) (Primrec.snd.comp .snd)))).to₂
  · exact (p_full (p_app (hp.comp .fst) (p_app (p_zs (hl.comp .fst)) (p_cons (.const (ones 2))
      (p_app (p_zs (p_add .snd (.const 1))) (.const [one])))))).to₂
  · exact (p_full (p_app (p_pre (hh.comp .fst) (hq.comp .fst) (hA1.comp .fst)
      (Primrec.fst.comp .snd)) (p_app (p_zs (hl.comp .fst)) (p_cons (.const (ones 2))
      (p_app (p_zs (p_add (hh.comp .fst) (.const 2))) (Primrec.snd.comp .snd)))))).to₂

theorem p_instrTests {M : α → Machine} {q : α → ℕ} (hM : Primrec M) (hq : Primrec q) :
    Primrec fun a => instrTests (M a) (q a) := by
  have hb : Primrec fun a => (M a)[q a]?.toList.flatMap (branches (q a)) := by
    refine (Primrec.option_casesOn (Primrec.list_getElem?.comp hM hq) (.const [])
      (p_branches (hq.comp .fst) .snd).to₂).of_eq fun a => ?_
    cases (M a)[q a]? <;> simp
  exact Primrec.list_flatMap hb
    (p_branchTests (Primrec.list_length.comp (hM.comp .fst)) (hq.comp .fst) .snd).to₂

end

theorem p_tests : Primrec fun i : Machine × Config => tests i.1 i.2 := by
  have hh : Primrec fun i : Machine × Config => i.1.length := Primrec.list_length.comp .fst
  have hst : Primrec fun i : Machine × Config => start i.1.length i.2 := p_start hh .snd
  have hr := Primrec.list_range.comp (Primrec.list_length.comp hst)
  have hflip : Primrec flip := Primrec.dom_finite _
  refine p_app (.const _) (p_app (Primrec.list_map hr ?_) (p_app (Primrec.list_map hr ?_)
    (p_app (Primrec.list_map (Primrec.list_range.comp (p_add hh (.const 2))) ?_)
      (Primrec.list_flatMap (Primrec.list_range.comp hh)
        (p_instrTests (Primrec.fst.comp .fst) .snd).to₂))))
  · exact (Primrec.pair (.const false) (.pair (.const true) (p_lit (p_app
      (Primrec.list_take.comp .snd (hst.comp .fst))
      (p_cons (hflip.comp ((Primrec.list_getD 0).comp (hst.comp .fst) .snd)) (.const [])))))).to₂
  · exact (Primrec.pair (.const true) (.pair (.const false) (p_lit
      (Primrec.list_take.comp (p_add .snd (.const 1)) (hst.comp .fst))))).to₂
  · exact (Primrec.pair (.const true) (.pair (.const false) (p_cons (.const one)
      (p_app (p_zs (p_add .snd (.const 1))) (.const [ones 0]))))).to₂

section
variable {α : Type} [Primcodable α]

theorem p_tk {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => tk (a x) (b x) (c x) := Primrec.sumInr.comp (.pair ha (.pair hb hc))

theorem p_one {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec fun a => [f a] := p_cons hf (.const [])

theorem p_group {i m : α → ℕ} {e : α → Row} (hi : Primrec i) (hm : Primrec m) (he : Primrec e) :
    Primrec fun a => group (i a) (m a) (e a) := by
  have t : ∀ k, Primrec fun a => tk k (i a) (m a) := fun k => p_tk (.const k) hi hm
  exact p_cons (p_app (.const [vd, vx]) (p_app he (p_cons (t 4) (p_cons (.const l1) (p_one (t 8))))))
    (p_cons (p_app (.const [vd, vx]) (p_app he (p_cons (t 5) (p_cons (.const l0) (p_one (t 9))))))
    (p_cons (p_app (p_cons (t 10) (p_cons (.const l1) (p_one (t 6)))) (p_app he (.const [vx, vd])))
    (p_cons (p_app (p_cons (t 11) (p_cons (.const l0) (p_one (t 7)))) (p_app he (.const [vx, vd])))
    (p_one (p_cons (.const vx) (p_cons (t 4) (p_cons (.const l1) (p_one (t 12)))))))))

theorem p_pairRows {i k : α → ℕ} (hi : Primrec i) (hk : Primrec k) :
    Primrec fun a => pairRows (i a) (k a) := by
  have h2 : ∀ c, Primrec fun a => 2 * k a + c := fun c => p_add (p_mul (.const 2) hk) (.const c)
  have hh : Primrec fun a => vh (i a) := p_tk (.const 1) hi (.const 0)
  have hL := p_tk (.const 3) hi (h2 2)
  have hN := p_tk (.const 3) hi (h2 3)
  have hu := p_tk (.const 2) hi hk
  exact p_app (p_group hi (h2 1) (p_cons hL (p_cons hu (p_cons hh (p_one hN)))))
    (p_group hi (h2 2) (p_cons hL (p_cons hh (p_cons hu (p_one hN)))))

theorem p_expand {i : α → ℕ} {s : α → Sym} (hi : Primrec i) (hs : Primrec s) :
    Primrec fun a => expand (i a) (s a) := by
  have hh : Primrec fun a => vh (i a) := p_tk (.const 1) hi (.const 0)
  have hj : Primrec fun a => vj (i a) := p_tk (.const 1) hi (.const 1)
  refine (Primrec.sumCasesOn hs
    (p_one (Primrec.ite (Primrec.eq.comp .snd (.const 1)) (hh.comp .fst) (hj.comp .fst))).to₂
    (p_cons (hh.comp .fst) (p_one (p_tk (.const 2) (hi.comp .fst) .snd))).to₂).of_eq fun a => ?_
  rcases h : s a <;> simp [expand]

theorem p_expr {i : α → ℕ} {t : α → Test} (hi : Primrec i) (ht : Primrec t) :
    Primrec fun a => expr (i a) (t a) := by
  have h1 : Primrec fun a => (t a).1 := Primrec.fst.comp ht
  have h2 : Primrec fun a => (t a).2.1 := Primrec.fst.comp (Primrec.snd.comp ht)
  have h3 : Primrec fun a => (t a).2.2 := Primrec.snd.comp (Primrec.snd.comp ht)
  exact p_app (Primrec.ite (Primrec.eq.comp h1 (.const true))
      (p_one (p_tk (.const 3) hi (.const 0))) (.const []))
    (p_app (Primrec.list_flatMap h3 (p_expand (hi.comp .fst) .snd).to₂)
      (Primrec.ite (Primrec.eq.comp h2 (.const true))
        (p_one (p_tk (.const 3) hi (.const 1))) (.const [])))

theorem p_testRows {i : α → ℕ} {t : α → Test} (hi : Primrec i) (ht : Primrec t) :
    Primrec fun a => testRows (i a) (t a) := by
  refine p_app (p_group hi (.const 0) (p_expr hi ht))
    (Primrec.list_flatMap (Primrec.snd.comp (Primrec.snd.comp ht)) ?_)
  have : Primrec fun p : α × Sym =>
      Sum.elim (fun _ => ([] : List Row)) (pairRows (i p.1)) p.2 :=
    (Primrec.sumCasesOn .snd (Primrec.const []).to₂
      (p_pairRows ((hi.comp .fst).comp .fst) .snd).to₂).of_eq fun a => by
        rcases h : a.2 <;> simp
  exact this.to₂

theorem p_selectRows {n : α → ℕ} (hn : Primrec n) : Primrec fun a => selectRows (n a) := by
  have hr := Primrec.list_range.comp hn
  have h1 : Primrec₂ fun (_ : α) i => vh i := (p_tk (.const 1) .snd (.const 0)).to₂
  have h2 : Primrec₂ fun (_ : α) i => vj i := (p_tk (.const 1) .snd (.const 1)).to₂
  have h3 : Primrec₂ fun (_ : α) i => [vh i, vj i] := (p_cons h1 (p_one h2)).to₂
  have hH := Primrec.list_map hr h1
  have hJ := Primrec.list_map hr h2
  exact p_cons (p_cons (.const vx) (p_app hH (.const _)))
    (p_cons (p_app (.const [tk 13 4 0, l1, vT, vT]) (p_app hJ (.const [vx])))
    (p_cons (p_app (.const [tk 13 5 0, vx]) (p_app hH (p_app hJ (.const [tk 13 5 1]))))
    (p_cons (p_app (.const [tk 13 6 0, vx]) (p_app (Primrec.list_flatMap hr h3)
      (.const [tk 13 6 1])))
    (p_cons (p_app (.const [tk 13 7 0, vx]) (p_app (Primrec.list_flatMap
      (Primrec.list_reverse.comp hr) h3) (.const [tk 13 7 1])))
    (.const _)))))

end

theorem p_rows : Primrec rows := by
  have hl : Primrec fun ts : List Test => ts.length := Primrec.list_length
  exact p_app (.const switchRows) (p_app (p_selectRows (p_add hl (.const 1)))
    (Primrec.list_flatMap (Primrec.list_range.comp hl)
      (p_testRows (p_add .snd (.const 1)) ((Primrec.list_getD _).comp .fst .snd)).to₂))

theorem p_bigP : Primrec bigP := by
  have hr : Primrec fun i : Machine × Config => rows (tests i.1 i.2) := p_rows.comp p_tests
  have hb : Primrec fun i : Machine × Config => bound i.1.length (rows (tests i.1 i.2)) :=
    p_add (p_mul (p_add (Primrec.list_length.comp .fst) (.const 4))
      (Primrec.list_length.comp (Primrec.list_flatten.comp hr))) (.const 1)
  have hs : Primrec fun i : Machine × Config => (sep (bound i.1.length (rows (tests i.1 i.2)))).map
      (Sum.inl : Fin 2 → Fin 2 ⊕ V) :=
    Primrec.list_map (p_cons (.const 1) (p_app (p_rep 0 hb) (.const [1])))
      (Primrec.sumInl.comp .snd).to₂
  exact Primrec.list_flatMap hr (p_app (hs.comp .fst) .snd).to₂

theorem p_name : Primrec name := by
  have : Primrec fun p : Row × (Fin 2 ⊕ V) =>
      (Sum.map id Encodable.encode p.2 : Fin 2 ⊕ ℕ) :=
    (Primrec.sumCasesOn .snd (Primrec.sumInl.comp .snd).to₂
      (Primrec.sumInr.comp (Primrec.encode.comp .snd)).to₂).of_eq fun a => by
        rcases h : a.2 <;> simp
  exact Primrec.list_map .id this.to₂

theorem p_P : Primrec P := p_name.comp p_bigP

theorem p_Q : Primrec Q :=
  p_name.comp ((Primrec.listFilter (p := fun t => t ≠ vz)
    (Primrec.eq.comp .id (.const vz)).not).comp p_bigP)

end EPattern
