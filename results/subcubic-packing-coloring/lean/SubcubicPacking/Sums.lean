-- Double counts of the local inequalities.
import SubcubicPacking.LocalP

namespace SubcubicPacking.Crit
open Classical Exchange Exchange.Graph Deficits
set_option linter.all false
set_option autoImplicit false
variable {V : Type}
variable {G : Exchange.Graph V} {i : V → Int} {K : V → Prop} (h : Crit G i K)
variable {v w b u x a s z d e e' : V}

theorem Tsym (f g : V → Int) : S G.vs (fun x => f x * T G i g x) = S G.vs (fun x => g x * T G i f x) := by
  have one : ∀ f g : V → Int, S G.vs (fun x => f x * T G i g x) = S G.vs (fun w => i w * (G.N g w * G.N f w)) := by
    intro f g
    have := G.symmetric f (fun w => i w * G.N g w)
    unfold dot at this
    refine this.trans ?_
    congr 1; funext w; rw [Int.mul_assoc]
  rw [one,one]; congr 1; funext w; rw [Int.mul_comm (G.N g w)]

theorem on (P : V → Prop) {f g : V → Int} (H : ∀ x, P x → f x ≤ g x) :
    S G.vs (fun x => ind P x * f x) ≤ S G.vs (fun x => ind P x * g x) := by
  apply mono; intro x
  by_cases p : P x
  · rw [ind_true p]; have := H x p; omega
  · rw [ind_false p]; omega
theorem onEq (P : V → Prop) {f g : V → Int} (H : ∀ x, P x → f x = g x) :
    S G.vs (fun x => ind P x * f x) = S G.vs (fun x => ind P x * g x) := by
  congr 1; funext x
  by_cases p : P x
  · rw [H x p]
  · rw [ind_false p]; omega
theorem onConst (P : V → Prop) (c : Int) : S G.vs (fun x => ind P x * c) = c * count G P := by
  unfold count; rw [← times]; congr 1; funext x; rw [Int.mul_comm]
theorem onSub {P Q : V → Prop} (H : ∀ x, Q x → P x) : S G.vs (fun x => ind P x * ind Q x) = count G Q := by
  unfold count; congr 1; funext x
  by_cases q : Q x
  · rw [ind_true q,ind_true (H x q)]; rfl
  · rw [ind_false q]; omega

include h

theorem whiteClass (iw : i w = 1) :
    G.N (ind (XC G i K)) w + G.N (ind (tight G i K)) w + G.N (ind (loose G i K)) w ≤ 1 := by
  by_cases nr : ∃ v, Nor G i K v w
  · obtain ⟨v,n⟩ := nr
    have o := h.ownerSum n
    rcases h.split ⟨n.k,n.p⟩ n.clear with c|c|c <;> omega
  · have zero : ∀ q, G.A w q = 1 → ind (XC G i K) q = 0 ∧ ind (tight G i K) q = 0 ∧ ind (loose G i K) q = 0 := by
      intro q wq
      have none : ∀ {c}, PC G i K q → G.Clear q → c := fun p cl => (nr ⟨q,p.1,p.2,cl,iw,wq⟩).elim
      exact ⟨ind_false fun a => none a.1 a.2.2,ind_false fun a => none a.1.1 (h.tClear a.1),
        ind_false fun a => none a.1.1 (h.tClear a.1)⟩
    obtain ⟨p,q,r,t⟩ := h.geo.three w
    rw [t.eval,t.eval,t.eval]
    have := zero p t.xa; have := zero q t.xb; have := zero r t.xc
    omega

theorem mixedSum : S G.vs (fun x => ind (XC G i K) x * G.N (ind (mixed G i K)) x) +
    S G.vs (fun x => ind (tight G i K) x * G.N (ind (mixed G i K)) x) +
    S G.vs (fun x => ind (loose G i K) x * G.N (ind (mixed G i K)) x) ≤ count G (mixed G i K) := by
  have a := G.symmetric (ind (XC G i K)) (ind (mixed G i K))
  have b := G.symmetric (ind (tight G i K)) (ind (mixed G i K))
  have c := G.symmetric (ind (loose G i K)) (ind (mixed G i K))
  unfold dot at a b c
  rw [a,b,c,← plus,← plus]
  refine Int.le_trans (mono _ _ _ (fun w => ?_)) (Int.le_refl (S G.vs (ind (mixed G i K))))
  by_cases m : mixed G i K w
  · rw [ind_true m]; have := h.whiteClass m.1; omega
  · rw [ind_false m]; omega

/-- Targets of a normal vertex lie in the critical set, except at a mixed owner. -/
theorem slotsK (n : Nor G i K v w) : G.b i w - G.N (ind (mixed G i K)) v ≤ T G i (ind (EC G i K)) v := by
  rw [h.T_P n]
  have le : G.b i w ≤ G.N (ind (EC G i K)) w + G.N (outside i K) w := by
    unfold Exchange.Graph.b
    rw [← nAdd]
    apply nMono; intro y
    have := ib (EC G i K) y; have := ob i K y
    by_cases e : G.paint i y = 1
    · by_cases k : K y
      · rw [ind_true (P := EC G i K) ⟨k,e⟩]; simp only [E,bit,e]; split_ifs <;> omega
      · have := h.zero (by omega : 0 ≤ G.paint i y)
        have : outside i K y = 1 := by simp [outside,bit,k,this]
        simp only [E,bit,e]; split_ifs <;> omega
    · simp only [E,bit,e,if_false]; omega
  have mv := nLower h.geo (ib (mixed G i K)) (rev n.own)
  rcases mixType h.core n.white with q|q|q
  · rw [ind_true q.1] at mv; omega
  · have := nNN h.geo (ib (mixed G i K)) v; omega
  · have := nLower h.geo (ib K) n.own; rw [ind_true n.k] at this; omega

theorem slotSums :
    2 * count G (XC G i K) - S G.vs (fun x => ind (XC G i K) x * G.N (ind (mixed G i K)) x) ≤
      S G.vs (fun x => ind (EC G i K) x * T G i (ind (XC G i K)) x) ∧
    count G (tight G i K) - S G.vs (fun x => ind (tight G i K) x * G.N (ind (mixed G i K)) x) ≤
      S G.vs (fun x => ind (EC G i K) x * T G i (ind (tight G i K)) x) ∧
    2 * count G (loose G i K) - S G.vs (fun x => ind (loose G i K) x * G.N (ind (mixed G i K)) x) ≤
      S G.vs (fun x => ind (EC G i K) x * T G i (ind (loose G i K)) x) := by
  have gen : ∀ (P : V → Prop) (c : Int), (∀ v, P v → ∃ w, Nor G i K v w ∧ G.b i w = c) →
      c * count G P - S G.vs (fun x => ind P x * G.N (ind (mixed G i K)) x) ≤
        S G.vs (fun x => ind (EC G i K) x * T G i (ind P) x) := by
    intro P c H
    rw [Tsym,← onConst,← minus]
    apply mono; intro v
    by_cases p : P v
    · obtain ⟨w,n,b⟩ := H v p
      have := h.slotsK n
      rw [ind_true p]; omega
    · rw [ind_false p]; omega
  refine ⟨gen _ 2 ?_,?_,gen _ 2 ?_⟩
  · intro v x
    obtain ⟨w,n⟩ := h.xNor x
    have := h.facts n; have := x.2.1
    exact ⟨w,n,by omega⟩
  · have := gen (tight G i K) 1 (fun v t => by obtain ⟨w,n⟩ := h.tNor t.1; exact ⟨w,n,h.tight_b t n⟩)
    omega
  · intro v t
    obtain ⟨w,n⟩ := h.tNor t.1
    exact ⟨w,n,h.loose_b t n⟩

theorem typeSums :
    S G.vs (fun x => ind (EC G i K) x * G.N (ind (tA G i K)) x) = 2 * count G (tA G i K) ∧
    S G.vs (fun x => ind (EC G i K) x * G.N (ind (tB G i K)) x) = count G (tB G i K) ∧
    S G.vs (fun x => ind (ZC G i K) x * G.N (ind (tA G i K)) x) = count G (tA G i K) ∧
    S G.vs (fun x => ind (ZC G i K) x * G.N (ind (tC G i K)) x) = 3 * count G (tC G i K) := by
  have gen : ∀ (P Q : V → Prop) (c : Int), (∀ w, Q w → G.N (ind P) w = c) →
      S G.vs (fun x => ind P x * G.N (ind Q) x) = c * count G Q := by
    intro P Q c H
    have := G.symmetric (ind P) (ind Q)
    unfold dot at this
    rw [this,onEq Q H,onConst]
  refine ⟨gen _ _ 2 fun w q => q.2.1,?_,?_,gen _ _ 3 fun w q => q.2⟩
  · have := gen (EC G i K) (tB G i K) 1 fun w q => q.2.1; omega
  · have := gen (ZC G i K) (tA G i K) 1 fun w q => q.2.2; omega

theorem mateSum : count G (tight G i K) + count G (loose G i K) ≤
    S G.vs (fun x => ind (EC G i K) x * G.N (ind (TC G i K)) x) := by
  have := G.symmetric (ind (EC G i K)) (ind (TC G i K))
  unfold dot at this
  rw [this]
  unfold count
  rw [← plus]
  apply mono; intro v
  rw [← tSplit h.core v]
  by_cases t : TC G i K v
  · obtain ⟨y,vy,ey,_⟩ := tMate h.core t
    have := nLower h.geo (ib (EC G i K)) vy
    rw [ind_true ey] at this; rw [ind_true t]; omega
  · rw [ind_false t]; omega

/-- Sums over the vertices of type `E`. -/
theorem eSums :
    let Q := S G.vs (fun x => ind (EC G i K) x * T G i (ind (XC G i K)) x)
    let t := S G.vs (fun x => ind (EC G i K) x * T G i (ind (tight G i K)) x)
    let L := S G.vs (fun x => ind (EC G i K) x * T G i (ind (loose G i K)) x)
    let M := S G.vs (fun x => ind (EC G i K) x * G.N (ind (TC G i K)) x)
    let I := S G.vs (fun x => ind (bd G i K) x * T G i (ind (XC G i K)) x) +
      S G.vs (fun x => ind (bd G i K) x * T G i (ind (tight G i K)) x)
    let e := count G (EC G i K)
    let A := count G (tA G i K)
    let B := count G (tB G i K)
    let a := count G (fa G i K)
    let b := count G (fb G i K)
    let j := count G (fj G i K)
    let k := count G (fk G i K)
    Q + t + L + 2*A + B ≤ 2*e ∧ M + Q + t ≤ e + I + a + b ∧
    2*B + M + 2*(Q+t) + L + 2*A ≤ 3*e + 2*j + k + a + b ∧ B + Q + t ≤ e + a + j + b ∧ 2*j + k ≤ I := by
  dsimp only
  have ts := h.typeSums
  have loc := fun x ex => h.eLocal (x := x) ex
  dsimp only at loc
  have sa := onSub (G := G) (P := EC G i K) (Q := fa G i K) fun x q => q.1
  have sb := onSub (G := G) (P := EC G i K) (Q := fb G i K) fun x q => q.1
  have sj := onSub (G := G) (P := EC G i K) (Q := fj G i K) fun x q => q.1
  have sk := onSub (G := G) (P := EC G i K) (Q := fk G i K) fun x q => q.1
  have c1 := onConst (G := G) (EC G i K) 1
  have si : S G.vs (fun x => ind (EC G i K) x * (ind (bd G i K) x * (T G i (ind (XC G i K)) x + T G i (ind (tight G i K)) x))) =
      S G.vs (fun x => ind (bd G i K) x * T G i (ind (XC G i K)) x) +
      S G.vs (fun x => ind (bd G i K) x * T G i (ind (tight G i K)) x) := by
    rw [← plus]; congr 1; funext x
    by_cases q : bd G i K x
    · rw [ind_true q,ind_true q.1]; omega
    · rw [ind_false q]; omega
  have l1 := on (G := G) (EC G i K) (fun x ex => (loc x ex).1)
  have l2 := on (G := G) (EC G i K) (fun x ex => (loc x ex).2.1)
  have l3 := on (G := G) (EC G i K) (fun x ex => (loc x ex).2.2.1)
  have l4 := on (G := G) (EC G i K) (fun x ex => (loc x ex).2.2.2.1)
  have l5 := on (G := G) (EC G i K) (fun x ex => (loc x ex).2.2.2.2)
  have pull : ∀ (c : Int) (f : V → Int), S G.vs (fun x => ind (EC G i K) x * (c * f x)) =
      c * S G.vs (fun x => ind (EC G i K) x * f x) := by
    intro c f; rw [← times]; congr 1; funext x; rw [Int.mul_left_comm]
  simp only [Int.mul_add,plus,pull,onConst] at l1 l2 l3 l4 l5 si
  rw [ts.1,ts.2.1] at l1
  rw [sa,sb] at l2
  rw [ts.1,ts.2.1,sa,sb,sj,sk] at l3
  rw [ts.2.1,sa,sb,sj] at l4
  rw [sj,sk] at l5
  refine ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- Sums over the vertices of type `P`. -/
theorem pSums :
    let bx := S G.vs (fun x => ind (bd G i K) x * T G i (ind (XC G i K)) x)
    let bt := S G.vs (fun x => ind (bd G i K) x * T G i (ind (tight G i K)) x)
    let x := count G (XC G i K)
    let a := count G (fa G i K)
    let b := count G (fb G i K)
    let j := count G (fj G i K)
    let k := count G (fk G i K)
    let D := count G (dbl G i K)
    let t := count G (tight G i K)
    let l := count G (loose G i K)
    ∃ Y W, Y ≤ t ∧ W ≤ l ∧ 2*a + 2*j + Y + W ≤ 2*x + 2 * count G (R G i K) ∧
      bx + Y + W ≤ 2*x + 2 * count G (R G i K) ∧ bx + 2*a + b ≤ 2*x ∧ a + b + 2*j + D ≤ x ∧
      b + k + 2*j + D ≤ x ∧ bt + b ≤ Y ∧ k ≤ W ∧ 2*D ≤ Y := by
  dsimp only
  have loc := fun v xv => h.xLocal (v := v) xv
  dsimp only at loc
  have sums : ∀ (f : V → Prop) (g : V → Prop) (c : Int), (∀ x, f x → T G i (ind g) x = c) →
      S G.vs (fun x => ind g x * T G i (ind f) x) = c * count G f := by
    intro f g c H; rw [Tsym,onEq f H,onConst]
  have a2 := sums (fa G i K) (XC G i K) 2 fun x q => q.2.1
  have j2 := sums (fj G i K) (XC G i K) 2 fun x q => q.2.1
  have b1 := sums (fb G i K) (XC G i K) 1 fun x q => q.2.1
  have k1 := sums (fk G i K) (XC G i K) 1 fun x q => q.2.1
  have b1' := sums (fb G i K) (tight G i K) 1 fun x q => q.2.2
  have k1' := sums (fk G i K) (loose G i K) 1 fun x q => q.2.2.1
  have bx := Tsym (G := G) (i := i) (ind (XC G i K)) (ind (bd G i K))
  have bt := Tsym (G := G) (i := i) (ind (tight G i K)) (ind (bd G i K))
  have d1 := onSub (G := G) (P := XC G i K) (Q := dbl G i K) fun x q => q.1
  have pull : ∀ (P : V → Prop) (c : Int) (f : V → Int), S G.vs (fun x => ind P x * (c * f x)) =
      c * S G.vs (fun x => ind P x * f x) := by
    intro P c f; rw [← times]; congr 1; funext x; rw [Int.mul_left_comm]
  have l1 := on (G := G) (XC G i K) (fun x ex => (loc x ex).1)
  have l2 := on (G := G) (XC G i K) (fun x ex => (loc x ex).2.1)
  have l3 := on (G := G) (XC G i K) (fun x ex => (loc x ex).2.2.1)
  have l4 := on (G := G) (XC G i K) (fun x ex => (loc x ex).2.2.2.1)
  have l5 := on (G := G) (XC G i K) (fun x ex => (loc x ex).2.2.2.2)
  have lt := on (G := G) (tight G i K) (fun x ex => h.tLocal (v := x) ex)
  have ll := on (G := G) (loose G i K) (fun x ex => h.lLocal (v := x) ex)
  simp only [Int.mul_add,plus,pull,onConst] at l1 l2 l3 l4 l5 lt ll
  rw [a2,j2] at l1; rw [bx] at l2; rw [bx,a2,b1] at l3; rw [a2,b1,j2,d1] at l4; rw [b1,k1,j2,d1] at l5
  rw [bt,b1'] at lt; rw [k1'] at ll
  -- edges between the two kinds of `P`
  have flip1 := G.symmetric (ind (tight G i K)) (ind (PP G i K))
  have flip2 := G.symmetric (ind (loose G i K)) (ind (PP G i K))
  unfold dot at flip1 flip2
  have ppS : ∀ y, ind (PP G i K) y = ind (XC G i K) y + ind (J G K) y := by
    intro y
    by_cases p : PP G i K y
    · by_cases c : G.Clear y
      · rw [ind_true p,ind_true (P := XC G i K) ⟨p.1,p.2,c⟩,ind_false (h.nJ c)]; rfl
      · rw [ind_true p,ind_false (fun x : XC G i K y => c x.2.2),ind_true (P := J G K) ⟨p.1.1,c⟩]; rfl
    · rw [ind_false p,ind_false (fun x : XC G i K y => p ⟨x.1,x.2.1⟩),
        ind_false (fun j : J G K y => p ⟨⟨j.1,(jType h.core j).1⟩,(jType h.core j).2.1⟩)]; rfl
  have jLe : ∀ y, J G K y → G.N (ind (tight G i K)) y + G.N (ind (loose G i K)) y ≤ 1 := by
    intro y j
    obtain ⟨_,n2,_,p,yp,pp,jp⟩ := jType h.core j
    obtain ⟨q,r,t⟩ := first h.geo yp
    unfold nP at n2
    rw [t.eval] at n2 ⊢; rw [t.eval]
    have none : ind (tight G i K) p = 0 ∧ ind (loose G i K) p = 0 :=
      ⟨ind_false fun q => jp.2 (h.tClear q.1),ind_false fun q => jp.2 (h.tClear q.1)⟩
    have le : ∀ q, ind (tight G i K) q + ind (loose G i K) q ≤ P (G.paint i) q := by
      intro q
      by_cases c : G.paint i q = 2
      · have := (h.excl q).1; have := ib (pp2 G i) q; simp only [P,bit,c]; norm_num; omega
      · have := h.notP c; simp only [P,bit,c,if_false]; omega
    have := le q; have := le r
    simp only [P,bit,pp] at n2 this ⊢
    norm_num at n2
    have lq := le q
    simp only [P,bit] at lq
    omega
  have jSum := on (G := G) (J G K) jLe
  have ex := exPairs h.core
  simp only [Int.mul_add,plus,onConst] at jSum
  have e1 : S G.vs (fun x => ind (PP G i K) x * G.N (ind (tight G i K)) x) =
      S G.vs (fun x => ind (XC G i K) x * G.N (ind (tight G i K)) x) + S G.vs (fun x => ind (J G K) x * G.N (ind (tight G i K)) x) := by
    rw [← plus]; congr 1; funext x; rw [ppS,Int.add_mul]
  have e2 : S G.vs (fun x => ind (PP G i K) x * G.N (ind (loose G i K)) x) =
      S G.vs (fun x => ind (XC G i K) x * G.N (ind (loose G i K)) x) + S G.vs (fun x => ind (J G K) x * G.N (ind (loose G i K)) x) := by
    rw [← plus]; congr 1; funext x; rw [ppS,Int.add_mul]
  have cap : ∀ P' : V → Prop, (∀ v, P' v → G.nP i v = 1) →
      S G.vs (fun x => ind P' x * G.N (ind (PP G i K)) x) ≤ count G P' := by
    intro P' H
    have := on (G := G) P' (f := G.N (ind (PP G i K))) (g := fun _ => 1) (fun v p => by
      rw [← H v p]; apply nMono; intro y
      by_cases c : PP G i K y
      · rw [ind_true c]; simp [P,bit,c.1.2]
      · rw [ind_false c]; exact bnn _)
    rw [onConst] at this; omega
  have cT := cap (tight G i K) fun v t => t.1.2
  have cL := cap (loose G i K) fun v t => t.1.2
  have j0 : 0 ≤ S G.vs (fun x => ind (J G K) x * G.N (ind (tight G i K)) x) :=
    sumNN _ fun x => Int.mul_nonneg (ib _ _) (nNN h.geo (ib _) _)
  have dd : 2 * count G (dbl G i K) ≤ S G.vs (fun x => ind (XC G i K) x * G.N (ind (tight G i K)) x) := by
    have := on (G := G) (XC G i K) (f := fun x => 2 * ind (dbl G i K) x) (g := G.N (ind (tight G i K))) (fun v x => by
      by_cases q : dbl G i K v
      · rw [ind_true q,q.2]; decide
      · rw [ind_false q]; have := nNN h.geo (ib (tight G i K)) v; omega)
    rw [pull,d1] at this; exact this
  rw [flip1] at lt cT; rw [flip2] at ll cL
  refine ⟨S G.vs (fun x => ind (PP G i K) x * G.N (ind (tight G i K)) x),
    S G.vs (fun x => ind (PP G i K) x * G.N (ind (loose G i K)) x),cT,cL,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

end SubcubicPacking.Crit
