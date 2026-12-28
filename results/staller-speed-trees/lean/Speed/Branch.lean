import Speed.Model
open T

theorem positive (k : Nat) : 0 < 2^k := Nat.pow_pos (by decide)

theorem Fits.bound (h : Fits k t m) : m < 2^k := by
  induction h <;> simp only [Nat.pow_succ, Nat.pow_zero] <;> omega

theorem Fits.built (h : Fits k t m) : Built k t := by
  induction h with
  | tip => exact .tip
  | skip _ ih | spare _ ih => exact .idle ih
  | cut c _ hy ih => exact .join c ih hy

theorem Built.full (h : Built k t) : Fits k t (2^k-1) := by
  induction h with
  | tip => exact .tip
  | @idle k t _ ih =>
    have := positive k
    rw [show 2^(k+1)-1 = 2^k+(2^k-1) by rw [Nat.pow_succ]; omega]
    exact .spare ih
  | @join t x y k c _ hy ih _ =>
    have := positive k
    rw [show 2^(k+1)-1 = 2^k+(2^k-1) by rw [Nat.pow_succ]; omega]
    exact .cut c ih hy

theorem Split.bounds (h : Split k m x y) : m < 2^k ∧ x+y = m := by
  induction h with
  | nil => exact ⟨by decide,rfl⟩
  | skip _ ih | left _ ih | right _ ih => rw [Nat.pow_succ]; omega

theorem zeroSplit {k m : Nat} (hm : m < 2^k) : Split k m m 0 := by
  induction k generalizing m with
  | zero => have : m = 0 := by simpa using hm
            subst m; exact .nil
  | succ k ih =>
    rw [Nat.pow_succ] at hm
    by_cases h : m < 2^k
    · exact .skip (ih h)
    · have eq : m = 2^k + (m-2^k) := by omega
      rw [eq]; exact .left (ih (by omega))

theorem dropHigh (h : Fits (k+1) t m) (hm : m < 2^k) : Fits k t m := by
  cases h <;> first | assumption | omega

theorem atHigh (h : Fits (k+1) t m) (hm : 2^k ≤ m) :
    Fits k t (m-2^k) ∨ ∃ x y, Cut t x y ∧ Fits k x (m-2^k) ∧ Built k y := by
  cases h with
  | skip h => have := h.bound; omega
  | spare h => left; simpa using h
  | cut c h hy => exact .inr ⟨_,_,c,by simpa using h,hy⟩

def Decomp (k : Nat) (a b : T) (m : Nat) :=
  ∃ x y z, Split k m x y ∧ Fits k a x ∧ Fits k b z ∧ z < y

theorem dismantle (h : Fits k t m) : ∀ a b, t = add a b → Decomp k a b m := by
  induction h with
  | tip => intro a b e; cases e
  | skip _ ih =>
    rintro a b rfl
    obtain ⟨x,y,z,s,ha,hb,l⟩ := ih a b rfl
    exact ⟨_,_,_,.skip s,.skip ha,.skip hb,l⟩
  | spare _ ih =>
    rintro a b rfl
    obtain ⟨x,y,z,s,ha,hb,l⟩ := ih a b rfl
    exact ⟨_,_,_,.left s,.spare ha,.skip hb,l⟩
  | @cut t u v k m c hu hv ih =>
    rintro a b rfl
    cases c with
    | here =>
      have := positive k
      exact ⟨_,_,_, .right (zeroSplit hu.bound), .skip hu, .skip hv.full, by omega⟩
    | left c =>
      obtain ⟨x,y,z,s,ha,hb,l⟩ := ih _ _ rfl
      exact ⟨_,_,_, .left s, .cut c ha hv, .skip hb,l⟩
    | right c =>
      obtain ⟨x,y,z,s,ha,hb,l⟩ := ih _ _ rfl
      exact ⟨_,_,_, .right s, .skip ha, .cut c hb hv,by omega⟩

theorem widen (s : Split k m x y) : ∀ {t}, Fits k t x → Fits k t m := by
  induction s with
  | nil => exact fun h => h
  | skip s ih =>
    intro t h
    have := s.bounds
    exact .skip (ih (dropHigh h (by omega)))
  | right s ih =>
    intro t h
    have := s.bounds
    exact .spare (ih (dropHigh h (by omega)))
  | left s ih =>
    intro t h
    have hh := atHigh h (by omega)
    rw [Nat.add_sub_cancel_left] at hh
    rcases hh with g | ⟨u,v,c,g,p⟩
    · exact .spare (ih g)
    · exact .cut c (ih g) p

theorem assemble (s : Split k m x y) : ∀ {a b z}, Fits k a x → Fits k b z →
    z < y → Fits k (add a b) m := by
  induction s with
  | nil => intro a b z _ _ l; omega
  | skip s ih =>
    intro a b z ha hb l
    have := s.bounds
    exact .skip (ih (dropHigh ha (by omega)) (dropHigh hb (by omega)) l)
  | @left k m x y s ih =>
    intro a b z ha hb l
    have := s.bounds
    have h := dropHigh hb (by omega)
    have hh := atHigh ha (by omega)
    rw [Nat.add_sub_cancel_left] at hh
    rcases hh with hx | ⟨u,v,c,hx,hv⟩
    · exact .spare (ih hx h l)
    · exact .cut (.left c) (ih hx h l) hv
  | @right k m x y s ih =>
    intro a b z ha hb l
    have := s.bounds
    have h := dropHigh ha (by omega)
    by_cases lz : z < 2^k
    · exact .cut .here (widen s h) (dropHigh hb lz).built
    rcases atHigh hb (by omega) with hz | ⟨u,v,c,hz,hv⟩
    · exact .cut .here (widen s h) hz.built
    · exact .cut (.right c) (ih h hz (by omega)) hv

theorem branchOK : Branch := by
  intro k a b m
  constructor
  · exact fun h => dismantle h a b rfl
  · rintro ⟨x,y,z,s,ha,hb,l⟩
    exact assemble s ha hb l

