import Disks

/- Finite sequences of path replacements, with unchanged paths above and below. -/
namespace Upward

inductive Sweep : Nat → Nat → Type where
  | face (i j : Nat) : Sweep (i+2) (j+2)
  | pad (a : Nat) {m n : Nat} (w : Sweep m n) (b : Nat) : Sweep (a+m+b) (a+n+b)
  | join {m n k : Nat} (w : Sweep m n) (z : Sweep n k) : Sweep m k

variable {p m n k : Nat} (g : Layout p)

/-- Paths are lists of spine positions. In a face, the two sets of
interior vertices are disjoint. In a join, the two pieces share only
their common frontier. U records the positions of vertices used. -/
def Trace : {m n : Nat} → Sweep m n → Path → Path → SetV → Prop
  | m, n, w, l, r, U => Side g U m l ∧ Side g U n r ∧
    match w with
    | .face _ _ => ∃ a b i j, l = a :: i ++ [b] ∧ r = a :: j ++ [b] ∧
        (∀ x ∈ i, x ∉ j) ∧ (∀ x, U x ↔ x ∈ l ∨ x ∈ r)
    | .pad a w b => ∃ i j v z : Path, ∃ V : SetV, i.length = a ∧ j.length = b ∧
        l = i ++ v ++ j ∧ r = i ++ z ++ j ∧ Trace w v z V ∧
        (∀ x, V x → x ∉ i ∧ x ∉ j) ∧ (∀ x, U x ↔ x ∈ i ∨ V x ∨ x ∈ j)
    | .join w z => ∃ v, ∃ V W : SetV, Trace w l v V ∧ Trace z v r W ∧
        (∀ x, V x → W x → x ∈ v) ∧ (∀ x, U x ↔ V x ∨ W x)

def HasPages (p : Nat) (w : Sweep m n) :=
  ∃ (g : Layout p) (l r : Path) (U : SetV), Trace g w l r U

def SweepClaim := ∀ p : Nat, ∃ n, ∃ w : Sweep n 2, ¬ HasPages p w

variable {g} {l r : Path} {U V : SetV}

theorem Side.more (h : Side g U n l) (incl : ∀ x, U x → V x) :
    Side g V n l := ⟨h.len,h.path,fun x hx => incl x (h.mem x hx)⟩

theorem Fits.more {d : Disk m n} (h : Fits g d l r U) (incl : ∀ x, U x → V x) :
    Fits g d l r V := by
  induction d generalizing l r with
  | face i j =>
    rw [Fits] at h ⊢
    exact ⟨h.1.more incl,h.2.1.more incl,h.2.2⟩
  | pad a d b ih =>
    rw [Fits] at h ⊢
    obtain ⟨hl,hr,i,j,v,w,hi,hj,e,f,t⟩ := h
    exact ⟨hl.more incl,hr.more incl,i,j,v,w,hi,hj,e,f,ih t⟩
  | glue d e ih jh =>
    rw [Fits] at h ⊢
    obtain ⟨hl,hr,v,u,w⟩ := h
    exact ⟨hl.more incl,hr.more incl,v,ih u,jh w⟩
  | flip d ih =>
    rw [Fits] at h ⊢
    exact ⟨h.1.more incl,h.2.1.more incl,ih h.2.2⟩
  | surround d e _ _ =>
    rw [Fits] at h ⊢
    obtain ⟨hl,hr,A,a,b,B,mid,M,N,t,u,f1,f2,s1,s2,sep⟩ := h
    exact ⟨hl.more incl,hr.more incl,A,a,b,B,mid,M,N,t,u,f1,f2,
      fun x hx => incl x (s1 x hx),fun x hx => incl x (s2 x hx),sep⟩

theorem backward (w : Sweep m n) :
    ∃ z : Sweep n m, ∀ (p : Nat) (g : Layout p) l r U,
      Trace g z l r U → Trace g w r l U := by
  induction w with
  | face i j =>
    refine ⟨.face j i,?_⟩
    intro p g l r U h
    rw [Trace] at h ⊢
    obtain ⟨hl,hr,a,b,i,j,e,f,s,u⟩ := h
    exact ⟨hr,hl,a,b,j,i,f,e,fun x hx hy => s x hy hx,
      fun x => (u x).trans or_comm⟩
  | pad a w b ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨.pad a z b,?_⟩
    intro p g l r U h
    rw [Trace] at h ⊢
    obtain ⟨hl,hr,i,j,v,u,V,h1,h2,e,f,t,s,rw⟩ := h
    exact ⟨hr,hl,i,j,u,v,V,h1,h2,f,e,hz p g v u V t,s,rw⟩
  | join w z ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    refine ⟨.join v u,?_⟩
    intro p g l r U h
    rw [Trace] at h ⊢
    obtain ⟨hl,hr,j,V,W,t1,t2,meet,both⟩ := h
    exact ⟨hr,hl,j,W,V,hu p g j r W t2,hv p g l j V t1,
      fun x hx hy => meet x hy hx,fun x => (both x).trans or_comm⟩

theorem endpoints {d : Disk m n} (f : Fits g d l r U) :
    l.head? = r.head? ∧ l.getLast? = r.getLast? := by
  induction d generalizing l r U with
  | face i j =>
    rw [Fits] at f
    obtain ⟨_,_,a,b,i,j,rfl,rfl⟩ := f
    simp only [List.getLast?_append]
    simp
  | pad a d b ih =>
    rw [Fits] at f
    obtain ⟨_,_,i,j,v,w,_,_,rfl,rfl,t⟩ := f
    obtain ⟨h1,h2⟩ := ih t
    simp only [List.head?_append,List.getLast?_append,h1,h2,and_self]
  | glue d e ih jh =>
    rw [Fits] at f
    obtain ⟨_,_,v,t1,t2⟩ := f
    exact ⟨(ih t1).1.trans (jh t2).1,(ih t1).2.trans (jh t2).2⟩
  | flip d ih =>
    rw [Fits] at f
    obtain ⟨h1,h2⟩ := ih f.2.2
    exact ⟨h1.symm,h2.symm⟩
  | surround d e _ _ =>
    rw [Fits] at f
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ := f
    simp only [List.getLast?_append]
    simp

theorem diskEnds {d : Disk 4 2} {A a b B : Nat} (h : Fits g d [A,a,b,B] r U) :
    r = [A,B] := by
  obtain ⟨x,y,rfl⟩ := two h.sides.2.len
  have e := endpoints h
  simp at e
  rw [e.1,e.2]

theorem toSweep (d : Disk m n) :
    ∃ w : Sweep m n, ∀ (p : Nat) (g : Layout p) l r U,
      Trace g w l r U → Fits g d l r U := by
  induction d with
  | face i j =>
    refine ⟨.face i j,?_⟩
    intro p g l r U h
    rw [Trace] at h
    rw [Fits]
    obtain ⟨hl,hr,a,b,i,j,e,f,_⟩ := h
    exact ⟨hl,hr,a,b,i,j,e,f⟩
  | pad a d b ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨.pad a z b,?_⟩
    intro p g l r U h
    rw [Trace] at h
    rw [Fits]
    obtain ⟨hl,hr,i,j,v,u,V,h1,h2,e,f,t,_,both⟩ := h
    exact ⟨hl,hr,i,j,v,u,h1,h2,e,f,(hz p g v u V t).more
      fun x hx => (both x).mpr (.inr (.inl hx))⟩
  | glue d e ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    refine ⟨.join u v,?_⟩
    intro p g l r U h
    rw [Trace] at h
    rw [Fits]
    obtain ⟨hl,hr,j,V,W,t1,t2,_,both⟩ := h
    exact ⟨hl,hr,j,(hu p g l j V t1).more (fun x hx => (both x).mpr (.inl hx)),
      (hv p g j r W t2).more fun x hx => (both x).mpr (.inr hx)⟩
  | flip d ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨z,hz⟩ := backward w
    refine ⟨z,?_⟩
    intro p g l r U h
    rw [Fits]
    have f := hw p g r l U (hz p g l r U h)
    exact ⟨f.sides.2,f.sides.1,f⟩
  | @surround m d e ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    have align : 1 + m + 1 = m+2 := by omega
    suffices ∃ w : Sweep (m+2) 2, ∀ p (g : Layout p) l r U,
        Trace g w l r U → Fits g (.surround d e) l r U from this
    let w := Sweep.join (.pad 1 u 1) v
    refine ⟨align ▸ w,?_⟩
    intro p g l r U h
    have unc : ∀ {i j : Nat} (e : i = j) (w : Sweep i 2),
        Trace g (e ▸ w : Sweep j 2) l r U → Trace g w l r U := by
      intro i j e w
      subst j
      exact id
    have h0 := unc align w h
    unfold w at h0
    rw [Trace] at h0
    obtain ⟨hl,hr,j,V,W,t1,t2,meet,both⟩ := h0
    rw [Trace] at t1
    obtain ⟨_,_,xs,ys,mid,pair,M,hx,hy,rfl,rfl,t,sep,sum⟩ := t1
    have one : ∀ xs : Path, xs.length = 1 → ∃ x, xs = [x] := by
      intro xs len
      match xs with
      | [x] => exact ⟨_,rfl⟩
      | [] | _::_::_ => simp at len
    obtain ⟨A,rfl⟩ := one _ hx
    obtain ⟨B,rfl⟩ := one _ hy
    have inner := hu p g mid pair M t
    obtain ⟨a,b,rfl⟩ := two inner.sides.2.len
    have outer := hv p g _ r W t2
    rw [Fits]
    have he : r = [A,B] := by
      exact diskEnds outer
    refine ⟨⟨hl.len.trans align,hl.path,hl.mem⟩,hr,A,a,b,B,mid,M,W,rfl,he,inner,
      outer,fun x hx => (both x).mpr (.inl ((sum x).mpr (.inr (.inl hx)))),
      fun x hx => (both x).mpr (.inr hx),?_⟩
    intro x xm xw
    have e := meet x ((sum x).mpr (.inr (.inl xm))) xw
    have dp := sep x xm
    simp at e dp
    omega

theorem no_constant : SweepClaim := by
  intro p
  obtain ⟨n,d,impossible⟩ := unbounded p
  obtain ⟨w,hw⟩ := toSweep d
  refine ⟨n,w,?_⟩
  rintro ⟨g,l,r,U,h⟩
  exact impossible ⟨g,l,r,U,hw p g l r U h⟩

end Upward
