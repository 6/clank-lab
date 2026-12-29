import Boxes

namespace Gompf.Gram
namespace Finite

def InBox (p : M) (L : V) (mass : Int) (w : V) :=
  let n := tr p
  box n (3*(n-1)*(n-1)*mass) (dot L w) (dot L (mv p w))
    (dot L (mv (q p) w)) (dot L (mv (r p) w))

variable {p : M} {f : Flag} {g n mass : Int}

theorem fit_box (h : CS p) (hn : 70 ≤ tr p) (L w : V)
    (cap : value (tp p) L*value p w ≤ mass) :
    ∃ a, Commutes p a ∧ InBox p L mass (mv a w) := by
  obtain ⟨a,ha,b⟩ := exists_balanced L w h hn
  refine ⟨a,ha,b.boxed ?_⟩
  rw [base_gram_value L _ h hn,valMul ha.1 ha.2]
  have j := Int.mul_le_mul_of_nonneg_left cap (sq_nn (tr p-1))
  grind only

def rightCap (n : Int) := max (30000+n-5) (cutoff n*n / 100)
def leftCap (n : Int) := 41*(n+165) / 100

def Tests (p : M) (out : Flag → Prop) (f : Flag) (g : Int) :=
  (g = 1 → f.d ≤ 30000+tr p-5 → out f) ∧
  (100*(g*g*f.d) ≤ cutoff (tr p)*tr p →
    (g = 1 → ¬Mark f) ∧ (g = 3 → ¬ReverseThree p f))

structure Cell (f : Flag) (n : Int) (out : Flag → Prop) : Prop where
  left : ∀ w, w ≠ ⟨0,0,0⟩ →
    InBox (tp (canonical f n)) e₁ (f.d*leftCap n) w →
    leftCap n < value (tp (canonical f n)) w
  right : ∀ w s g, g = 1 ∨ g = 3 → g*g*s.d ≤ rightCap n →
    InBox (canonical f n) e₂ (f.d*f.d*rightCap n) w →
    IndexAt (canonical f n) s g w → Tests (canonical f n) out s g

theorem rightWeight (f : Flag) (n : Int) : value (tp (canonical f n)) e₂ = f.d*f.d := by
  simp [canonical,S,value,tp,e₂,cross,dot,mv,mag]
  have := sq_nn f.d
  omega

theorem leftWeight (f : Flag) (n : Int) (d : 0 ≤ f.d) :
    value (canonical f n) e₁ = f.d := by
  simp [canonical,S,value,e₁,cross,dot,mv,mag]
  omega

theorem traceC (f : Flag) (n : Int) : tr (canonical f n) = n := by
  simp [canonical,S,tr]
  omega

end Finite
namespace Finite

variable {p : M} {f : Flag} {g n : Int} {out : Flag → Prop}

structure Local (p : M) (out : Flag → Prop) : Prop where
  low : 70 ≤ N p
  high : N p ≤ 30000
  dual : Dual p
  closed : ∀ {s}, Index p s 1 → s.d ≤ 30000+N p-5 → out s
  one : ∀ {s}, Small p s 1 → ¬Mark s
  three : ∀ {s}, Small p s 3 → ¬ReverseThree p s

theorem Cell.dual (a : Cell f n out) (h : CS (canonical f n)) (d : 0 ≤ f.d)
    (hn : 70 ≤ n) (hi : n ≤ 30000) : Dual (canonical f n) := by
  have eq : N (canonical f n) = n := by unfold N; rw [traceC]; omega
  intro v nv
  simp only [eq,hi,↓reduceIte]
  apply Classical.byContradiction; intro bad
  have lim : value (tp (canonical f n)) v ≤ leftCap n := by unfold leftCap; omega
  have cap := Int.mul_le_mul_of_nonneg_left lim d
  rw [← leftWeight f n d] at cap
  obtain ⟨b,u,bx⟩ := fit_box (cs_tp h) (by rw [tr_tp,traceC]; exact hn) e₁ v cap
  rw [leftWeight f n d] at bx
  have k := a.left _ (irreducible_vec u.1 nv) bx
  rw [valMul u.1 u.2] at k
  omega

theorem Cell.tests (a : Cell f n out) (h : CS (canonical f n)) (hn : 70 ≤ n)
    {s : Flag} (i : Index (canonical f n) s g) (g0 : g = 1 ∨ g = 3)
    (cap : g*g*s.d ≤ rightCap n) : Tests (canonical f n) out s g := by
  obtain ⟨v,m⟩ := indexAt_iff.mp i
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := id m
  have l := Int.mul_le_mul_of_nonneg_left cap (sq_nn f.d)
  rw [←eq,←rightWeight f n] at l
  obtain ⟨b,u,bx⟩ := fit_box h (by rw [traceC]; exact hn) e₂ v l
  rw [rightWeight] at bx
  exact a.right _ _ _ g0 cap bx (indexAtMul u.1 u.2 m)

theorem Cell.localize (a : Cell f n out) (h : CS (canonical f n)) (d : 0 ≤ f.d)
    (hn : 70 ≤ n) (hi : n ≤ 30000) : Local (canonical f n) out := by
  have eq : N (canonical f n) = n := by unfold N; rw [traceC]; omega
  have aux {s : Flag} {k : Int} (m : Small (canonical f n) s k) :
      (k = 1 → ¬Mark s) ∧ (k = 3 → ¬ReverseThree (canonical f n) s) := by
    have b := m.2.2
    change 100*(k*k*s.d) ≤ cutoff (N (canonical f n))*N (canonical f n) at b
    rw [eq] at b
    apply (a.tests h hn m.1 m.2.1 (by unfold rightCap; omega)).2
    rw [traceC]; exact b
  refine ⟨by omega,by omega,a.dual h d hn hi,?_,fun i => (aux i).1 rfl,fun i => (aux i).2 rfl⟩
  intro s i ds
  apply (a.tests h hn i (.inl rfl) (by unfold rightCap; omega)).1 rfl
  rw [traceC]; omega

end Finite
end Gompf.Gram
