import Ratio
namespace Gompf.Gram
namespace Ratio

def mult (x y : Int) := ceil (x*y) unit

def score (a b A T H D R Q : Int) : Int :=
  a*a*mult R T + a*mult T A + mult (mult T T) Q + a*a*mult A A +
  a*mult (mult (mult H H) H) D + a*a*mult (mult A A) Q + b*b*Q

def expand (a b s t n d : Int) : Int :=
  a*a*n*n*t + a*n*t*s + t*t + a*a*n*s*s + a*s*s*s + a*a*s*s + b*b*d*d

variable {m a b d n s t A T H D R Q u v : Int}
theorem combine (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hA : Cap s d A) (hT : Cap t d T) (hH : Cap (m*s) d H)
    (hD : Cap d (m*m*m*n) D) (hR : Cap n d R) (hQ : Cap 1 n Q) :
    unit*expand a b s t n d ≤ score a b A T H D R Q * (d*d*n) := by
  have pn := hQ.pd
  have pd := hA.pd
  have na := Int.le_of_lt ha
  have naa := Int.le_of_lt (Int.mul_pos ha ha)
  have nb := Int.le_of_lt (Int.mul_pos hb hb)
  have x₁ := (((hR.times hT).scale naa).pad pn).le
  have x₂ := (((hT.times hA).scale na).pad pn).le
  have x₃ := ((hT.times hT).times hQ).le
  have x₄ := (((hA.times hA).scale naa).pad pn).le
  have g := (((hH.times hH).times hH).times hD)
  have y := (g.change (y:=s*s*s*(m*m*m*d)) (e:=d*d*n*(m*m*m*d))
    (by grind only) (by grind only)).cancel (Int.mul_pos (Int.mul_pos (Int.mul_pos hm hm) hm) pd)
  have x₅ := (y.scale na).le
  have x₆ := (((hA.times hA).times hQ).scale naa).le
  have x₇ := ((hQ.scale nb).pad (Int.mul_pos pd pd)).le
  unfold score expand mult
  grind only

def capR (u v : Int) := ceil (unit*u) v
def capQ (u : Int) := ceil (unit*1) u

theorem traceCap (hu : 0 < u) (hv : 0 < 2*u-5) (hn : u ≤ n) (hd : 2*n-5 ≤ d) :
    Cap n d (capR u (2*u-5)) := by
  apply cap_of_ratio (by omega) (by omega) hv
  have := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hu)
  grind only

def line (u B L j a b : Int) : Prop :=
  let v := 2*u-5
  0 < j ∧ size a (j-1) u < B*v ∧
  100*score a b (capA j a b v) (capT j a b v) (capH j a b v)
    (capD j a u B) (capR u v) (capQ u) ≤ unit*a*L

instance (u B L j a b : Int) : Decidable (line u B L j a b) := by
  unfold line; infer_instance
end Ratio
namespace Ratio

variable {m M a b d n u j B L e : Int}

theorem line_bound (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hi : m ≤ M)
    (hu : 70 ≤ u) (hn : u ≤ n) (hd : 2*n-5 ≤ d) (bd : 0 < B)
    (sz : B*d ≤ size a m n) (pr : m*M ≤ b*d+a*a)
    (est : a*e*(d*d) ≤ expand a b (total m M a) (prod m M a) n d)
    (cert : line u B L j a b) : 100*e ≤ L*n := by
  obtain ⟨pj,cut,c⟩ := cert
  have pu : 0 < u := by omega
  have pv : 0 < 2*u-5 := by omega
  have pd : 0 < d := by omega
  have low := lower ha hm pu hn hd bd sz cut
  have r : Range m M a b d j (2*u-5) := ⟨pj,pv,ha,hb,low,hi,by omega,pr⟩
  have inv : Cap 1 n (capQ u) := cap_of_ratio (by decide) (by omega) pu (by omega)
  have g := combine ha hb hm r.sumCap r.prodCap r.highCap
    (capEdge ha pj pu hn low pd bd sz) (traceCap pu pv hn hd) inv
  have x := Int.mul_le_mul_of_nonneg_left est (Int.le_of_lt up)
  have y := Int.mul_le_mul_of_nonneg_right c (Int.le_of_lt
    (Int.mul_pos (Int.mul_pos pd pd) (by omega : 0 < n)))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos up ha) (Int.mul_pos pd pd))
  grind only

def choose (u a : Int) : Int :=
  if u = 70 then (if a = 1 then 12 else if a = 2 then 8 else if a = 3 then 6 else 5)
  else if u = 200 then (if a = 1 then 16 else if a = 2 then 11 else if a = 3 then 9 else 7)
  else if u = 1000 then (if a = 1 then 30 else if a = 2 then 21 else if a = 3 then 17 else 14)
  else if u = 10000 then (if a = 1 then 91 else if a = 2 then 64 else if a = 3 then 52 else 44)
  else (if a = 1 then 154 else if a = 2 then 109 else if a = 3 then 88 else 76)

def table (u a b : Int) :=
  4 < a*b ∨ line u (threshold u) (cutoff u) (choose u a) a b

instance (u a b : Int) : Decidable (table u a b) := by unfold table; infer_instance

def starts : List Int := [70,200,1000,10000,30001]
def sides : List Int := [1,2,3,4]
set_option maxHeartbeats 1000000 in
theorem test : (starts.all fun u => sides.all fun a => sides.all fun b =>
    decide (table u a b)) = true := by decide +kernel

theorem certified (ha : 0 < a) (hb : 0 < b) (ab : a*b ≤ 4) (hn : 70 ≤ n) :
    ∃ u, 70 ≤ u ∧ u ≤ n ∧ 0 < threshold u ∧ threshold u ≤ threshold n ∧
    cutoff u = cutoff n ∧ line u (threshold u) (cutoff u) (choose u a) a b := by
  have k : ∃ u, u ∈ starts ∧ 70 ≤ u ∧ u ≤ n ∧ 0 < threshold u ∧
      threshold u ≤ threshold n ∧ cutoff u = cutoff n := by
    by_cases h : n < 200
    · exact ⟨70,by decide,by simp [threshold,cutoff,h]; omega⟩
    by_cases g : n < 1000
    · exact ⟨200,by decide,by simp [threshold,cutoff,h,g]; omega⟩
    by_cases j : n < 10000
    · exact ⟨1000,by decide,by simp [threshold,cutoff,h,g,j]; omega⟩
    by_cases p : n ≤ 30000
    · exact ⟨10000,by decide,by simp [threshold,cutoff,h,g,j,p]; omega⟩
    exact ⟨30001,by decide,by simp [threshold,cutoff,h,g,j,p]; omega⟩
  obtain ⟨u,mem,l,x,y,z,e⟩ := k
  have t := test
  simp only [List.all_eq_true,decide_eq_true_eq] at t
  have aa := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (Int.le_of_lt hb)
  have bb := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (Int.le_of_lt ha)
  exact ⟨u,l,x,y,z,e,(t u mem a (by simp [sides]; omega) b
    (by simp [sides]; omega)).resolve_left (by omega)⟩

end Ratio
end Gompf.Gram
