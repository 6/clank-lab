import Main
namespace Cage
-- New vertex labels in terms of the duads and synthemes, ordered as in audit.py.
-- [11, 17, 14, 12, 0, 16, 15, 9, 22, 25, 18, 21, 7, 1, 19, 13, 24, 5, 3, 27, 29, 6, 28, 4, 20, 26, 8, 23, 2, 10]
abbrev V := Fin 30
def nb (v : V) : List V :=
  ([[1, 8, 9],
    [0, 3, 4],
    [6, 10, 11],
    [1, 19, 24],
    [1, 5, 6],
    [4, 15, 29],
    [2, 4, 7],
    [6, 20, 25],
    [0, 12, 28],
    [0, 18, 21],
    [2, 13, 21],
    [2, 17, 28],
    [8, 14, 20],
    [10, 14, 24],
    [12, 13, 15],
    [5, 14, 16],
    [15, 17, 18],
    [11, 16, 19],
    [9, 16, 25],
    [3, 17, 23],
    [7, 12, 23],
    [9, 10, 22],
    [21, 23, 29],
    [19, 20, 22],
    [3, 13, 26],
    [7, 18, 26],
    [24, 25, 27],
    [26, 28, 29],
    [8, 11, 27],
    [5, 22, 27]] : List (List V))[v.val]?.getD []

def edge (a b : V) : Bool := (nb a).contains b

def safe (a : V) (seen : List V) (b : V) : Nat → Bool
  | 0 => decide (seen.length < 2) || !edge b a
  | k+1 => (decide (seen.length < 2) || !edge b a) &&
      (nb b).all fun c => seen.contains c || safe a (b :: seen) c k

theorem tested : ∀ a : V, safe a [] a 5 = true := by decide +kernel

theorem simple : ∀ a : V, edge a a = false := by decide +kernel
theorem symm : ∀ a b : V, edge a b = edge b a := by decide +kernel
theorem cubic : ∀ a : V, ((List.finRange 30).filter (edge a)).length = 3 := by decide +kernel

theorem safe_path (a z : V) (tail : List V) (b : V) (seen : List V) (fuel : Nat)
    (hs : safe a seen b fuel = true) (nd : (b::tail).Nodup)
    (away : ∀ x ∈ tail, x ∉ seen)
    (last : (b::tail).getLast? = some z)
    (step : ∀ ij ∈ (b::tail).zip tail, edge ij.1 ij.2 = true)
    (back : edge z a = true) (hf : tail.length ≤ fuel) : seen.length + tail.length < 2 := by
  induction tail generalizing b seen fuel with
  | nil =>
    simp at last
    subst z
    cases fuel <;> simp [safe,back] at hs <;> simp <;> grind
  | cons c l ih =>
    cases fuel with
    | zero => simp at hf
    | succ k =>
      rw [safe,Bool.and_eq_true,List.all_eq_true] at hs
      have ec : c ∈ nb b := List.contains_iff_mem.mp (step (b,c) (by simp))
      have hc := hs.2 c ec
      have ha := away c (by simp)
      simp [ha] at hc
      rw [List.getLast?_cons_cons] at last
      obtain ⟨hb,hn⟩ := List.nodup_cons.mp nd
      have reduced := ih c (b::seen) k hc hn (by grind) last
        (fun ij hij => step ij (by simp [hij])) (by simpa using hf)
      simp at reduced ⊢
      omega

def tutteCoxeter : Graph 30 where
  adj := edge
  simple := simple
  symm := symm
  cubic := cubic
  girth := by
    intro p a b nd head last step back lo
    cases p with
    | nil => simp at head
    | cons v l =>
      simp at head
      subst v
      by_cases hh : l.length ≤ 5
      · have h := safe_path a b l a [] 5 (tested a) nd (by simp) last step back hh
        simp at lo h
        omega
      · simp; omega

def ind (s : List V) := s.all fun i => s.all fun j => !(edge i j)
def freeAt (a j : V) := !edge a j
def good (l : List V) := (powers l).filter ind

theorem restrict (f : V → Bool) (l : List V) :
    powers (l.filter f) = (powers l).filter (fun s => s.all f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : f a <;> simp [ha,powers,List.filter_map, Function.comp_def, ih]

theorem ind_cons (a : V) (s : List V) :
    ind (a::s) = (ind s && s.all (freeAt a)) := by
  apply Bool.eq_iff_iff.mpr
  simp [ind,freeAt,List.all_eq_true,simple]
  grind [symm]

theorem split_good (a : V) (l : List V) :
    good (a::l) = good l ++ (good (l.filter (freeAt a))).map (a :: ·) := by
  simp [good,powers,List.filter_map,Function.comp_def,restrict,List.filter_filter,ind_cons]

def coeff : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::l, k+1 => coeff l k

def plus : List Nat → List Nat → List Nat
  | [], t => t
  | s, [] => s
  | a::l, b::t => (a+b) :: plus l t

theorem sum_coeff (l t : List Nat) (k : Nat) :
    coeff (plus l t) k = coeff l k + coeff t k := by
  induction l generalizing k t with
  | nil => simp [plus,coeff]
  | cons a l ih => cases t <;> cases k <;> simp [plus,coeff,ih]

def hist (l : List V) (p : List Nat) : Prop :=
  ∀ k, ((good l).map List.length).count k = coeff p k

theorem empty : hist [] [1] := by
  intro k
  change [0].count k = coeff [1] k
  cases k <;> simp [coeff]

theorem shift_count (s : List (List V)) (k : Nat) :
    (s.map (fun t => t.length + 1)).count k =
      match k with
      | 0 => 0
      | i+1 => (s.map List.length).count i := by
  cases k <;> induction s <;> simp_all [List.count_cons]

theorem combine (a : V) (l : List V) {p q : List Nat}
    (hp : hist l p) (hq : hist (l.filter (freeAt a)) q) :
    hist (a::l) (plus p (0::q)) := by
  intro k
  rw [split_good,List.map_append,List.count_append,hp k,sum_coeff,List.map_map]
  simp only [Function.comp_def,List.length_cons,shift_count]
  cases k <;> simp [coeff,hq _]

end Cage
