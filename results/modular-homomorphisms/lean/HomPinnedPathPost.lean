import HomSerializeAtoms

namespace HomHardness.Blocks.PinnedPath
open Function Serialize
inductive Reg | left | right | edges | pending | a | b
  deriving DecidableEq, Fintype
inductive Words | paths | output
  deriving DecidableEq, Fintype
abbrev T := Serialize.Tape Reg Words
open Reg Words Serialize.Tape

def vals (l r e k a b : ℕ) : Reg → ℕ
  | .left => l | .right => r | .edges => e | .pending => k | .a => a | .b => b

def words (src out : Word) : Words → Word
  | .paths => src | .output => out
abbrev σ (l r e k a b : ℕ) (src out : Word) : Store T := state (vals l r e k a b) (words src out)
variable {o : Word → Option ℕ}

theorem updV (l r e k a b z : ℕ) (c : Reg) :
    update (vals l r e k a b) c z =
      vals (if c=left then z else l) (if c=right then z else r)
        (if c=edges then z else e) (if c=pending then z else k)
        (if c=Reg.a then z else a) (if c=Reg.b then z else b) := by
  funext j; cases c <;> cases j <;> simp [vals]
theorem updW (s w : Word) (c : Words) (z : Word) :
    update (words s w) c z = words (if c=paths then z else s) (if c=output then z else w) := by
  funext j; cases c <;> cases j <;> simp [words]

def pairWord (x y : ℕ) := unary x++unary y++unary y++unary x

def pair : Block T :=
  .seq (.token (word paths) (count a) scratch) (.seq (.token (word paths) (count b) scratch) (.seq (address output [a]) (.seq (address output [b]) (.seq (address output [b]) (.seq (address output [a]) (.seq (.erase (count a)) (.erase (count b))))))))

theorem pair_exec (l r e k x y : ℕ) (tail out : Word) :
    Executes o pair (σ l r e k 0 0 (unary x++unary y++tail) out) (16*(x+y)+28)
      (σ l r e k 0 0 tail (pairWord x y++out)) := by
  have h1 := read_exec (o := o) (vals l r e k 0 0) (words (unary x++unary y++tail) out)
    paths a x (unary y++tail) (by simp [words,List.append_assoc]) rfl
  have h2 := read_exec (o := o) (vals l r e k x 0) (words (unary y++tail) out)
    paths b y tail rfl rfl
  have h3 := address_exec (o := o) (vals l r e k x y) (words tail out) output [a]
  have h4 := address_exec (o := o) (vals l r e k x y) (words tail (unary x++out)) output [b]
  have h5 := address_exec (o := o) (vals l r e k x y) (words tail (unary y++unary x++out)) output [b]
  have h6 := address_exec (o := o) (vals l r e k x y) (words tail (unary y++unary y++unary x++out)) output [a]
  have h7 := erase_counter (o := o) (vals l r e k x y) (words tail (pairWord x y++out)) a
  have h8 := erase_counter (o := o) (vals l r e k 0 y) (words tail (pairWord x y++out)) b
  simp only [updV,updW] at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [reduceCtorEq,if_true,if_false,value,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil,vals,words,Nat.add_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [pairWord,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7 h8
  have he := Executes.seq h1 (Executes.seq h2 (Executes.seq h3 (Executes.seq h4
    (Executes.seq h5 (Executes.seq h6 (Executes.seq h7 h8))))))
  convert he using 1 <;> simp [pair,σ,pairWord,List.append_assoc]
  omega

def inputRows (es : List (ℕ × ℕ)) : Word := es.flatMap (fun z => unary z.1++unary z.2)
def symmetricRows (es : List (ℕ × ℕ)) : Word := es.reverse.flatMap (fun z => pairWord z.1 z.2)
def parse : Block T := .loop (count pending) pair pair

def parseWork : List (ℕ × ℕ) → ℕ
  | [] => 1
  | z::zs => 1+(16*(z.1+z.2)+28+parseWork zs)

theorem parse_exec (l r e : ℕ) (es : List (ℕ × ℕ)) (out : Word) :
    Executes o parse (σ l r e es.length 0 0 (inputRows es) out) (parseWork es)
      (σ l r e 0 0 0 [] (symmetricRows es++out)) := by
  induction es generalizing out with
  | nil => simpa [parse,parseWork,inputRows,symmetricRows,σ,state,vals] using
      (Executes.done (o := o) (t := count pending) (a := pair) (b := pair)
        (s := σ l r e 0 0 0 [] out) (by rfl))
  | cons z zs ih =>
    have hp : update (σ l r e (z::zs).length 0 0 (inputRows (z::zs)) out) (count pending)
        (List.replicate zs.length true) = σ l r e zs.length 0 0 (inputRows (z::zs)) out := by
      funext t; cases t with
      | count c => cases c <;> simp [σ,state,vals]
      | word w => rfl
      | scratch => rfl
    have h := pair_exec (o := o) l r e zs.length z.1 z.2 (inputRows zs) out
    have hh := Executes.loopOne (o := o) (t := count pending)
      (s := σ l r e (z::zs).length 0 0 (inputRows (z::zs)) out)
      (w := List.replicate zs.length true)
      (by simp [σ,state,vals,List.replicate_succ])
      (by rw [hp]; simpa only [inputRows,List.flatMap_cons,List.append_assoc] using h)
      (ih (pairWord z.1 z.2++out))
    simpa [parse,parseWork,symmetricRows,List.flatMap_append,List.append_assoc] using hh


def fill (cs : List Reg) (w : Word) : Block T :=
  .seq (load pending cs) (.loop (count pending) (.literal (word output) w) (.literal (word output) w))
def fillWork (v : Reg → ℕ) (cs : List Reg) (w : Word) :=
  5*value v cs+2*cs.length+1+loopCost (fun _ => w.length+1) (value v cs)

theorem fill_exec (v : Reg → ℕ) (ws : Words → Word) (cs : List Reg) (w : Word)
    (hp : v pending=0) (hd : pending∉cs) :
    Executes o (fill cs w) (state v ws) (fillWork v cs w)
      (state v (update ws output (loopWord (fun _ => w) (value v cs)++ws output))) := by
  have h1 := load_exec (o := o) v ws pending cs hd
  have h2 := loop_exec (o := o) v output pending (.literal (word output) w)
    (fun _ => w) (fun _ => w.length+1)
    (fun k ws => literal (o := o) (update v pending k) ws output w) (value v cs) ws
  have hv : update v pending 0=v := by rw [← hp]; exact update_eq_self _ _
  rw [hp,Nat.add_zero] at h1
  rw [hv] at h2
  exact Executes.seq h1 h2

theorem loopWord_const (w : Word) (k : ℕ) :
    loopWord (fun _ => w) k=(List.replicate k w).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp [loopWord,ih,List.replicate_succ',List.flatten_concat]

def leafWord (l r k : ℕ) := unary k++unary (l+r+k)++unary (l+r+k)++unary k

def leaf : Block T :=
  .seq (address output [a]) (.seq (address output [left,right,a])
    (.seq (address output [left,right,a]) (address output [a])))

theorem leaf_exec (l r e k : ℕ) (ws : Words → Word) :
    Executes o leaf (state (vals l r e 0 k 0) ws) (10*(l+r)+20*k+24)
      (state (vals l r e 0 k 0) (update ws output (leafWord l r k++ws output))) := by
  have h1 := address_exec (o := o) (vals l r e 0 k 0) ws output [a]
  have h2 := address_exec (o := o) (vals l r e 0 k 0)
    (update ws output (unary k++ws output)) output [left,right,a]
  have h3 := address_exec (o := o) (vals l r e 0 k 0)
    (update ws output (unary (l+r+k)++unary k++ws output)) output [left,right,a]
  have h4 := address_exec (o := o) (vals l r e 0 k 0)
    (update ws output (unary (l+r+k)++unary (l+r+k)++unary k++ws output)) output [a]
  simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,vals,Nat.add_zero,
    List.length_cons,List.length_nil,update_self,update_idem,List.append_assoc,Nat.add_assoc] at h1 h2 h3 h4
  have he := Executes.seq h1 (Executes.seq h2 (Executes.seq h3 h4))
  convert he using 1 <;> simp [leaf,leafWord,List.append_assoc,Nat.add_assoc]
  omega

def leaves : Block T := .seq (load a [left,right]) (.loop (count a) leaf leaf)
def leavesWork (l r : ℕ) := 5*(l+r)+5+loopCost (fun k => 10*(l+r)+20*k+24) (l+r)

theorem leaves_exec (l r e : ℕ) (src out : Word) :
    Executes o leaves (σ l r e 0 0 0 src out) (leavesWork l r)
      (σ l r e 0 0 0 src (loopWord (leafWord l r) (l+r)++out)) := by
  have h1 := load_exec (o := o) (vals l r e 0 0 0) (words src out) a [left,right] (by simp)
  have h2 := loop_exec (o := o) (vals l r e 0 0 0) output a leaf (leafWord l r)
    (fun k => 10*(l+r)+20*k+24) (by
      intro k ws
      simpa only [updV,reduceCtorEq,if_true,if_false] using leaf_exec (o := o) l r e k ws)
    (l+r) (words src out)
  simp only [updV,updW,reduceCtorEq,if_true,if_false,value,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil,vals,words,Nat.add_zero] at h1 h2
  exact Executes.seq h1 h2


def pinSuffix (n l r e a d : ℕ) : Word :=
  loopWord (fun _ => [false]) (l+r) ++ loopWord (fun _ => true::unary a) l ++
    loopWord (fun _ => true::unary d) r ++ loopWord (fun _ => [false]) (n*e)
def pins (n a d : ℕ) : Block T :=
  .seq (fill (List.replicate n edges) [false])
    (.seq (fill [right] (true::unary d))
      (.seq (fill [left] (true::unary a)) (fill [left,right] [false])))
def pinsWork (n l r e a d : ℕ) :=
  fillWork (vals l r e 0 0 0) (List.replicate n edges) [false] +
    (fillWork (vals l r e 0 0 0) [right] (true::unary d) +
    (fillWork (vals l r e 0 0 0) [left] (true::unary a) +
      fillWork (vals l r e 0 0 0) [left,right] [false]))

theorem pins_exec (n l r e a d : ℕ) (src out : Word) :
    Executes o (pins n a d) (σ l r e 0 0 0 src out) (pinsWork n l r e a d)
      (σ l r e 0 0 0 src (pinSuffix n l r e a d++out)) := by
  have h1 := fill_exec (o := o) (vals l r e 0 0 0) (words src out)
    (List.replicate n edges) [false] rfl (by simp)
  have h2 := fill_exec (o := o) (vals l r e 0 0 0)
    (words src (loopWord (fun _ => [false]) (n*e)++out))
    [right] (true::unary d) rfl (by simp)
  have h3 := fill_exec (o := o) (vals l r e 0 0 0)
    (words src (loopWord (fun _ => true::unary d) r++loopWord (fun _ => [false]) (n*e)++out))
    [left] (true::unary a) rfl (by simp)
  have h4 := fill_exec (o := o) (vals l r e 0 0 0)
    (words src (loopWord (fun _ => true::unary a) l++loopWord (fun _ => true::unary d) r++
      loopWord (fun _ => [false]) (n*e)++out))
    [left,right] [false] rfl (by simp)
  simp only [updW,reduceCtorEq,if_true,if_false,value,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.map_replicate,List.sum_replicate,vals,words,Nat.add_zero,List.append_assoc] at h1 h2 h3 h4
  have he := Executes.seq h1 (Executes.seq h2 (Executes.seq h3 h4))
  simpa only [pins,pinsWork,σ,pinSuffix,value,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.map_replicate,List.sum_replicate,vals,Nat.add_zero,List.append_assoc] using he

def vertexTerms (n : ℕ) : List Reg := [left,right,left,right]++List.replicate n edges
def rowTerms (n : ℕ) : List Reg := [left,right,left,right]++List.replicate (2*(n+1)) edges

theorem value_vertex (n l r e : ℕ) : value (vals l r e 0 0 0) (vertexTerms n)=2*(l+r)+n*e := by
  simp [vertexTerms,value,vals,List.sum_replicate]; omega

theorem value_rows (n l r e : ℕ) : value (vals l r e 0 0 0) (rowTerms n)=2*((l+r)+e*(n+1)) := by
  simp [rowTerms,value,vals,List.sum_replicate]; ring

def headers (n : ℕ) : Block T := .seq (address output (rowTerms n)) (address output (vertexTerms n))
def headersWork (n l r e : ℕ) :=
  5*(2*((l+r)+e*(n+1)))+2*(4+2*(n+1))+2 + (5*(2*(l+r)+n*e)+2*(4+n)+2)

theorem headers_exec (n l r e : ℕ) (src out : Word) :
    Executes o (headers n) (σ l r e 0 0 0 src out) (headersWork n l r e)
      (σ l r e 0 0 0 src (unary (2*(l+r)+n*e)++unary (2*((l+r)+e*(n+1)))++out)) := by
  have h1 := address_exec (o := o) (vals l r e 0 0 0) (words src out) output (rowTerms n)
  have h2 := address_exec (o := o) (vals l r e 0 0 0)
    (words src (unary (2*((l+r)+e*(n+1)))++out)) output (vertexTerms n)
  simp only [value_vertex,value_rows,updW,reduceCtorEq,if_true,if_false] at h1 h2
  have he := Executes.seq h1 h2
  simpa only [headers,headersWork,σ,vertexTerms,rowTerms,List.length_append,List.length_cons,
    List.length_nil,List.length_replicate,List.append_assoc] using he

def post (n a d : ℕ) : Block T :=
  .seq (pins n a d) (.seq (load pending (List.replicate (n+1) edges))
    (.seq parse (.seq leaves (headers n))))
def postWork (n l r e a d : ℕ) (es : List (ℕ × ℕ)) :=
  pinsWork n l r e a d + (5*((n+1)*e)+2*(n+1)+1 +
    (parseWork es+(leavesWork l r+headersWork n l r e)))
def postWord (n l r e a d : ℕ) (es : List (ℕ × ℕ)) :=
  unary (2*(l+r)+n*e)++unary (2*((l+r)+e*(n+1)))++
    loopWord (leafWord l r) (l+r)++symmetricRows es++pinSuffix n l r e a d

theorem post_exec (n l r e a d : ℕ) (es : List (ℕ × ℕ)) (hlen : es.length=(n+1)*e) :
    Executes o (post n a d) (σ l r e 0 0 0 (inputRows es) []) (postWork n l r e a d es)
      (σ l r e 0 0 0 [] (postWord n l r e a d es)) := by
  have h1 := pins_exec (o := o) n l r e a d (inputRows es) []
  have h2 := load_exec (o := o) (vals l r e 0 0 0)
    (words (inputRows es) (pinSuffix n l r e a d)) pending (List.replicate (n+1) edges) (by simp)
  have h3 := parse_exec (o := o) l r e es (pinSuffix n l r e a d)
  have h4 := leaves_exec (o := o) l r e [] (symmetricRows es++pinSuffix n l r e a d)
  have h5 := headers_exec (o := o) n l r e []
    (loopWord (leafWord l r) (l+r)++symmetricRows es++pinSuffix n l r e a d)
  simp only [value,List.map_replicate,List.sum_replicate,vals,updV,reduceCtorEq,if_true,
    if_false,Nat.add_zero,List.length_replicate,smul_eq_mul] at h2
  rw [hlen] at h3
  simp only [List.append_nil] at h1
  simp only [List.append_assoc] at h4 h5
  have he := Executes.seq h1 (Executes.seq h2 (Executes.seq h3 (Executes.seq h4 h5)))
  simpa only [post,postWork,postWord,List.append_assoc] using he

end HomHardness.Blocks.PinnedPath
