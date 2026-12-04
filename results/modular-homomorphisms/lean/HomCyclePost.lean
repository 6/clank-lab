import HomPinnedPathQuery
namespace HomHardness.Blocks.CyclePost
open Function Serialize PinnedPath
open Serialize.Tape PinnedPath.Reg PinnedPath.Words
abbrev T := PinnedPath.T

def coord (a : ℕ) : List PinnedPath.Reg := List.replicate a left++List.replicate a right++[Reg.a]
theorem coord_value (l r e x a : ℕ) : value (vals l r e 0 x 0) (coord a)=a*(l+r)+x := by
  simp [coord,value,vals,List.map_append,List.sum_append,List.sum_replicate,smul_eq_mul]
  ring

theorem coord_length (a : ℕ) : (coord a).length=2*a+1 := by simp [coord]; omega

def edge (a b : ℕ) : Block T :=
  .seq (address output (coord a)) (.seq (address output (coord b))
    (.seq (address output (coord b)) (address output (coord a))))
def edgeWord (a b N x : ℕ) := pairWord (a*N+x) (b*N+x)
def edgeWork (a b N x : ℕ) := 10*(a+b)*N+20*x+8*(a+b)+16

theorem edge_exec {o : Word → Option ℕ} (l r e x a b : ℕ) (ws : PinnedPath.Words → Word) :
    Executes o (edge a b) (state (vals l r e 0 x 0) ws) (edgeWork a b (l+r) x)
      (state (vals l r e 0 x 0) (update ws output (edgeWord a b (l+r) x++ws output))) := by
  have h1 := address_exec (o := o) (vals l r e 0 x 0) ws output (coord a)
  have h2 := address_exec (o := o) (vals l r e 0 x 0)
    (update ws output (unary (a*(l+r)+x)++ws output)) output (coord b)
  have h3 := address_exec (o := o) (vals l r e 0 x 0)
    (update ws output (unary (b*(l+r)+x)++unary (a*(l+r)+x)++ws output)) output (coord b)
  have h4 := address_exec (o := o) (vals l r e 0 x 0)
    (update ws output (unary (b*(l+r)+x)++unary (b*(l+r)+x)++unary (a*(l+r)+x)++ws output)) output (coord a)
  simp only [coord_value,coord_length,
    update_self,update_idem,List.append_assoc] at h1 h2 h3 h4
  have h := Executes.seq h1 (Executes.seq h2 (Executes.seq h3 h4))
  convert h using 1
  · unfold edgeWork; ring
  · simp [edgeWord,pairWord,List.append_assoc]

def layer (a b : ℕ) : Block T :=
  .seq (load Reg.a [left,right]) (.loop (count Reg.a) (edge a b) (edge a b))
def layerWork (a b l r : ℕ) := 5*(l+r)+5+loopCost (edgeWork a b (l+r)) (l+r)
def layerWord (a b l r : ℕ) := loopWord (edgeWord a b (l+r)) (l+r)

theorem layer_exec {o : Word → Option ℕ} (a b l r e : ℕ) (ws : PinnedPath.Words → Word) :
    Executes o (layer a b) (state (vals l r e 0 0 0) ws) (layerWork a b l r)
      (state (vals l r e 0 0 0) (update ws output (layerWord a b l r++ws output))) := by
  have h1 := load_exec (o := o) (vals l r e 0 0 0) ws Reg.a [left,right] (by simp)
  have h2 := loop_exec (o := o) (vals l r e 0 0 0) output Reg.a (edge a b)
    (edgeWord a b (l+r)) (edgeWork a b (l+r)) (by
      intro k w
      have hv : update (vals l r e 0 0 0) Reg.a k=vals l r e 0 k 0 := by
        funext j; cases j <;> simp [vals]
      rw [hv]
      exact edge_exec l r e k a b w) (l+r) ws
  simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,vals,Nat.add_zero,
    List.length_cons,List.length_nil,updV,reduceCtorEq,if_true,if_false] at h1 h2
  exact Executes.seq h1 h2


def layers : List (ℕ × ℕ) → Block T
  | [] => .skip
  | z::zs => .seq (layers zs) (layer z.1 z.2)
def layersWork (l r : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | z::zs => layersWork l r zs+layerWork z.1 z.2 l r
def layersWord (l r : ℕ) (zs : List (ℕ × ℕ)) := zs.flatMap (fun z => layerWord z.1 z.2 l r)
theorem layers_exec {o : Word → Option ℕ} (l r e : ℕ) (zs : List (ℕ × ℕ)) (ws : PinnedPath.Words → Word) :
    Executes o (layers zs) (state (vals l r e 0 0 0) ws) (layersWork l r zs)
      (state (vals l r e 0 0 0) (update ws output (layersWord l r zs++ws output))) := by
  induction zs generalizing ws with
  | nil => simpa [layers,layersWord,layersWork] using Executes.skip (o := o) (state (vals l r e 0 0 0) ws)
  | cons z zs ih =>
    have h := Executes.seq (ih ws) (layer_exec z.1 z.2 l r e (update ws output (layersWord l r zs++ws output)))
    simpa [layers,layersWork,layersWord,update_idem,List.append_assoc] using h

def leafPins : List (ℕ × ℕ) → Block T
  | [] => .skip
  | z::zs => .seq (leafPins zs) (.seq (fill [right] (true::unary z.2)) (fill [left] (true::unary z.1)))
def leafPinsWord (l r : ℕ) (zs : List (ℕ × ℕ)) :=
  zs.flatMap (fun z => (List.replicate l (true::unary z.1)).flatten++(List.replicate r (true::unary z.2)).flatten)
def leafPinsWork (l r e : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | z::zs => leafPinsWork l r e zs+
      (fillWork (vals l r e 0 0 0) [right] (true::unary z.2)+fillWork (vals l r e 0 0 0) [left] (true::unary z.1))
theorem leafPins_exec {o : Word → Option ℕ} (l r e : ℕ) (zs : List (ℕ × ℕ)) (ws : PinnedPath.Words → Word) :
    Executes o (leafPins zs) (state (vals l r e 0 0 0) ws) (leafPinsWork l r e zs)
      (state (vals l r e 0 0 0) (update ws output (leafPinsWord l r zs++ws output))) := by
  induction zs generalizing ws with
  | nil => simpa [leafPins,leafPinsWord,leafPinsWork] using Executes.skip (o := o) (state (vals l r e 0 0 0) ws)
  | cons z zs ih =>
    have h1 := ih ws
    have h2 := fill_exec (o := o) (vals l r e 0 0 0) (update ws output (leafPinsWord l r zs++ws output)) [right] (true::unary z.2) rfl (by simp)
    have h3 := fill_exec (o := o) (vals l r e 0 0 0)
      (update ws output ((List.replicate r (true::unary z.2)).flatten++leafPinsWord l r zs++ws output)) [left] (true::unary z.1) rfl (by simp)
    simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,vals,Nat.add_zero,loopWord_const,
      update_self,update_idem,List.append_assoc] at h2 h3
    have h := Executes.seq h1 (Executes.seq h2 h3)
    simpa [leafPins,leafPinsWord,leafPinsWork,List.append_assoc] using h

def roots (k : ℕ) := List.replicate k left++List.replicate k right
theorem roots_value (l r e k : ℕ) : value (vals l r e 0 0 0) (roots k)=k*(l+r) := by
  simp [roots,value,vals,List.sum_replicate,smul_eq_mul]; ring

def pins (cs : List (ℕ × ℕ)) : Block T := .seq (leafPins cs) (fill (roots cs.length) [false])
def pinsWord (l r : ℕ) (cs : List (ℕ × ℕ)) := List.replicate (cs.length*(l+r)) false++leafPinsWord l r cs
def pinsWork (l r e : ℕ) (cs : List (ℕ × ℕ)) := leafPinsWork l r e cs+fillWork (vals l r e 0 0 0) (roots cs.length) [false]
theorem pins_exec {o : Word → Option ℕ} (l r e : ℕ) (cs : List (ℕ × ℕ)) (ws : PinnedPath.Words → Word) :
    Executes o (pins cs) (state (vals l r e 0 0 0) ws) (pinsWork l r e cs)
      (state (vals l r e 0 0 0) (update ws output (pinsWord l r cs++ws output))) := by
  have h1 := leafPins_exec (o := o) l r e cs ws
  have h2 := fill_exec (o := o) (vals l r e 0 0 0) (update ws output (leafPinsWord l r cs++ws output))
    (roots cs.length) [false] rfl (by simp [roots])
  simp only [roots_value,loopWord_const,List.flatten_replicate_singleton,update_self,update_idem,List.append_assoc] at h2
  simpa only [pins, pinsWork, pinsWord, List.append_assoc] using Executes.seq h1 h2

def headers (k z : ℕ) : Block T := .seq (address output (roots (2*z)++[edges,edges])) (address output (roots (2*k)))
def headersWork (k z l r e : ℕ) :=
  (5*(2*z*(l+r)+2*e)+2*(4*z+2)+2)+(5*(2*k*(l+r))+2*(4*k)+2)
def post (cs zs : List (ℕ × ℕ)) : Block T :=
  .seq (pins cs) (.seq (load pending [edges]) (.seq parse (.seq (layers zs) (headers cs.length zs.length))))
def postWork (l r e : ℕ) (cs zs es : List (ℕ × ℕ)) :=
  pinsWork l r e cs+(5*e+3+(parseWork es+(layersWork l r zs+headersWork cs.length zs.length l r e)))
def postWord (l r e : ℕ) (cs zs es : List (ℕ × ℕ)) :=
  unary (2*cs.length*(l+r))++unary (2*zs.length*(l+r)+2*e)++layersWord l r zs++symmetricRows es++pinsWord l r cs

theorem headers_exec {o : Word → Option ℕ} (k z l r e : ℕ) (ws : PinnedPath.Words → Word) :
    Executes o (headers k z) (state (vals l r e 0 0 0) ws) (headersWork k z l r e)
      (state (vals l r e 0 0 0) (update ws output
        (unary (2*k*(l+r))++unary (2*z*(l+r)+2*e)++ws output))) := by
  have h1 := address_exec (o := o) (vals l r e 0 0 0) ws output (roots (2*z)++[edges,edges])
  have h2 := address_exec (o := o) (vals l r e 0 0 0)
    (update ws output (unary (2*z*(l+r)+2*e)++ws output)) output (roots (2*k))
  have hv : value (vals l r e 0 0 0) (roots (2*z)++[edges,edges])=2*z*(l+r)+2*e := by
    simp only [value,List.map_append,List.sum_append]; change value (vals l r e 0 0 0) (roots (2*z))+_= _
    rw [roots_value]; simp [vals]; omega
  simp only [hv,roots_value,update_self,update_idem,List.append_assoc] at h1 h2
  have h := Executes.seq h1 h2
  convert h using 1
  · simp [headersWork,roots]; ring
  · simp only [List.append_assoc]

theorem post_exec {o : Word → Option ℕ} (l r e : ℕ) (cs zs es : List (ℕ × ℕ)) (he : es.length=e) :
    Executes o (post cs zs) (σ l r e 0 0 0 (inputRows es) []) (postWork l r e cs zs es)
      (σ l r e 0 0 0 [] (postWord l r e cs zs es)) := by
  have h1 := pins_exec (o := o) l r e cs (words (inputRows es) [])
  have h2 := load_exec (o := o) (vals l r e 0 0 0)
    (words (inputRows es) (pinsWord l r cs)) pending [edges] (by simp)
  have h3 := parse_exec (o := o) l r e es (pinsWord l r cs)
  have h4 := layers_exec (o := o) l r e zs (words [] (symmetricRows es++pinsWord l r cs))
  have h5 := headers_exec (o := o) cs.length zs.length l r e
    (words [] (layersWord l r zs++symmetricRows es++pinsWord l r cs))
  simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,vals,Nat.add_zero,
    List.length_cons,List.length_nil,updV,reduceCtorEq,if_true,if_false] at h2
  rw [he] at h3
  simp only [words,updW,reduceCtorEq,if_true,if_false,List.append_nil] at h1 h4 h5
  norm_num only at h2
  simp only [List.append_assoc] at h4 h5
  have h := Executes.seq h1 (Executes.seq h2 (Executes.seq h3 (Executes.seq h4 h5)))
  simpa only [post,postWork,postWord,σ,words,List.append_assoc] using h

end HomHardness.Blocks.CyclePost
