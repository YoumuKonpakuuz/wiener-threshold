import Wiener.EndCheckUnique
import Wiener.FiniteDP

namespace Wiener.EndBounds
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Paper Wiener.EndCheck
open Wiener.FiniteDP (score)

inductive Tag where
  | arm | split | other
  deriving DecidableEq, Repr

def multipleTag (h i j : Nat) (rest : Tag) : Tag :=
  if h=0 then .arm else if h=1 ∧ rest=.arm ∧ i≤j+1 ∧ j≤i+1 then .split else .other

def forestTag (h : Nat) (child : End h → Tag) (x : End h) : List (End h) → Tag
  | [] => if h=0 then .arm else child x
  | y::ys => multipleTag h (size (h+1) (y,ys)-(h+2)) (size h x-(h+1)) (forestTag h child y ys)

def tag : (h : Nat) → End h → Tag
  | 0, _ => .arm
  | h+1, (x,xs) => forestTag h (tag h) x xs

private theorem units_rep (xs : List Unit) : xs=List.replicate xs.length () := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [List.replicate_succ,←ih]

theorem tag_arm (h : Nat) (e : End (h+1)) (he : tag (h+1) e = .arm) :
    e=arm h (size (h+1) e-(h+2)) := by
  induction h with
  | zero =>
    obtain ⟨x,xs⟩ := e
    have sh : (x,xs) = arm 0 xs.length := by cases x; exact Prod.ext rfl (units_rep xs)
    rw [sh,arm_size]
    congr 1
    omega
  | succ h ih =>
    obtain ⟨x,xs⟩ := e
    cases xs with
    | cons y ys => simp [tag,forestTag,multipleTag] at he; split at he <;> contradiction
    | nil =>
      have l := ih x (by simpa [tag,forestTag] using he)
      have diff : size (h+2) (x,[]) - (h+1+2) = size (h+1) x - (h+2) := by
        simp [size]; omega
      rw [diff]; exact congrArg (fun z => (z,[])) l

theorem tag_split (h : Nat) (e : End h) (he : tag h e = .split) :
    ∃ a b, ExactFork 0 a b h e ∧ a≤b+1 ∧ b≤a+1 := by
  induction h with
  | zero => contradiction
  | succ h ih =>
    obtain ⟨x,xs⟩ := e
    cases xs with
    | nil =>
      cases h with
      | zero => contradiction
      | succ h =>
        obtain ⟨a,b,hf,ha,hb⟩ := ih x (by simpa [tag,forestTag] using he)
        exact ⟨a,b,.up hf,ha,hb⟩
    | cons y ys =>
      simp only [tag,forestTag,multipleTag] at he
      split at he
      · contradiction
      · split at he
        next hit =>
          obtain ⟨rfl,hr,ha,hb⟩ := hit
          let a := size 1 x-2
          let b := size 2 (y,ys)-3
          have ex : x=arm 0 a := tag_arm 0 x (by
            obtain ⟨v,vs⟩ := x; cases vs <;> rfl)
          have ey : (y,ys)=arm 1 b := tag_arm 1 (y,ys) hr
          have yy : y=arm 0 b := congrArg Prod.fst ey
          have rest : ys=[] := congrArg Prod.snd ey
          exact ⟨a,b,by rw [ex,yy,rest]; exact .here,hb,ha⟩
        · contradiction

abbrev Bounds := Nat → Nat → Tag → Option Int

def edgeValue (N : Int) (s : Nat) : Int := 2*(s:Int)*(N-(s:Int))

def atLeast (a : Option Int) (z : Int) : Bool :=
  match a with | none => false | some x => decide (z ≤ x)

private theorem atLeast_sound {a : Option Int} {z : Int} (h : atLeast a z = true) :
    ∃ v, a=some v ∧ z≤v := by
  cases a with
  | none => simp [atLeast] at h
  | some v => exact ⟨v,rfl,by simpa [atLeast] using h⟩

def unary (N : Int) (b : Bounds) (h r : Nat) (f : Tag) : Bool :=
  match b h r f with
  | none => true
  | some a => atLeast (b (h+1) r (if h=0 then .arm else f)) (a+edgeValue N (h+1+r))

def multi (N : Int) (b : Bounds) (h i j : Nat) (f g : Tag) : Bool :=
  match b (h+1) i f, b h j g with
  | some a,some c => atLeast (b (h+1) (i+(h+1+j)) (multipleTag h i j f)) (a+c+edgeValue N (h+1+j))
  | _,_ => true

private theorem unary_tag (h : Nat) (e : End h) :
    tag (h+1) (e,[]) = (if h=0 then .arm else tag h e) := rfl

private theorem multi_tag (h : Nat) (x y : End h) (ys : List (End h)) :
    tag (h+1) (x,y::ys) =
      multipleTag h (size (h+1) (y,ys)-(h+2)) (size h x-(h+1)) (tag (h+1) (y,ys)) := rfl

structure Good (N : Int) (b : Bounds) (H R : Nat) : Prop where
  leaf : atLeast (b 0 0 .arm) 0 = true
  one : ∀ h r f, h < H → r ≤ R → unary N b h r f = true
  more : ∀ h i j f g, h < H → i+(h+1+j) ≤ R → multi N b h i j f g = true

private theorem score_join (N : Int) (a t : Tree) :
    score N (a.join t) = score N a + score N t + 2*t.order*(N-t.order) := by
  have e := congrArg Wiener.FiniteDP.Cell.value (Wiener.FiniteDP.join_profile N a t)
  exact e

private theorem score_point (N : Int) : score N .point = 0 := by simp [score]

/-- A checked table bounds the metric score of *every* ordered uniform end.
The proof follows the first child and the remaining siblings, so no bound on
vertex degree or number of possible rooted shapes is assumed. -/
theorem all_ends {N : Int} {b : Bounds} {H R : Nat} (good : Good N b H R)
    (h : Nat) (e : End h) (hh : h ≤ H) (rr : size h e-(h+1) ≤ R) :
    ∃ v, b h (size h e-(h+1)) (tag h e)=some v ∧ score N (toTree h e) ≤ v := by
  induction h with
  | zero =>
    cases e
    simpa [size,tag,toTree,score_point] using atLeast_sound good.leaf
  | succ h ih =>
    obtain ⟨x,xs⟩ := e
    induction xs generalizing x with
    | nil =>
      let j := size h x-(h+1)
      have px := path_fits h x
      have sj : size h x = h+1+j := by dsimp [j]; omega
      have ed : size (h+1) (x,[]) - (h+1+1) = j := by simp [size]; omega
      have jr : j≤R := ed ▸ rr
      obtain ⟨cv,hc,bc⟩ := ih x (by omega) jr
      change b h j _=some cv at hc
      have f := good.one h j (tag h x) (by omega) jr
      rw [unary,hc] at f
      obtain ⟨v,hv,bv⟩ := atLeast_sound f
      refine ⟨v,by rw [ed,unary_tag,hv],?_⟩
      change score N (.join .point (toTree h x)) ≤ v
      rw [score_join,score_point,order_toTree,sj]
      unfold edgeValue at bv
      omega
    | cons y ys prior =>
      let i := size (h+1) (y,ys)-(h+1+1)
      let j := size h x-(h+1)
      have p1 := path_fits (h+1) (y,ys)
      have p2 := path_fits h x
      have sj : size h x = h+1+j := by dsimp [j]; omega
      have si : size (h+1) (y,ys) = h+1+1+i := by dsimp [i]; omega
      have ed : size (h+1) (x,y::ys) - (h+1+1) = i+(h+1+j) := by
        simp only [size,List.map_cons,List.sum_cons] at si ⊢
        omega
      have room : i+(h+1+j) ≤ R := ed ▸ rr
      obtain ⟨a,ha,ba⟩ := prior y (by change i≤R; omega)
      obtain ⟨c,hc,bc⟩ := ih x (by omega) (by change j≤R; omega)
      change b (h+1) i _=some a at ha
      change b h j _=some c at hc
      have f := good.more h i j (tag (h+1) (y,ys)) (tag h x) (by omega) room
      simp only [multi,ha,hc] at f
      obtain ⟨v,hv,bv⟩ := atLeast_sound f
      refine ⟨v,by rw [ed,multi_tag,hv],?_⟩
      change score N ((toTree (h+1) (y,ys)).join (toTree h x)) ≤ v
      rw [score_join,order_toTree,sj]
      unfold edgeValue at bv
      omega

def tags : List Tag := [.arm,.split,.other]

private theorem tag_mem (x : Tag) : x ∈ tags := by cases x <;> simp [tags]

def validLevel (N : Int) (b : Bounds) (R h : Nat) : Bool :=
  (List.range (R+1)).all (fun r => tags.all (fun f => unary N b h r f)) &&
  (List.range (R-h)).all (fun i =>
    (List.range (R-h-i)).all (fun j =>
      tags.all (fun f => tags.all (fun g => multi N b h i j f g))))

theorem good_of_levels {N : Int} {b : Bounds} {H R : Nat}
    (leaf : atLeast (b 0 0 .arm) 0 = true)
    (levels : ∀ h, h<H → validLevel N b R h = true) : Good N b H R := by
  refine ⟨leaf,?_,?_⟩
  · intro h r f hh rr
    have q := (Bool.and_eq_true_iff.mp (levels h hh)).1
    exact List.all_eq_true.mp (List.all_eq_true.mp q r (List.mem_range.mpr (by omega))) f (tag_mem f)
  · intro h i j f g hh rr
    have q := (Bool.and_eq_true_iff.mp (levels h hh)).2
    have a := List.all_eq_true.mp (List.all_eq_true.mp q i (List.mem_range.mpr (by omega)))
      j (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp (List.all_eq_true.mp a f (tag_mem f)) g (tag_mem g)

def allow (boundary : Bool) (r i j : Nat) (f g : Tag) : Bool :=
  (((i==r/2) && (j==r-r/2)) || ((j==r/2) && (i==r-r/2))) &&
  (f==.arm || (boundary && f==.split && i==r-r/2)) &&
  (g==.arm || (boundary && g==.split && j==r-r/2))

def proposed (bound : Bounds) (h j r : Nat) (boundary : Bool) (w : Int) : Bool :=
  (List.range (r+1)).all fun a => tags.all fun f => tags.all fun g =>
    let c := r-a
    if allow boundary r a c f g then true else
    match bound (h+1) a f, bound (j+1) c g with
    | some v,some z => decide (v+z+2*((h+2+a:Nat):Int)*((j+2+c:Nat):Int)<w)
    | _,_ => true

private theorem pair_formula (N : Int) (l r : Tree) (h : l.order+r.order=N) :
    (l.join r).twiceW = score N l + score N r + 2*l.order*r.order := by
  rw [twiceW_join,←h]
  simp only [score]
  grind

theorem contenders {h j r : Nat} {boundary : Bool} {b : Bounds} {H : Nat}
    (good : Good ((h+j+r+4:Nat):Int) b H r) (hh : h+1≤H) (hj : j+1≤H)
    (cert : proposed b h j r boundary (armScore h j r) = true)
    (e : End (h+1)) (f : End (j+1)) (sz : size (h+1) e + size (j+1) f = h+j+r+4)
    (comp : armScore h j r ≤ pairScore (h+1) (j+1) e f) :
    allow boundary r (size (h+1) e-(h+2)) (size (j+1) f-(j+2))
       (tag (h+1) e) (tag (j+1) f)=true := by
  let a := size (h+1) e-(h+2)
  let c := size (j+1) f-(j+2)
  have v1 := path_fits (h+1) e
  have v2 := path_fits (j+1) f
  have s1 : size (h+1) e = h+2+a := by dsimp [a]; omega
  have s2 : size (j+1) f = j+2+c := by dsimp [c]; omega
  have sum : a+c=r := by omega
  have ⟨u,hu,bu⟩ := all_ends good _ e hh (by change a≤r; omega)
  have ⟨v,hv,bv⟩ := all_ends good _ f hj (by change c≤r; omega)
  change b (h+1) a _=some u at hu
  change b (j+1) c _=some v at hv
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert a
      (List.mem_range.mpr (by omega))) (tag (h+1) e) (tag_mem _)) (tag (j+1) f) (tag_mem _)
  dsimp only at q
  rw [show r-a=c by omega] at q
  change allow boundary r a c _ _=true
  by_cases hit : allow boundary r a c (tag (h+1) e) (tag (j+1) f) = true
  · exact hit
  · simp only [if_neg hit,hu,hv,decide_eq_true_eq] at q
    rw [pairScore_eq,pair_formula ((h+j+r+4:Nat):Int) _ _ (by simp only [order_toTree,←Int.natCast_add,sz])] at comp
    rw [order_toTree,order_toTree,s1,s2] at comp
    omega

def Certified (h j r : Nat) (boundary : Bool) : Prop :=
  ∀ e : End (h+1), ∀ f : End (j+1), size (h+1) e + size (j+1) f = h+j+r+4 →
    armScore h j r ≤ pairScore (h+1) (j+1) e f →
    allow boundary r (size (h+1) e-(h+2)) (size (j+1) f-(j+2))
      (tag (h+1) e) (tag (j+1) f) = true

theorem unique_from_tagged (h j r : Nat) (hj : h≤j+1) (jh : j≤h+1)
    (hc : Certified h j r false) :
    (balancedTree (r+1) (h+j+3)).UniquelyMaximises := by
  apply unique_of_simple_ends _ _ (by omega) (by omega)
  intro t ot dt opt
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends t (h+1) (j+1) (by omega) (by omega)
    (by omega) opt
  have sh := iso.order_eq
  rw [order_join,order_toTree,order_toTree] at sh
  have sizes : size (h+1) e + size (j+1) f = h+j+r+4 := by omega
  let ref := (toTree (h+1) (arm h (r/2))).join (toTree (j+1) (arm j (r-r/2)))
  let refIso := joinArms h j (r/2) (r-r/2)
  have o := refIso.order_eq
  rw [doubleBroom_order] at o
  have d := refIso.diameter_eq
  rw [doubleBroom_diameter _ _ _ (by omega) (by omega)] at d
  have ro : ref.order=t.order := by dsimp only [ref]; omega
  have rd : ref.diameter=t.diameter := by dsimp only [ref]; omega
  have cmp := opt ref ro rd
  rw [iso.twiceW_eq] at cmp
  have score : armScore h j r ≤ pairScore (h+1) (j+1) e f := by
    simpa only [armScore,pairScore_eq] using cmp
  have allowed := hc e f sizes score
  simp [allow] at allowed
  obtain ⟨⟨orientation,ae⟩,af⟩ := allowed
  have ee := tag_arm _ e ae
  have ff := tag_arm _ f af
  rcases orientation with ⟨a,b⟩ | ⟨b,a⟩
  · rw [a] at ee; rw [b] at ff; rw [ee,ff] at iso
    exact ⟨h+j,r/2,r-r/2,⟨iso.trans (joinArms ..)⟩⟩
  · rw [a] at ee; rw [b] at ff; rw [ee,ff] at iso
    exact ⟨h+j,r-r/2,r/2,⟨iso.trans (joinArms ..)⟩⟩


/-- Zero is the missing-state sentinel. All nonzero entries encode a
nonnegative upper bound plus one. Tables are plain certificate data. -/
def lookup (xs : List (List (Nat × Nat × Nat))) : Bounds := fun h i f =>
  let row := xs.getD h []
  let z := row.getD i (0,0,0)
  let k := match f with | .arm => z.1 | .split => z.2.1 | .other => z.2.2
  if k=0 then none else some ((k-1 : Nat):Int)

end Wiener.EndBounds
