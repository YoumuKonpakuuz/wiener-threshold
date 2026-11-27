import Wiener.Centre

/-! Exhaustive search over ordered equal-leaf-depth ends with a *fixed number*
of excess vertices. The search includes any ordering of siblings. -/
namespace Wiener.EndCheck
open Wiener.Trees
open Wiener.Trees.Tree
open Wiener.Ends

private def tails {α : Type} (get : Nat → List α) (minimum : Nat) :
    Nat → Nat → List (List α)
  | 0, t => if t = 0 then [[]] else []
  | f+1, t =>
    if t=0 then [[]] else
      (List.range (t+1)).flatMap fun e =>
        if minimum+e≤t then (get e).flatMap fun x =>
          (tails get minimum f (t-minimum-e)).map (fun xs => x::xs)
        else []

private theorem tails_cover {α : Type} (cost : α → Nat) (m : Nat) (hm : 0 < m)
    (get : Nat → List α) (pos : ∀ x, m ≤ cost x) (getall : ∀ x, x ∈ get (cost x - m))
    (fuel : Nat) (xs : List α) (can : xs.length ≤ fuel) :
    xs ∈ tails get m fuel (xs.map cost).sum := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs; simp [tails]
  | succ f ih =>
    cases xs with
    | nil => simp [tails]
    | cons x xs =>
      let e := cost x - m
      have hx := pos x
      have count : (cost x + (xs.map cost).sum) ≠ 0 := by omega
      have ei : e < cost x + (xs.map cost).sum + 1 := by dsimp [e]; omega
      have fits : m+e ≤ cost x + (xs.map cost).sum := by dsimp [e]; omega
      have rem : cost x + (xs.map cost).sum - m - e = (xs.map cost).sum := by dsimp [e]; omega
      simp only [List.map_cons,List.sum_cons,tails,if_neg count,List.mem_flatMap,List.mem_range]
      refine ⟨e,ei,?_⟩
      simp only [if_pos fits,List.mem_flatMap,List.mem_map,rem]
      exact ⟨x,getall x,xs,ih xs (by simp at can; omega),rfl⟩

def ends : (h : Nat) → Nat → List (End h)
  | 0, e => if e=0 then [()] else []
  | h+1, e =>
    (List.range (e+1)).flatMap fun a => (ends h a).flatMap fun x =>
      (tails (ends h) (h+1) (e-a) (e-a)).map fun xs => (x,xs)

private theorem length_cost_le {α : Type} (f : α → Nat) (hf : ∀ x, 0 < f x)
    (xs : List α) : xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => have hp := hf x; simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

theorem ends_cover (h : Nat) (x : End h) : x ∈ ends h (size h x - (h+1)) := by
  induction h with
  | zero => cases x; simp [ends,size]
  | succ h ih =>
    obtain ⟨x,xs⟩ := x
    let a := size h x - (h+1)
    let t := (xs.map (size h)).sum
    have hp := path_fits h x
    have calcE : size (h+1) (x,xs) - (h+1+1) = a+t := by
      change 1+size h x+(xs.map _).sum-_=_
      dsimp [a,t]; omega
    rw [calcE]
    simp only [ends, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨a,by omega,x,ih x,xs,?_,rfl⟩
    have sub : a+t-a=t := by omega
    rw [sub]
    exact tails_cover (size h) (h+1) (by omega) (ends h) (path_fits h) ih t xs
      (length_cost_le _ (size_pos h) xs)

private def endDecEq : (h : Nat) → DecidableEq (End h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h+1 => letI : DecidableEq (End h) := endDecEq h
           inferInstanceAs (DecidableEq (End h × List (End h)))

def isArm (h a : Nat) (e : End (h+1)) : Bool := @decide (e=arm h a) (endDecEq _ _ _)

theorem isArm_iff (h a : Nat) (e : End (h+1)) : isArm h a e = true ↔ e=arm h a := by
  unfold isArm
  exact @decide_eq_true_iff _ (endDecEq _ _ _)

structure Stats where
  order : Int
  tx : Int
  w2 : Int
  deriving Repr

def attach (a b : Stats) : Stats :=
  ⟨a.order+b.order, a.tx+b.tx+b.order,
   a.w2+b.w2+2*(a.tx*b.order+b.tx*a.order+a.order*b.order)⟩

def stats : Tree → Stats
  | .point => ⟨1,0,0⟩
  | .join a b => attach (stats a) (stats b)

theorem stats_eq (t : Tree) : stats t = ⟨t.order,t.transmission,t.twiceW⟩ := by
  induction t with
  | point => rfl
  | join a b ia ib => simp only [stats,ia,ib,attach,order_join,transmission_join,twiceW_join]

def pairScore (h j : Nat) (e : End h) (f : End j) : Int :=
  (attach (stats (toTree h e)) (stats (toTree j f))).w2

theorem pairScore_eq (h j : Nat) (e : End h) (f : End j) :
    pairScore h j e f = ((toTree h e).join (toTree j f)).twiceW := by
  exact congrArg Stats.w2 (stats_eq ((toTree h e).join (toTree j f)))

def armScore (h j r : Nat) : Int :=
  pairScore (h+1) (j+1) (arm h (r/2)) (arm j (r-r/2))

def eligible (h j r : Nat) (e : End (h+1)) (f : End (j+1)) : Bool :=
  (isArm h (r/2) e && isArm j (r-r/2) f) ||
  (isArm h (r-r/2) e && isArm j (r/2) f)

def acceptedPair (h j r : Nat) (e : End (h+1)) (f : End (j+1)) : Bool :=
  eligible h j r e f || decide (pairScore (h+1) (j+1) e f < armScore h j r)

/-- True if all pairs outside the two orientations of the balanced simple
arms lose strictly to the displayed orientation. -/
def uniqueCheck (h j r : Nat) : Bool :=
  (List.range (r+1)).all fun a =>
    (ends (h+1) a).all fun e =>
      (ends (j+1) (r-a)).all fun f => acceptedPair h j r e f

theorem uniqueCheck_sound {h j r : Nat} (hc : uniqueCheck h j r = true)
    (e : End (h+1)) (f : End (j+1)) (hs : size (h+1) e + size (j+1) f = h+j+r+4)
    (contender : armScore h j r ≤ pairScore (h+1) (j+1) e f) :
    (e=arm h (r/2) ∧ f=arm j (r-r/2)) ∨ (e=arm h (r-r/2) ∧ f=arm j (r/2)) := by
  let a := size (h+1) e - (h+1+1)
  have hp := path_fits (h+1) e
  have hq := path_fits (j+1) f
  have ha : a < r+1 := by dsimp [a]; omega
  have ef : f ∈ ends (j+1) (r-a) := by
    have eq : r-a = size (j+1) f-(j+1+1) := by dsimp [a]; omega
    rw [eq]; exact ends_cover _ _
  have ce := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc a (List.mem_range.mpr ha)) e (ends_cover _ _)) f ef
  simpa [acceptedPair,eligible,isArm_iff,Int.not_lt.mpr contender] using ce

end Wiener.EndCheck
