import Wiener.Uniform
import Wiener.ExtremalFork

namespace Wiener.Ends

open Wiener.Trees

def poly (u a b n : Int) : Int :=
  (u+1)*(3*n*(u+2)-5-12*(a+1)*(b+1)-12*(a+b+2)*(u+1)-10*(u+1)^2-3*(u+1))

/-- Metric changes that can be transported across any common ancestor
or any external rooted component, with the order of the whole growing tree. -/
structure MergeChange (u a b : Nat) (old new : Tree) : Prop where
  count : new.order = old.order
  rootDistances : 2*(new.transmission-old.transmission) = ((u:Int)+1)*((u:Int)+2)
  pairs : 3*(new.twiceW-old.twiceW) = poly u a b old.order

theorem local_change (X : Tree) (u a b : Nat) :
    MergeChange u a b (Tree.forked X u (b+1) (a+1)) (Tree.merged X u (b+1) (a+1)) := by
  refine ⟨Tree.merge_preserves_order ..,?_,?_⟩
  · rw [Int.mul_sub]
    simp only [Tree.merged, Tree.forked, Tree.twice_transmission_join, Tree.stem_transmission,
      Tree.stem_order, Int.natCast_add, Int.natCast_succ]
    grind
  · have gain := Tree.merge_wiener X u (b+1) (a+1)
    dsimp only at gain
    simp only [Int.natCast_succ] at gain
    unfold poly
    grind

theorem MergeChange.join_left {u a b} {old new : Tree} (hc : MergeChange u a b old new) (t : Tree) :
    MergeChange u a b (old.join t) (new.join t) := by
  obtain ⟨sizes, roots, scores⟩ := hc
  refine ⟨by simp [sizes],by simp only [Tree.transmission_join]; omega,?_⟩
  have exterior := congrArg (fun x : Int => x*t.order) roots
  dsimp only at exterior
  simp only [Tree.twiceW_join, Tree.order_join,sizes]
  unfold poly at *
  grind

theorem MergeChange.join_right {u a b} {old new : Tree} (hc : MergeChange u a b old new) (t : Tree) :
    MergeChange u a b (t.join old) (t.join new) := by
  obtain ⟨sizes, roots, scores⟩ := hc
  refine ⟨by simp [sizes],by simp only [Tree.transmission_join,sizes]; omega,?_⟩
  have exterior := congrArg (fun x : Int => x*t.order) roots
  dsimp only at exterior
  simp only [Tree.twiceW_join, Tree.order_join,sizes]
  unfold poly at *
  grind

private theorem replace_child {u a b h : Nat} {c e : End h} {xs : List (End h)}
    (mem : c ∈ xs) (hc : MergeChange u a b (toTree h c) (toTree h e)) :
    ∃ ys : List (End h), ys.length = xs.length ∧
      MergeChange u a b (plant (toTree h) xs) (plant (toTree h) ys) := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst x; exact ⟨e::xs,rfl,hc.join_right _⟩
    · obtain ⟨ys,len,gain⟩ := ih tail
      exact ⟨x::ys,by simp [len],gain.join_left _⟩

/-- Merging the two chosen branches at *any* depth constructs another end
at the same height. Its actual metric scores satisfy the ambient change
formulas; all other branches are preserved by the construction. -/
theorem HasFork.merge {u a b h : Nat} {e : End h} (f : HasFork u a b h e) :
    ∃ e' : End h, MergeChange u a b (toTree h e) (toTree h e') := by
  induction f with
  | here xs =>
    refine ⟨(arm u (u+a+b+2),xs),?_⟩
    rw [rootFork_metric]
    change MergeChange _ _ _ _ ((plant _ xs).join (toTree _ (arm u (u+a+b+2))))
    rw [arm_is_stemStar]
    have eq : u+a+b+2+1 = (b+1)+(a+1)+(u+1) := by omega
    rw [eq]
    exact local_change _ u a b
  | @down h c x xs mem child ih =>
    obtain ⟨e,chg⟩ := ih
    obtain ⟨ys,len,moved⟩ := replace_child mem chg
    cases ys with
    | nil => simp at len
    | cons y ys => exact ⟨(y,ys),moved⟩

/-- Consequence of the metric comparison in any external context in which
the represented tree is extremal. -/
theorem MergeChange.nonpositive {u a b : Nat} {T U : Tree} (chg : MergeChange u a b T U)
    (ext : U.twiceW ≤ T.twiceW) :
    let x := (a:Int)+1; let y := (b:Int)+1; let p := (u:Int)+2
    3*T.order*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1) := by
  dsimp only
  have eq := chg.pairs
  unfold poly at eq
  let v := 3*T.order*((u:Int)+2)-5-12*((a:Int)+1)*((b:Int)+1)-
    12*((a:Int)+(b:Int)+2)*((u:Int)+1)-10*((u:Int)+1)^2-3*((u:Int)+1)
  have hl : ((u:Int)+1)*v ≤ 0 := by dsimp [v]; omega
  have hv : v ≤ 0 := by
    by_cases hp : 0 < v
    · have pos := Int.mul_pos (show 0 < (u:Int)+1 by omega) hp; omega
    · omega
  dsimp [v] at hv
  grind

def extendStem : Nat → Tree → Tree
  | 0,t => t
  | g+1,t => .join .point (extendStem g t)

theorem stemHeight (g : Nat) (t : Tree) : (extendStem g t).height = (g:Int)+t.height := by
  induction g with
  | zero => simp [extendStem]
  | succ g ih =>
    have pos := Tree.height_nonneg t
    simp only [extendStem,Tree.height,ih,Int.natCast_succ]
    omega

theorem diameter_height (t : Tree) : t.diameter ≤ 2*t.height := by
  induction t with
  | point => decide
  | join l r il ir =>
    simp only [Tree.height,Tree.diameter]
    omega

theorem stemDiameter (g : Nat) (t : Tree) :
    (extendStem g t).diameter ≤ max t.diameter ((g:Int)+t.height) := by
  induction g with
  | zero => simp only [extendStem,Int.natCast_zero,Int.zero_add]; omega
  | succ g ih =>
    have pos := Tree.height_nonneg t
    change max (max 0 (extendStem g t).diameter) (0+1+(extendStem g t).height) ≤ _
    rw [stemHeight]
    omega

/-- Two ends of height `h` connected by `g+1` edges. -/
def doubleEnd (h g : Nat) (e f : End h) : Tree := (toTree h e).join (extendStem g (toTree h f))

theorem doubleEnd_diameter (h g : Nat) (e f : End h) :
    (doubleEnd h g e f).diameter = 2*(h:Int)+(g:Int)+1 := by
  have l := diameter_height (toTree h e)
  have r := diameter_height (toTree h f)
  have s := stemDiameter g (toTree h f)
  simp only [doubleEnd,Tree.diameter,stemHeight,height_toTree] at *
  omega

/-- The merge inequality in `extremal_end` follows from actual global
maximality for every fork in either distinguished left end. -/
theorem doubleEnd_merge_bound {h g u a b : Nat} {e f : End h}
    (maximal : (doubleEnd h g e f).Maximises) (fork : HasFork u a b h e) :
    let x := (a:Int)+1; let y := (b:Int)+1; let p := (u:Int)+2
    3*(doubleEnd h g e f).order*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1) := by
  obtain ⟨e',cg⟩ := fork.merge
  have whole : MergeChange u a b (doubleEnd h g e f) (doubleEnd h g e' f) := cg.join_left _
  exact whole.nonpositive (maximal _ whole.count (by rw [doubleEnd_diameter,doubleEnd_diameter]))

theorem MergeChange.extend_stem {u a b : Nat} {X Y : Tree} (c : MergeChange u a b X Y) (g : Nat) :
    MergeChange u a b (extendStem g X) (extendStem g Y) := by
  induction g with
  | zero => exact c
  | succ g ih => exact ih.join_right .point

theorem doubleEnd_merge_bound_right {h g u a b : Nat} {e f : End h}
    (maximal : (doubleEnd h g e f).Maximises) (fork : HasFork u a b h f) :
    let x := (a:Int)+1; let y := (b:Int)+1; let p := (u:Int)+2
    3*(doubleEnd h g e f).order*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1) := by
  obtain ⟨f',cg⟩ := fork.merge
  have whole : MergeChange u a b (doubleEnd h g e f) (doubleEnd h g e f') := (cg.extend_stem g).join_right _
  exact whole.nonpositive (maximal _ whole.count (by rw [doubleEnd_diameter,doubleEnd_diameter]))

end Wiener.Ends
