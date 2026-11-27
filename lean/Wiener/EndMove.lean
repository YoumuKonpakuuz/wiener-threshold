import Wiener.EndMerge

namespace Wiener.Ends
open Wiener.Trees

/-- Deleting a designated leaf at height `h` decreases the root transmission
by `h`. Its own transmission in the old tree differs from the root's by `z`. -/
structure DropLeaf (h z : Int) (old new : Tree) : Prop where
  count : new.order = old.order-1
  roots : new.transmission = old.transmission-h
  pairs : old.twiceW-new.twiceW = 2*(old.transmission+z)

private theorem DropLeaf.reindex {h z j k : Int} {t v : Tree} (c : DropLeaf h z t v)
    (hej : h=j) (hek : z=k) : DropLeaf j k t v := by simpa [hej,hek] using c

theorem DropLeaf.join_left {h z : Int} {old new : Tree} (c : DropLeaf h z old new) (X : Tree) :
    DropLeaf h (z+h*X.order) (old.join X) (new.join X) := by
  obtain ⟨co,rt,pa⟩ := c
  constructor <;> simp only [Tree.order_join,Tree.transmission_join,Tree.twiceW_join,co,rt] <;> grind

theorem DropLeaf.join_right {h z : Int} {old new : Tree} (c : DropLeaf h z old new) (X : Tree) :
    DropLeaf (h+1) (z+(h+1)*X.order-old.order) (X.join old) (X.join new) := by
  obtain ⟨co,rt,pa⟩ := c
  constructor <;> simp only [Tree.order_join,Tree.transmission_join,Tree.twiceW_join,co,rt] <;> grind

theorem arm_drop (u a : Nat) : DropLeaf ((u:Int)+1) ((1-(u:Int))*(a:Int))
    (Tree.stemStar u (a+1)) (Tree.stemStar u a) := by
  induction u with
  | zero => constructor <;> simp [Tree.stemStar] <;> grind
  | succ u ih =>
    have c := ih.join_right .point
    simp only [Tree.order_point,Tree.stem_order,Int.natCast_succ] at *
    change DropLeaf _ _ (Tree.point.join _) (Tree.point.join _)
    exact c.reindex (by grind) (by grind)

private theorem plant_count (h : Nat) (xs : List (End h)) :
    (plant (toTree h) xs).order = 1+((xs.map (size h)).sum : Nat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [plant,Tree.order_join,order_toTree,List.map_cons,List.sum_cons,
                                Int.natCast_add,ih]; omega

private theorem drop_child {h : Nat} {z : Int} {c : End h} {new : Tree} {xs : List (End h)}
    (mem : c ∈ xs) (change : DropLeaf (h:Int) z (toTree h c) new)
    (same : new.height = (toTree h c).height) :
    let old := plant (toTree h) xs
    ∃ out, out.height = old.height ∧
      DropLeaf ((h:Int)+1) (z+((h:Int)+1)*(old.order-(toTree h c).order)-(toTree h c).order) old out := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    dsimp only
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      have done := change.join_right (plant (toTree h) xs)
      refine ⟨(plant (toTree h) xs).join new,by simp only [plant,Tree.height,same],?_⟩
      simp only [plant,Tree.order_join]
      exact done.reindex (by grind) (by grind)
    · obtain ⟨small,ht,step⟩ := ih tail
      have done := step.join_left (toTree h x)
      refine ⟨small.join (toTree h x),by simp only [plant,Tree.height,ht],?_⟩
      simp only [plant,Tree.order_join]
      exact done.reindex (by grind) (by grind)

/-- The designated leaf in a projected fork can be deleted without losing
the original height, since the second arm still contains an equally deep leaf.
Its transmission is determined by the sum of all attachment positions. -/
theorem Projection.drop {u a b h : Nat} {e : End h} {is : List Nat} (hp : Projection u a b h e is) :
    ∃ new, new.height = (toTree h e).height ∧
      DropLeaf (h:Int) (2*(is.sum : Int)-(h:Int)*(is.length : Int)) (toTree h e) new := by
  induction hp with
  | here xs =>
    let B := (plant (toTree (u+1)) xs).join (Tree.stemStar u (b+1))
    let C := Tree.stemStar u a
    have chg := (arm_drop u a).join_right B
    have bht := Tree.stem_height u (b+1) (by omega)
    have aht := Tree.stem_height u (a+1) (by omega)
    have cht : C.height ≤ (u:Int)+1 := by
      cases a with
      | zero => have hc := Tree.height_order (Tree.stemStar u 0); simp [C] at *; omega
      | succ a => exact Int.le_of_eq (Tree.stem_height u _ (by omega))
    refine ⟨B.join C,?_,?_⟩
    · rw [rootFork_metric]
      simp only [Tree.forked,Tree.height,B,bht,aht]
      omega
    · rw [rootFork_metric]
      simp only [List.sum_append_nat,List.sum_replicate_nat,List.length_append,List.length_replicate,
        Int.natCast_add,Int.natCast_succ,Int.natCast_mul]
      simp only [B,Tree.order_join,plant_count,Tree.stem_order,Int.natCast_succ] at chg
      change DropLeaf _ _ (B.join _) (B.join C)
      exact chg.reindex (by grind) (by grind)
  | @down h c x xs is mem child ih =>
    obtain ⟨new,same,drop⟩ := ih
    obtain ⟨out,ht,changed⟩ := drop_child mem drop same
    refine ⟨out,ht,?_⟩
    obtain ⟨hlen,_,_⟩ := child.properties
    have sz := path_fits h c
    have cc : size h c+1 ≤ size (h+1) (x,xs) := child_size_le_parent mem
    have zc : ((size (h+1) (x,xs) - (1+size h c) : Nat) : Int) =
      (size (h+1) (x,xs) : Int) - (1+(size h c : Int)) := by omega
    change DropLeaf _ _ (toTree (h+1) (x,xs)) out at changed ⊢
    change DropLeaf _ (_ + _ * ((toTree (h+1) (x,xs)).order - _) - _) _ _ at changed
    simp only [order_toTree] at changed
    simp only [List.sum_append_nat,List.sum_replicate_nat,List.length_append,List.length_replicate,
      Int.natCast_add,Int.natCast_succ,Int.natCast_mul,zc]
    exact changed.reindex (by grind) (by grind)

theorem extendOrder (g : Nat) (X : Tree) : (extendStem g X).order = (g:Int)+X.order := by
  induction g with
  | zero => simp [extendStem]
  | succ g ih => simp only [extendStem,Tree.order_join,Tree.order_point,ih,Int.natCast_succ]; omega

theorem DropLeaf.extend {h z : Int} {X Y : Tree} (cg : DropLeaf h z X Y) (g : Nat) :
    DropLeaf (h+(g:Int)) (z+(g:Int)*(h+1-X.order)) (extendStem g X) (extendStem g Y) := by
  induction g with
  | zero => simpa [extendStem] using cg
  | succ g ih =>
    have c := ih.join_right .point
    simp only [Tree.order_point,extendOrder] at c
    exact c.reindex (by omega) (by simp only [Int.natCast_succ]; grind)

theorem transfer_gain {h z w : Int} {X X' Y Y' : Tree} (left : DropLeaf h z X X')
    (right : DropLeaf h w Y' Y) (g : Nat) :
    (X'.join (extendStem g Y')).twiceW - (X.join (extendStem g Y)).twiceW =
      2*(w-z+(h+(g:Int)+1)*(X.order-Y.order-1)) := by
  have l := left.join_left (extendStem g Y)
  have r := (right.extend g).join_right X'
  have lp := l.pairs; have rp := r.pairs
  have lt := l.roots; have rt := r.roots
  have lo := left.count; have ro := right.count
  simp only [extendOrder] at lp rp
  have yr : Y'.order = Y.order+1 := by omega
  rw [yr,lo] at rp
  grind

private theorem twoHeight (g : Nat) (X Y : Tree) (h : Int) (hx : X.height=h) (hy : Y.height=h) :
    (X.join (extendStem g Y)).diameter = 2*h+(g:Int)+1 := by
  have hl := diameter_height X; have hr := diameter_height Y
  have hs := stemDiameter g Y
  have hn := Tree.height_nonneg X
  simp only [Tree.diameter,stemHeight,hx,hy] at *
  omega

private theorem sumShift (xs : List Nat) :
    (xs.map (fun (i:Nat) => (i:Int)-1)).sum = (xs.sum:Int)-(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_succ,ih]; omega

/-- For a projected left fork and a simple opposite end, global extremality
implies the exact cross-end move inequality used by the classification. -/
theorem doubleEnd_move_bound {j g u a b B : Nat} {e : End (j+1)} {is : List Nat}
    (maximal : (doubleEnd (j+1) g e (arm j B)).Maximises) (pr : Projection u a b (j+1) e is) :
    let T := doubleEnd (j+1) g e (arm j B); let A := (is.length : Int)
    (A-(B:Int)-1)*(T.diameter-2) - 2*(is.map (fun (i:Nat) => (i:Int)-1)).sum ≤ 0 := by
  dsimp only
  obtain ⟨X',ht,del⟩ := pr.drop
  let X := toTree (j+1) e
  let Y := Tree.stemStar j (B+1)
  let Y' := Tree.stemStar j (B+2)
  have c2 : DropLeaf ((j:Int)+1) ((1-(j:Int))*((B:Int)+1)) Y' Y := by
    simpa only [Int.natCast_succ] using arm_drop j (B+1)
  have gain := transfer_gain del c2 g
  have sizes := del.count; have ys := c2.count
  have hx : X.height=(j:Int)+1 := height_toTree _ _
  have hx' : X'.height=(j:Int)+1 := ht.trans hx
  have hy : Y.height=(j:Int)+1 := Tree.stem_height _ _ (by omega)
  have hy' : Y'.height=(j:Int)+1 := Tree.stem_height _ _ (by omega)
  have base : doubleEnd (j+1) g e (arm j B) = X.join (extendStem g Y) := by
    unfold doubleEnd X Y; rw [arm_is_stemStar]
  rw [base] at maximal ⊢
  have orderEq : (X'.join (extendStem g Y')).order = (X.join (extendStem g Y)).order := by
    simp only [Tree.order_join,extendOrder]; change X'.order = X.order-1 at sizes; omega
  have hmax := maximal _ orderEq (by rw [twoHeight g _ _ _ hx' hy',twoHeight g _ _ _ hx hy])
  have props := pr.properties
  have xc : X.order = (is.length : Int)+((j:Int)+1)+1 := by
    simp only [X,order_toTree]; omega
  have yc : Y.order = (B:Int)+((j:Int)+1)+1 := by simp [Y]; omega
  change (X'.join (extendStem g Y')).twiceW - (X.join (extendStem g Y)).twiceW = _ at gain

  rw [twoHeight g _ _ _ hx hy, sumShift]
  change X.order = _ at xc
  change _ = 2*(_ - _ + _ * (X.order-Y.order-1)) at gain
  rw [xc,yc] at gain
  simp only [Int.natCast_succ] at gain
  grind

private theorem stem_add_root (g : Nat) (X : Tree) : extendStem g (.join .point X) = extendStem (g+1) X := by
  induction g with
  | zero => rfl
  | succ g ih => exact congrArg (Tree.join .point) ih

private theorem exchangeStem (g : Nat) (X Y : Tree) :
    (X.join (extendStem g Y)).twiceW = (Y.join (extendStem g X)).twiceW := by
  induction g generalizing X Y with
  | zero => simp only [extendStem,Tree.twiceW_join]; grind
  | succ g ih =>
    change (X.join (.join .point (extendStem g Y))).twiceW = _
    have step : (X.join (.join .point (extendStem g Y))).twiceW =
      ((Tree.point.join X).join (extendStem g Y)).twiceW := by
      simp only [Tree.twiceW_join,Tree.transmission_join,Tree.order_join,Tree.order_point,
        Tree.transmission_point,Tree.twiceW_point]; grind
    rw [step,ih,stem_add_root]

theorem doubleEnd_flip {h g : Nat} {e f : End h} (maximal : (doubleEnd h g e f).Maximises) :
    (doubleEnd h g f e).Maximises := by
  intro U ho hd
  have eqo : (doubleEnd h g f e).order = (doubleEnd h g e f).order := by
    simp only [doubleEnd,Tree.order_join,extendOrder]; omega
  have eqd : (doubleEnd h g f e).diameter = (doubleEnd h g e f).diameter := by
    rw [doubleEnd_diameter,doubleEnd_diameter]
  have bound := maximal U (ho.trans eqo) (hd.trans eqd)
  have eqw : (doubleEnd h g e f).twiceW = (doubleEnd h g f e).twiceW := exchangeStem g _ _
  omega

/-- Shape of a single end whenever the *whole* canonical two-end tree
maximises globally. The only conditions are on the numerical parameters.
Both competing-tree inequalities are derived for all actual forks. -/
theorem doubleEnd_classify {h g : Nat} (e f : End (h+1)) (m r : Int)
    (maximal : (doubleEnd (h+1) g e f).Maximises) (hm : 12 ≤ m)
    (hn : Wiener.Fork.boundary m ≤ (doubleEnd (h+1) g e f).order)
    (hr : r ≤ 2*m) (budget : (size (h+1) e : Int)+(size (h+1) f : Int)-2*((h:Int)+2) = r)
    (hd : 2*r < (doubleEnd (h+1) g e f).diameter - 2) :
    (∃ l, e = arm h l) ∨ ((doubleEnd (h+1) g e f).order = Wiener.Fork.boundary m ∧
      (size (h+1) e : Int) - ((h:Int)+2) = m ∧
      ∃ a b, ExactFork 0 a b (h+1) e ∧ (a:Int)+b+2 = m ∧ a ≤ b+1 ∧ b ≤ a+1) := by
  let T := doubleEnd (h+1) g e f
  let A := (size (h+1) e : Int) - ((h:Int)+2)
  let B := (size (h+1) f : Int) - ((h:Int)+2)
  have pa := path_fits (h+1) e; have pb := path_fits (h+1) f
  have ha : 0 ≤ A := by dsimp [A]; omega
  have hb : 0 ≤ B := by dsimp [B]; omega
  have alloc : A+B=r := by dsimp [A,B]; omega
  apply extremal_end h e m T.order r T.diameter A hm hn hr rfl (by omega) hd
  · intro u a b fork
    exact doubleEnd_merge_bound maximal fork
  · intro u a b is hp excess
    have smaller : B < m := by omega
    rcases arm_or_fork h f with ⟨l,eq⟩ | ⟨v,x,y,fork⟩
    · subst f
      have actual := doubleEnd_move_bound maximal hp
      have lb : (l:Int) = B := by simp only [B,arm_size]; omega
      dsimp only [T]
      have lim := hp.properties.1
      have idlen : (is.length:Int) = A := by dsimp [A]; omega
      have rightBudget : r-A = (l:Int) := by omega
      rw [rightBudget, ← idlen]
      exact actual
    · have mg := doubleEnd_merge_bound_right maximal fork
      have bound := fork.budget
      have fit : ((x:Int)+1)+((y:Int)+1)+((v:Int)+2)-2 ≤ 2*m := by dsimp [B] at *; omega
      have lower := (Wiener.Fork.fork_budget m T.order ((x:Int)+1) ((y:Int)+1) ((v:Int)+2)
        hm hn (by omega) (by omega) (by omega) fit mg).1
      dsimp [B] at smaller
      omega

/-- The two possibilities at the sharp transition, including all local
equality conditions and the actual counts on the two fork supports. -/
def Classified (h : Nat) (n m : Int) (e : End (h+1)) : Prop :=
  (∃ l, e = arm h l) ∨ (n = Wiener.Fork.boundary m ∧
    (size (h+1) e:Int)-((h:Int)+2)=m ∧
    ∃ a b, ExactFork 0 a b (h+1) e ∧ (a:Int)+b+2=m ∧ a≤b+1 ∧ b≤a+1)

theorem doubleEnd_classify_both {h g : Nat} (e f : End (h+1)) (m r : Int)
    (maximal : (doubleEnd (h+1) g e f).Maximises) (hm : 12 ≤ m)
    (hn : Wiener.Fork.boundary m ≤ (doubleEnd (h+1) g e f).order)
    (hr : r ≤ 2*m) (budget : (size (h+1) e : Int)+(size (h+1) f : Int)-2*((h:Int)+2) = r)
    (hd : 2*r < (doubleEnd (h+1) g e f).diameter-2) :
    Classified h (doubleEnd (h+1) g e f).order m e ∧ Classified h (doubleEnd (h+1) g e f).order m f := by
  refine ⟨doubleEnd_classify e f m r maximal hm hn hr budget hd,?_⟩
  have eqo : (doubleEnd (h+1) g f e).order = (doubleEnd (h+1) g e f).order := by
    simp only [doubleEnd,Tree.order_join,extendOrder]; omega
  have eqd : (doubleEnd (h+1) g f e).diameter = (doubleEnd (h+1) g e f).diameter := by
    rw [doubleEnd_diameter,doubleEnd_diameter]
  rw [← eqo]
  exact doubleEnd_classify f e m r (doubleEnd_flip maximal) hm (by omega) hr (by omega) (by omega)

theorem doubleEnd_above {h g : Nat} (e f : End (h+1)) (m r : Int)
    (maximal : (doubleEnd (h+1) g e f).Maximises) (hm : 12 ≤ m)
    (hn : Wiener.Fork.boundary m < (doubleEnd (h+1) g e f).order)
    (hr : r ≤ 2*m) (budget : (size (h+1) e : Int)+(size (h+1) f : Int)-2*((h:Int)+2) = r)
    (hd : 2*r < (doubleEnd (h+1) g e f).diameter-2) :
    ∃ a b, e=arm h a ∧ f=arm h b := by
  obtain ⟨left,right⟩ := doubleEnd_classify_both e f m r maximal hm (by omega) hr budget hd
  rcases left with ⟨a,ha⟩ | ⟨eq,_⟩
  · rcases right with ⟨b,hb⟩ | ⟨eq,_⟩
    · exact ⟨a,b,ha,hb⟩
    · omega
  · omega

end Wiener.Ends
