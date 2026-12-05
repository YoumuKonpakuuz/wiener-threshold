import Wiener.CompactStructure
import Wiener.EndMove

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

private theorem forest_order {h : Nat} (xs : List (End h)) :
    (plant (toTree h) xs).order=1+((xs.map (size h)).sum:Nat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [plant,order_join,order_toTree,List.map_cons,List.sum_cons,Int.natCast_add,ih]; omega

private theorem forest_height {h : Nat} (xs : List (End h)) :
    (plant (toTree h) xs).height≤(h:Int)+1 := by
  induction xs with
  | nil => simp [plant,height]; omega
  | cons x xs ih => simp only [plant,height,height_toTree]; omega

/-- Replacing the chosen child with a tree of the same height preserves the
height. `outside` counts vertices in the other child branches. -/
private structure ChildSite (h : Nat) (original : Tree) (child : End h) where
  put : Tree → Tree
  outside : Int
  outside_count : outside=0 ∨ (h:Int)+1≤outside
  rebuild : put (toTree h child)=original
  count : ∀ t, (put t).order=t.order+1+outside
  height_eq : ∀ t, t.height=(h:Int) → (put t).height=(h:Int)+1
  merge_change : ∀ {u a b l r}, MergeChange u a b l r → MergeChange u a b (put l) (put r)
  drop_change : ∀ {z l r}, DropLeaf h z l r →
    DropLeaf ((h:Int)+1) (z+((h:Int)+1)*(1+outside)-l.order) (put l) (put r)

private theorem child_site {h : Nat} {child : End h} (xs : List (End h)) (mem : child ∈ xs) :
    Nonempty (ChildSite h (plant (toTree h) xs) child) := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with he | hm
    · subst x
      let S : Int := ((xs.map (size h)).sum:Nat)
      have hs : S=0 ∨ (h:Int)+1≤S := by
        cases xs with
        | nil => exact Or.inl rfl
        | cons y ys =>
          have hy := path_fits h y
          simp only [S,List.map_cons,List.sum_cons,Int.natCast_add]
          omega
      let L := plant (toTree h) xs
      have ho : L.order=1+S := forest_order xs
      have hl : L.height≤(h:Int)+1 := forest_height xs
      refine ⟨⟨L.join,S,hs,rfl,?_,?_,?_,?_⟩⟩
      · intro t; simp only [order_join,ho]; omega
      · intro t ht; simp only [height,ht]; omega
      · intro u a b l r hc; exact hc.join_right L
      · intro z l r hc; simpa only [ho] using hc.join_right L
    · obtain ⟨site⟩ := ih hm
      let Y := toTree h x
      have hp := path_fits h x
      have hv : (h:Int)+1 ≤ Y.order := by dsimp [Y]; rw [order_toTree]; omega
      have hy := height_toTree h x
      have hs : 0 ≤ site.outside := by rcases site.outside_count with hs | hs <;> omega
      refine ⟨⟨fun t => (site.put t).join Y,site.outside+Y.order,Or.inr (by omega),?_,?_,?_,?_,?_⟩⟩
      · change (site.put (toTree h child)).join Y = (plant (toTree h) xs).join Y
        rw [site.rebuild]
      · intro t; simp only [order_join,site.count]; omega
      · intro t ht; simp only [height,site.height_eq t ht,Y,hy]; omega
      · intro u a b l r hc; exact (site.merge_change hc).join_left Y
      · intro z l r hc
        have hh := (site.drop_change hc).join_left Y
        have he : z+((h:Int)+1)*(1+site.outside)-l.order+((h:Int)+1)*Y.order =
            z+((h:Int)+1)*(1+(site.outside+Y.order))-l.order := by grind
        rwa [he] at hh

/-- After merging the two terminal arms, vary just the leaf count at the
surviving support. `moment` sums attachment index minus one for untouched
vertices. Its bound uses the fact that each untouched branch contains a
leaf at the original depth. -/
structure MergedArm (u a b h : Nat) (original : Tree) where
  tree : Nat → Tree
  residual : Int
  moment : Int
  residual_nonneg : 0≤residual
  moment_nonneg : 0≤moment
  moment_bound : moment≤residual*(residual-1)
  order_eq : ∀ l, (tree l).order=(h:Int)+1+l+residual
  height_eq : ∀ l, (tree l).height=(h:Int)
  merge_change : MergeChange u a b original (tree (u+a+b+2))
  drop_change : ∀ l : Nat,
    DropLeaf (h:Int) ((2-(h:Int))*((l:Int)+1+residual)+2*moment) (tree (l+1)) (tree l)

theorem merged_arm_of_fork {u a b h : Nat} {e : End h} (fork : HasFork u a b h e) :
    Nonempty (MergedArm u a b h (toTree h e)) := by
  induction fork with
  | here xs =>
    let L := plant (toTree (u+1)) xs
    let R : Int := ((xs.map (size (u+1))).sum:Nat)
    have hL : L.order=1+R := forest_order xs
    have hcount : R=0 ∨ (u:Int)+2≤R := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons y ys =>
        have hy := path_fits (u+1) y
        simp only [R,List.map_cons,List.sum_cons,Int.natCast_add]
        omega
    have hnonneg : 0≤R := by rcases hcount with h | h <;> omega
    have hmoment : ((u:Int)+1)*R≤R*(R-1) := by
      rcases hcount with he | he
      · simp [he]
      · have hh := Int.mul_nonneg hnonneg (show 0≤R-((u:Int)+2) by omega)
        grind
    have hLh : L.height ≤ (u:Int)+2 := by have := forest_height xs; dsimp [L]; omega
    refine ⟨⟨fun l => L.join (stemStar u (l+1)),R,((u:Int)+1)*R,hnonneg,
      Int.mul_nonneg (by omega) hnonneg,hmoment,?_,?_,?_,?_⟩⟩
    · intro l; simp only [order_join,hL,stem_order,Int.natCast_succ]; omega
    · intro l
      have ht := stem_height u (l+1) (by omega)
      simp only [height,ht,Int.natCast_succ]
      omega
    · rw [rootFork_metric]
      change MergeChange u a b (forked L u (b+1) (a+1)) (L.join (stemStar u (u+a+b+2+1)))
      have he : u+a+b+2+1=(b+1)+(a+1)+(u+1) := by omega
      rw [he]
      exact local_change L u a b
    · intro l
      have hc := (arm_drop u (l+1)).join_right L
      simp only [hL,stem_order,Int.natCast_succ] at hc
      have hz : (1-(u:Int))*((l:Int)+1)+((u:Int)+1+1)*(1+R)-
          (((l:Int)+1+1)+((u:Int)+1)) =
          (2-((u:Int)+2))*((l:Int)+1+R)+2*(((u:Int)+1)*R) := by grind
      change DropLeaf ((u:Int)+2) ((2-((u:Int)+2))*((l:Int)+1+R)+2*(((u:Int)+1)*R)) _ _
      have hzz : (2-((u:Int)+2))*((l:Int)+1+R)+2*(((u:Int)+1)*R) = _ := hz.symm
      rw [hzz]
      exact hc
  | @down h child first rest mem hf ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨site⟩ := child_site (first::rest) mem
    have hr := f.residual_nonneg
    have hs : 0≤site.outside := by rcases site.outside_count with hs | hs <;> omega
    have hm : (h:Int)*site.outside≤site.outside*(site.outside-1) := by
      rcases site.outside_count with hz | hp
      · simp [hz]
      · have hprod := Int.mul_nonneg hs (show 0≤site.outside-1-h by omega)
        grind
    have hterm := Int.mul_nonneg hr hs
    have hbound := f.moment_bound
    have hnonneg := Int.add_nonneg f.moment_nonneg (Int.mul_nonneg (show 0≤(h:Int) by omega) hs)
    refine ⟨⟨fun l => site.put (f.tree l),f.residual+site.outside,f.moment+(h:Int)*site.outside,
      by omega,hnonneg,by grind,?_,?_,?_,?_⟩⟩
    · intro l; rw [site.count,f.order_eq]; omega
    · intro l; exact site.height_eq _ (f.height_eq l)
    · have hm := site.merge_change f.merge_change
      rw [site.rebuild] at hm
      exact hm
    · intro l
      have hc := site.drop_change (f.drop_change l)
      rw [f.order_eq] at hc
      have hz : (2-((h:Int)+1))*((l:Int)+1+(f.residual+site.outside))+
          2*(f.moment+(h:Int)*site.outside) =
          (2-(h:Int))*((l:Int)+1+f.residual)+2*f.moment+
            ((h:Int)+1)*(1+site.outside)-((h:Int)+1+(↑(l+1:Nat):Int)+f.residual) := by
        simp only [Int.natCast_succ]
        grind
      change DropLeaf ((h:Int)+1) ((2-((h:Int)+1))*((l:Int)+1+(f.residual+site.outside))+
        2*(f.moment+(h:Int)*site.outside)) _ _
      rw [hz]
      exact hc

/-- Move one leaf between two prescribed supports in central sides, allowing
equal or unequal heights. Both terms are for the actual joined trees. -/
theorem transfer_one {X X' Y Y' : Tree} {h j a b M : Int}
    (hx : X.order=h+1+a) (hy : Y.order=j+1+b)
    (l : DropLeaf h ((2-h)*a+2*M) X X') (r : DropLeaf j ((2-j)*(b+1)) Y' Y) :
    (X'.join Y').twiceW-(X.join Y).twiceW = 2*((a-b-1)*(h+j-1)-2*M) := by
  obtain ⟨lc,lr,lp⟩ := l
  obtain ⟨rc,rr,rp⟩ := r
  simp only [twiceW_join]
  grind

theorem transfer_many {u a b h : Nat} {old : Tree} (f : MergedArm u a b h old)
    (j l s e : Nat) :
    ((f.tree l).join (stemStar j (s+e+1))).twiceW-
      ((f.tree (l+e)).join (stemStar j (s+1))).twiceW =
      2*((e:Int)*((l:Int)+f.residual-s)*((h:Int)+j)-2*(e:Int)*f.moment) := by
  induction e generalizing l with
  | zero => simp
  | succ e ih =>
    have ht := ih (l+1)
    have hs : s+(e+1)+1=(s+e+1)+1 := by omega
    have hl : l+(e+1)=(l+1)+e := by omega
    rw [hs,hl]
    have ho := f.order_eq (l+1)
    have hs' : ((s+e:Nat):Int)+1=((s+e+1:Nat):Int) := by omega
    have r := arm_drop j (s+e+1)
    have hz : (1-(j:Int))*((s+e+1:Nat):Int)=(2-((j:Int)+1))*(((s+e:Nat):Int)+1) := by rw [hs']; grind
    rw [hz] at r
    have hd := transfer_one (h:=(h:Int)) (j:=(j:Int)+1) (a:=(l:Int)+1+f.residual) (b:=(s+e:Nat))
      (M:=f.moment) (by simpa only [Int.natCast_succ, Int.add_assoc] using ho)
      (show (stemStar j (s+e+1)).order=(j:Int)+1+1+(s+e:Nat) by
        simp only [stem_order,Int.natCast_succ,Int.natCast_add]; omega) (f.drop_change l) r
    simp only [Int.natCast_succ,Int.natCast_add] at *
    grind

theorem merge_balance_comparison {u a b h : Nat} {old : Tree} (f : MergedArm u a b h old)
    (j l s e : Nat) (used : l+e=u+a+b+2) (hj : h ≤ j+2) (hh : j ≤ h) (hOld : old.height=(h:Int)) :
    let T := old.join (stemStar j (s+1))
    let U := (f.tree l).join (stemStar j (s+e+1))
    let n := T.order
    let p := (u:Int)+2
    let x := (a:Int)+1
    let y := (b:Int)+1
    let D := (h:Int)+j
    U.order=T.order ∧ U.diameter=T.diameter ∧
      3*(U.twiceW-T.twiceW) = (p-1)*(3*p*n-budgetNumerator (x+y) p)+
        3*(p-1)*((x+y)^2-(x+y)%2-4*x*y)+
        6*(e:Int)*((l:Int)+f.residual-s)*D-12*(e:Int)*f.moment := by
  dsimp only
  have chg := f.merge_change.join_left (stemStar j (s+1))
  rw [← used] at chg
  have hc := chg.count
  have hp := chg.pairs
  have ht := transfer_many f j l s e
  have ho := f.order_eq (l+e)
  have hl := f.order_eq l
  have hb (t : Tree) (hfit : t.height=(h:Int)) (z : Nat) :
      (t.join (stemStar j (z+1))).diameter=(h:Int)+1+((j:Int)+1) := by
    have h₁ := diameter_height t
    have h₂ := diameter_height (stemStar j (z+1))
    have h₃ := stem_height j (z+1) (by omega)
    simp only [diameter,hfit,h₃] at *
    omega
  constructor
  · simp only [order_join,stem_order,ho,hl,Int.natCast_add,Int.natCast_succ] at hc ⊢
    omega
  constructor
  · rw [hb _ (f.height_eq l),hb _ hOld]
  · unfold poly at hp
    unfold budgetNumerator
    grind

end Wiener.CompactV6
