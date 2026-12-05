import Wiener.CompactAffine
import Wiener.Tail
import Wiener.Ties

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Paper
open Wiener.Ties (atDepth_join stem_top)

def endTop (r : Nat) (e : End r) : Int := (toTree r e).atDepth r

theorem endTop_pos (r : Nat) (e : End r) : 0<endTop r e := by
  unfold endTop
  rw [←height_toTree]
  exact top_count_pos _

private theorem point_not_top (z : Int) (hz : z≠0) : point.atDepth z=0 := by
  simp [atDepth,total,depth,Ne.symm hz]

theorem arm_top (h a : Nat) : endTop (h+1) (arm h a)=(a:Int)+1 := by
  induction h with
  | zero =>
    change (toTree 1 (arm 0 a)).atDepth 1 = _
    rw [arm_is_stemStar,stemStar,star_top]
    omega
  | succ h ih =>
    change ((point.join (toTree (h+1) (arm h a))).atDepth ((h+2:Nat):Int)) = _
    rw [atDepth_join, point_not_top _ (by omega)]
    have hx : ((h+2:Nat):Int)-1=((h+1:Nat):Int) := by omega
    rw [hx,Int.zero_add]
    exact ih

private theorem endTop_one_child (h : Nat) (x : End h) : endTop (h+1) (x,[])=endTop h x := by
  change (point.join (toTree h x)).atDepth ((h+1:Nat):Int) = _
  rw [atDepth_join, point_not_top _ (by omega)]
  simp [endTop]

private theorem endTop_extra_child (h : Nat) (x y : End h) (ys : List (End h)) :
    endTop (h+1) (x,y::ys)=endTop (h+1) (y,ys)+endTop h x := by
  change ((toTree (h+1) (y,ys)).join (toTree h x)).atDepth ((h+1:Nat):Int) = _
  rw [atDepth_join]
  have eqn : ((h+1:Nat):Int)-1=(h:Int) := by omega
  rw [eqn]
  rfl

/-- The off-path budget bounds the number of terminal leaves. Equality forces a simple end. -/
theorem endTop_bound (h : Nat) (e : End (h+1)) :
    endTop (h+1) e≤(size (h+1) e:Int)-(h+1:Nat) ∧
      (endTop (h+1) e=(size (h+1) e:Int)-(h+1:Nat) → ∃ a, e=arm h a) := by
  induction h with
  | zero =>
    obtain ⟨x,xs⟩ := e
    cases x
    have units (ls : List Unit) : ls=List.replicate ls.length () := by
      induction ls with
      | nil => rfl
      | cons x xs ih => cases x; simp only [List.length_cons,List.replicate_succ]; rw [←ih]
    have he : ((),xs)=arm 0 xs.length := Prod.ext rfl (units xs)
    rw [he,arm_top,arm_size]
    exact ⟨by omega,fun _ => ⟨xs.length,rfl⟩⟩
  | succ h ih =>
    obtain ⟨x,xs⟩ := e
    suffices aux : ∀ xs : List (End (h+1)), ∀ x : End (h+1),
        endTop (h+2) (x,xs)≤(size (h+2) (x,xs):Int)-(h+2:Nat) ∧
        (endTop (h+2) (x,xs)=(size (h+2) (x,xs):Int)-(h+2:Nat) → ∃ a, (x,xs)=arm (h+1) a) by
      exact aux xs x
    intro xs
    induction xs with
    | nil =>
      intro x
      have hsize : size (h+2) (x,[])=1+size (h+1) x := by simp [size]
      rw [endTop_one_child,hsize]
      refine ⟨by have := (ih x).1; omega,?_⟩
      intro eqn
      obtain ⟨a,rfl⟩ := (ih x).2 (by omega)
      exact ⟨a,rfl⟩
    | cons y ys il =>
      intro x
      have hsize : size (h+2) (x,y::ys)=size (h+2) (y,ys)+size (h+1) x := by
        simp only [size,List.map_cons,List.sum_cons]; omega
      rw [endTop_extra_child,hsize]
      have h₁ := (il y).1
      have h₂ := (ih x).1
      have strict : endTop (h+2) (y,ys)+endTop (h+1) x <
          ((size (h+2) (y,ys)+size (h+1) x:Nat):Int)-(h+2:Nat) := by omega
      exact ⟨Int.le_of_lt strict,by intro eq; exact False.elim ((Int.ne_of_lt strict) eq)⟩

theorem separated_pair_count (r g : Nat) (e f : End r) :
    (doubleEnd r g e f).pairCount (2*(r:Int)+g+1) = 2*endTop r e*endTop r f := by
  let L := toTree r e
  let R := toTree r f
  let D := 2*(r:Int)+g+1
  have hL : L.height=r := height_toTree r e
  have hR : R.height=r := height_toTree r f
  have hs := stemHeight g R
  have lef := diameter_height L
  have rig := diameter_height R
  have ext := stemDiameter g R
  have hl : L.diameter<D := by dsimp [D]; omega
  have hr : (extendStem g R).diameter<D := by dsimp [D]; omega
  have pos : D=L.height+1+(extendStem g R).height := by dsimp [D]; omega
  have eqn := pairCount_cross L (extendStem g R) D pos
  rw [pairCount_above _ _ hl,pairCount_above _ _ hr,hs,stem_top,hL,hR] at eqn
  simpa [doubleEnd,L,R,D,endTop] using eqn

abbrev firstExtras (h : Nat) := (h+1)/2
abbrev secondExtras (h : Nat) := h+1-firstExtras h

theorem tail_extra_allocation (h : Nat) :
    firstExtras h+secondExtras h=h+1 ∧ firstExtras h≤secondExtras h ∧ secondExtras h≤firstExtras h+1 := by
  change (h+1)/2+(h+1-(h+1)/2)=h+1 ∧ (h+1)/2≤h+1-(h+1)/2 ∧ h+1-(h+1)/2≤(h+1)/2+1
  omega

def tailBroom (h g : Nat) :=
  doubleEnd (h+1) g (arm h (firstExtras h)) (arm h (secondExtras h))

def tailCompetitor (h g : Nat) (p : End (h+1) × End (h+1)) := doubleEnd (h+1) g p.1 p.2

def admissiblePattern (h : Nat) (p : End (h+1) × End (h+1)) : Prop :=
  size (h+1) p.1+size (h+1) p.2=3*(h+1)+2

instance (h : Nat) (p : End (h+1) × End (h+1)) : Decidable (admissiblePattern h p) :=
  inferInstanceAs (Decidable (size (h+1) p.1+size (h+1) p.2=3*(h+1)+2))

def tailSlope (h : Nat) (p : End (h+1) × End (h+1)) : Int :=
  2*(coefficient (toTree (h+1) (arm h (firstExtras h))) (toTree (h+1) (arm h (secondExtras h))) -
    coefficient (toTree (h+1) p.1) (toTree (h+1) p.2))

noncomputable def tail_broom_iso (h g : Nat) : Iso (tailBroom h g) (balancedTree (h+2) (2*h+g+3)) :=
  balancedEndsIso (h+2) h g rfl

private noncomputable def double_end_swap (r g : Nat) (e f : End r) :
    Iso (doubleEnd r g e f) (doubleEnd r g f e) :=
  (edgeSwap (toTree r e) (extendStem g (toTree r f))).trans (by
    simpa only [extendStem,Nat.add_zero,doubleEnd] using
      Wiener.Centre.collect_stems (toTree r f) (toTree r e) g 0)

theorem tail_slope_nonneg (h : Nat) (p : End (h+1) × End (h+1)) (good : admissiblePattern h p) :
    0≤tailSlope h p := by
  obtain ⟨alloc,low,high⟩ := tail_extra_allocation h
  have sum : size (h+1) p.1+size (h+1) p.2 =
      size (h+1) (arm h (firstExtras h))+size (h+1) (arm h (secondExtras h)) := by
    unfold admissiblePattern at good
    rw [arm_size,arm_size]; omega
  have z := (maximum_slope h (firstExtras h) (secondExtras h) p.1 p.2 low high sum).1
  unfold tailSlope
  omega

theorem tail_slope_zero_iso (h g : Nat) (p : End (h+1) × End (h+1)) (good : admissiblePattern h p)
    (zero : tailSlope h p=0) : Nonempty (Iso (tailCompetitor h g p) (tailBroom h g)) := by
  obtain ⟨e,f⟩ := p
  obtain ⟨alloc,low,high⟩ := tail_extra_allocation h
  have sum : size (h+1) e+size (h+1) f =
      size (h+1) (arm h (firstExtras h))+size (h+1) (arm h (secondExtras h)) := by
    unfold admissiblePattern at good
    dsimp only at good
    rw [arm_size,arm_size]; omega
  have z := (maximum_slope h (firstExtras h) (secondExtras h) e f low high sum).2
  unfold tailSlope at zero
  dsimp only at zero
  rcases z (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨Iso.refl _⟩
  · exact ⟨double_end_swap _ _ _ _⟩

theorem tail_iso_slope_zero (h g : Nat) (p : End (h+1) × End (h+1)) (good : admissiblePattern h p)
    (iso : Iso (tailCompetitor h g p) (tailBroom h g)) : tailSlope h p=0 := by
  obtain ⟨e,f⟩ := p
  obtain ⟨alloc,low,high⟩ := tail_extra_allocation h
  let u : Int := firstExtras h+1
  let v : Int := secondExtras h+1
  let x : Int := (size (h+1) e:Int)-(h+1:Nat)
  let y : Int := (size (h+1) f:Int)-(h+1:Nat)
  let X := endTop (h+1) e
  let Y := endTop (h+1) f
  have xl : X≤x := (endTop_bound h e).1
  have yl : Y≤y := (endTop_bound h f).1
  have xPos : 0<X := endTop_pos _ e
  have yPos : 0<Y := endTop_pos _ f
  have total : u+v=x+y := by
    unfold admissiblePattern at good
    change size (h+1) e+size (h+1) f=3*(h+1)+2 at good
    dsimp only [u,v,x,y]
    omega
  have prod := balance_product u v x y total (by dsimp only [u,v]; omega) (by dsimp only [u,v]; omega)
  have np := iso.pairCount_eq (2*((h+1:Nat):Int)+g+1)
  rw [tailCompetitor,tailBroom,separated_pair_count,separated_pair_count,arm_top,arm_top] at np
  have eqn : X*Y=u*v := by
    change 2*X*Y=2*u*v at np
    grind
  have xeq : X=x := by
    apply Classical.byContradiction
    intro hne
    have lt := Int.mul_lt_mul_of_pos_right (show X<x by omega) yPos
    have mid := Int.mul_le_mul_of_nonneg_left yl (show 0≤x by omega)
    omega
  have yeq : Y=y := by
    apply Classical.byContradiction
    intro hne
    have lt := Int.mul_lt_mul_of_pos_left (show Y<y by omega) xPos
    have mid := Int.mul_le_mul_of_nonneg_right xl (show 0≤y by omega)
    omega
  have prod' : x*y=u*v := by rw [←xeq,←yeq]; exact eqn
  obtain ⟨a,rfl⟩ := (endTop_bound h e).2 xeq
  obtain ⟨b,rfl⟩ := (endTop_bound h f).2 yeq
  have hx : x=(a:Int)+1 := by dsimp [x]; rw [arm_size]; omega
  have hy : y=(b:Int)+1 := by dsimp [y]; rw [arm_size]; omega
  rcases prod.2 (by omega) with ⟨eqx,eqy⟩ | ⟨eqx,eqy⟩
  · have ha : a=firstExtras h := by dsimp [u] at eqx; omega
    have hb : b=secondExtras h := by dsimp [v] at eqy; omega
    subst a; subst b; simp [tailSlope]
  · have ha : a=secondExtras h := by dsimp [v] at eqx; omega
    have hb : b=firstExtras h := by dsimp [u] at eqy; omega
    subst a; subst b; simp only [tailSlope,coefficient]; grind

end Wiener.CompactV6
