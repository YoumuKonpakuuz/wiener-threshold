import Wiener.Ends
import Wiener.Brooms

set_option maxRecDepth 4096
namespace Wiener.Trees.Tree

def extend : Nat → Tree → Tree
  | 0, t => t
  | g+1, t => point.join (extend g t)

def separated (l r : Tree) (g : Nat) := l.join (extend g r)

theorem extend_order (g : Nat) (r : Tree) : (extend g r).order=r.order+(g:Int) := by
  induction g with
  | zero => simp [extend]
  | succ g ih => simp [extend,ih]; omega

theorem extend_trans (g : Nat) (r : Tree) :
    2*(extend g r).transmission = 2*r.transmission + 2*(g:Int)*r.order + (g:Int)*(g-1:Int) := by
  induction g with
  | zero => simp [extend]
  | succ g ih =>
    simp only [extend,transmission_join,transmission_point,extend_order,Int.natCast_succ]
    grind

/-- Twice the per-edge change in the unordered Wiener index. -/
theorem gap_step (l r : Tree) (g : Nat) :
    (separated l r (g+1)).twiceW - (separated l r g).twiceW =
      2*(l.transmission+l.order+(extend g r).transmission+(extend g r).order+
        l.order*(extend g r).order) := by
  simp only [separated,extend,twiceW_join,transmission_join,order_join,
    twiceW_point,transmission_point,order_point]
  grind

def coefficient (l r : Tree) : Int := l.order*r.order + l.transmission + r.transmission

theorem slope (l r a b : Tree) (g : Nat) (same : l.order+r.order=a.order+b.order) :
    ((separated l r (g+1)).twiceW - (separated a b (g+1)).twiceW) -
    ((separated l r g).twiceW - (separated a b g).twiceW) =
      2*(coefficient l r-coefficient a b) := by
  have x := gap_step l r g; have y := gap_step a b g
  rw [extend_order] at x y
  have t := extend_trans g r; have u := extend_trans g b
  have eq : r.order=a.order+b.order-l.order := by omega
  rw [eq] at x t
  simp only [coefficient,eq]
  grind

theorem affine_gap (l r a b : Tree) (g : Nat) (same : l.order+r.order=a.order+b.order) :
    (separated l r g).twiceW - (separated a b g).twiceW =
      (separated l r 0).twiceW - (separated a b 0).twiceW +
        2*(g:Int)*(coefficient l r-coefficient a b) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have step := slope l r a b g same
    simp only [Int.natCast_succ]
    grind

end Wiener.Trees.Tree

namespace Wiener.Ends
open Wiener.Trees

/-- Twice the loss of root transmission relative to a simple end of
the same height and order. -/
def loss (h : Nat) (e : End h) : Int :=
  2*(h:Int)*(toTree h e).order - 2*(toTree h e).transmission - (h:Int)*((h:Int)+1)

private theorem one_child (h : Nat) (x : End h) :
    loss (h+1) (x,[]) = loss h x := by
  simp only [loss,toTree,plant,Tree.order_join,Tree.transmission_join,
     Tree.order_point,Tree.transmission_point,Int.natCast_succ]
  grind

private theorem extra_child (h : Nat) (x y : End h) (ys : List (End h)) :
    loss (h+1) (x,y::ys) = loss (h+1) (y,ys) + loss h x + (h:Int)*((h:Int)+1) := by
  change 2*((h+1:Nat):Int)*((toTree (h+1) (y,ys)).join (toTree h x)).order -
    2*((toTree (h+1) (y,ys)).join (toTree h x)).transmission -
    ((h+1:Nat):Int)*(((h+1:Nat):Int)+1) = _
  simp only [loss,Tree.order_join,Tree.transmission_join,Int.natCast_succ]
  grind

theorem loss_nonneg (h : Nat) (e : End h) : 0 ≤ loss h e := by
  induction h with
  | zero => cases e; decide
  | succ h ih =>
    obtain ⟨x,xs⟩ := e
    induction xs generalizing x with
    | nil => rw [one_child]; exact ih _
    | cons y ys rest =>
      rw [extra_child]
      have := ih x; have := rest y
      have := Int.mul_nonneg (show 0≤(h:Int) by omega) (show 0≤(h:Int)+1 by omega)
      omega

theorem simple_loss (h a : Nat) : loss (h+1) (arm h a)=0 := by
  induction h with
  | zero =>
    simp only [loss,arm_is_stemStar,Tree.stemStar,Tree.star_order,Tree.star_transmission,
      Int.natCast_succ,Int.natCast_zero]
    omega
  | succ h ih => exact (one_child _ _).trans ih

theorem loss_zero_iff (h : Nat) (e : End (h+1)) :
    loss (h+1) e=0 ↔ ∃ a, e=arm h a := by
  constructor
  · intro z
    induction h with
    | zero =>
      obtain ⟨x,xs⟩ := e
      have all (as : List Unit) : as=List.replicate as.length () := by
        induction as with
        | nil => rfl
        | cons x as ih => cases x; simp [List.replicate_succ,←ih]
      cases x; exact ⟨xs.length,by simp [arm,←all xs]⟩
    | succ h ih =>
      obtain ⟨x,xs⟩ := e
      cases xs with
      | nil =>
        rw [one_child] at z
        obtain ⟨a,rfl⟩ := ih x z
        exact ⟨a,rfl⟩
      | cons y ys =>
        have z2 : loss (h+2) (y,ys) + loss (h+1) x + ((h+1:Nat):Int)*(((h+1:Nat):Int)+1) = 0 := (extra_child _ x y ys).symm.trans z
        have := loss_nonneg (h+1) x
        have := loss_nonneg (h+2) (y,ys)
        have := Int.mul_pos (show 0<((h+1:Nat):Int) by omega) (show 0<((h+1:Nat):Int)+1 by omega)
        omega
  · rintro ⟨a,rfl⟩; apply simple_loss

/-- Equality in the balanced-product bound includes swapping the ends. -/
private theorem balance_product (a b x y : Int)
    (sum : a+b=x+y) (sorted : a≤b) (bal : b≤a+1) :
    0 ≤ a*b-x*y ∧ (a*b=x*y → (x=a ∧ y=b) ∨ (x=b ∧ y=a)) := by
  have step (i j : Int) (hij : i≤j) (hs : i+j=a+b) :
      0≤a*b-i*j ∧ (a*b=i*j → i=a ∧ j=b) := by
    have val : j=a+b-i := by omega
    have fac : a*b-i*j=(a-i)*(b-i) := by rw [val]; grind
    by_cases eq : i=a
    · have := show j=b by omega
      simp [eq,this]
    · have pos := Int.mul_pos (show 0<a-i by omega) (show 0<b-i by omega)
      omega
  by_cases h : x≤y
  · have s := step x y h (by omega)
    exact ⟨s.1,fun v => Or.inl (s.2 v)⟩
  · have s := step y x (by omega) (by omega)
    rw [Int.mul_comm y x] at s
    exact ⟨s.1, fun v => Or.inr ⟨(s.2 v).2,(s.2 v).1⟩⟩

/-- The balanced simple ends have the greatest slope; equality forces
two simple ends of exactly the balanced sizes, up to interchanging them. -/
theorem maximum_slope (h i j : Nat) (e f : End (h+1))
    (ordered : i≤j) (balanced : j≤i+1)
    (sum : size (h+1) e + size (h+1) f =
      size (h+1) (arm h i) + size (h+1) (arm h j)) :
    let left := toTree (h+1) (arm h i); let right := toTree (h+1) (arm h j)
    let x := toTree (h+1) e; let y := toTree (h+1) f
    let gap := Tree.coefficient left right - Tree.coefficient x y
    0≤gap ∧ (gap=0 → (e=arm h i ∧ f=arm h j) ∨ (e=arm h j ∧ f=arm h i)) := by
  dsimp only
  let a := toTree (h+1) (arm h i); let b := toTree (h+1) (arm h j)
  let x := toTree (h+1) e; let y := toTree (h+1) f
  change 0≤Tree.coefficient a b-Tree.coefficient x y ∧ _
  have ord : a.order+b.order=x.order+y.order := by
    simp only [a,b,x,y,order_toTree]; omega
  have ha : a.order=(h:Int)+i+2 := by simp [a,order_toTree,arm_size]
  have hb : b.order=(h:Int)+j+2 := by simp [b,order_toTree,arm_size]
  have prod := balance_product a.order b.order x.order y.order ord (by omega) (by omega)
  have A := simple_loss h i; have B := simple_loss h j
  have lx := loss_nonneg (h+1) e; have ly := loss_nonneg (h+1) f
  have identity : 2*(Tree.coefficient a b-Tree.coefficient x y) =
      2*(a.order*b.order-x.order*y.order)+loss (h+1) e+loss (h+1) f := by
    change 2*((h+1:Nat):Int)*a.order-2*a.transmission-_ = 0 at A
    change 2*((h+1:Nat):Int)*b.order-2*b.transmission-_ = 0 at B
    change _ = _+(2*((h+1:Nat):Int)*x.order-2*x.transmission-_) +
      (2*((h+1:Nat):Int)*y.order-2*y.transmission-_)
    have sumprod := congrArg (fun z : Int => 2*((h+1:Nat):Int)*z) ord
    simp only [Tree.coefficient]
    grind
  constructor
  · omega
  · intro tie
    change Tree.coefficient a b-Tree.coefficient x y=0 at tie
    obtain ⟨w,he⟩ := (loss_zero_iff h e).mp (by omega)
    obtain ⟨v,hf⟩ := (loss_zero_iff h f).mp (by omega)
    have hx : x.order = (h:Int)+w+2 := by simp [x,he,order_toTree,arm_size]
    have hy : y.order = (h:Int)+v+2 := by simp [y,hf,order_toTree,arm_size]
    rcases prod.2 (by omega) with o|o
    · have hw : w=i := by omega
      have hv : v=j := by omega
      exact Or.inl ⟨hw ▸ he,hv ▸ hf⟩
    · have hw : w=j := by omega
      have hv : v=i := by omega
      exact Or.inr ⟨hw ▸ he,hv ▸ hf⟩

end Wiener.Ends
