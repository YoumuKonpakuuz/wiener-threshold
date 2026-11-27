import Std

/-! A constructive finite rooted tree. A join adds one edge between two
disjoint trees and keeps the root of the first. Distances are lengths of the
unique paths: in different summands the path traverses the new edge once.
All ordered pairs of actual vertices are summed, including the zero diagonal. -/
namespace Wiener.Trees

inductive Tree where
  | point
  | join (left right : Tree)
  deriving Repr

namespace Tree

def Vertex : Tree → Type
  | .point => Unit
  | .join l r => Sum l.Vertex r.Vertex

def depth : (t : Tree) → t.Vertex → Int
  | .point, _ => 0
  | .join l _, .inl x => depth l x
  | .join _ r, .inr x => 1 + depth r x

def dist : (t : Tree) → t.Vertex → t.Vertex → Int
  | .point, _, _ => 0
  | .join l _, .inl x, .inl y => dist l x y
  | .join _ r, .inr x, .inr y => dist r x y
  | .join l r, .inl x, .inr y => depth l x + 1 + depth r y
  | .join l r, .inr x, .inl y => depth r x + 1 + depth l y

def total : (t : Tree) → (t.Vertex → Int) → Int
  | .point, f => f ()
  | .join l r, f => total l (fun x => f (.inl x)) + total r (fun x => f (.inr x))

def order (t : Tree) := t.total (fun _ => 1)
def transmission (t : Tree) := t.total t.depth
def twiceW (t : Tree) := t.total (fun x => t.total (fun y => t.dist x y))

theorem total_add (t : Tree) (f g : t.Vertex → Int) :
    t.total (fun x => f x + g x) = t.total f + t.total g := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    simp only [total]
    rw [hl, hr]
    omega

theorem total_mul (t : Tree) (f : t.Vertex → Int) (c : Int) :
    t.total (fun x => f x * c) = t.total f * c := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    simp only [total]
    rw [hl, hr, Int.add_mul]

theorem total_const (t : Tree) (c : Int) :
    t.total (fun _ => c) = t.order * c := by
  have h := total_mul t (fun _ => 1) c
  simpa [order] using h

@[simp] theorem order_point : point.order = 1 := rfl
@[simp] theorem transmission_point : point.transmission = 0 := rfl
@[simp] theorem twiceW_point : point.twiceW = 0 := rfl
@[simp] theorem order_join (l r : Tree) : (join l r).order = l.order + r.order := rfl

@[simp] theorem transmission_join (l r : Tree) :
    (join l r).transmission = l.transmission + r.transmission + r.order := by
  change l.transmission + r.total (fun y => 1 + r.depth y) = _
  rw [total_add]
  change l.transmission + (r.order + r.transmission) = _
  omega

private theorem cross (l r : Tree) :
    l.total (fun x => r.total (fun y => l.depth x + 1 + r.depth y)) =
      l.transmission * r.order + l.order * r.order + l.order * r.transmission := by
  simp only [total_add, total_const]
  simp only [Int.mul_comm r.order, total_mul, Int.one_mul, transmission]

@[simp] theorem twiceW_join (l r : Tree) :
    (join l r).twiceW = l.twiceW + r.twiceW +
      2*(l.transmission*r.order + r.transmission*l.order + l.order*r.order) := by
  change l.total (fun x => l.total (fun y => l.dist x y) +
      r.total (fun y => l.depth x + 1 + r.depth y)) +
    r.total (fun x => l.total (fun y => r.depth x + 1 + l.depth y) +
      r.total (fun y => r.dist x y)) = _
  rw [total_add, total_add, cross, cross]
  change l.twiceW + _ + (_ + r.twiceW) = _
  grind

/-- A rooted star with its centre at the root. -/
def star : Nat → Tree
  | 0 => point
  | n+1 => join (star n) point

@[simp] theorem star_order (n : Nat) : (star n).order = (n : Int) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [star, order_join, order_point, ih, Int.natCast_succ]

@[simp] theorem star_transmission (n : Nat) : (star n).transmission = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [star, ih]

@[simp] theorem star_twiceW (n : Nat) : (star n).twiceW = 2 * (n : Int)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [star, twiceW_join, ih, star_transmission, star_order,
      twiceW_point, transmission_point, order_point, Int.natCast_succ]
    grind

def unsplit (outside : Tree) (p q : Nat) := outside.join (star (p+q+1))
def split (outside : Tree) (p q : Nat) := (outside.join (star p)).join (star q)

theorem split_preserves_order (outside : Tree) (p q : Nat) :
    (unsplit outside p q).order = (split outside p q).order := by
  simp [unsplit, split]
  omega

/-- The split comparison from the paper, derived from sums of actual
vertex-pair distances, for every exterior rooted tree and both leaf counts. -/
theorem split_wiener (outside : Tree) (p q : Nat) :
    (unsplit outside p q).twiceW - (split outside p q).twiceW =
      2 * ((unsplit outside p q).order - 1 - 2*((p:Int)+1)*((q:Int)+1)) := by
  simp only [unsplit, split, twiceW_join, star_twiceW, transmission_join,
    star_transmission, order_join, star_order, Int.natCast_add, Int.natCast_succ]
  grind

end Tree
end Wiener.Trees
