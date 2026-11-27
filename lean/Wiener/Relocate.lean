import Wiener.ExtremalFork

/-! Moving one leaf across an arbitrary decorated path. Successive bundle
roots are joined by a single edge. Each bundle may be any finite rooted
tree. Bundle vertices other than its root are the off-spine vertices. -/
namespace Wiener.Relocate
open Wiener.Trees Wiener.Trees.Tree

inductive Spine where
  | single (t : Tree)
  | cons (t : Tree) (rest : Spine)

namespace Spine

def core : Spine → Tree
  | .single t => t
  | .cons t s => t.join s.core

def len : Spine → Int
  | .single _ => 0
  | .cons _ s => s.len+1

/-- A fresh leaf adjacent to the first root, or to the last root. -/
def atLeft (s : Spine) : Tree := s.core.join .point

def atRight : Spine → Tree
  | .single t => t.join .point
  | .cons t s => t.join s.atRight

/-- Sum of distances to the last root, expressed using bundle transmissions. -/
def rightTrans : Spine → Int
  | .single t => t.transmission
  | .cons t s => t.transmission + t.order*(s.len+1) + s.rightTrans

/-- Eccentricity of the last root. -/
def rightHeight : Spine → Int
  | .single t => t.height
  | .cons t s => max s.rightHeight (t.height+s.len+1)

/-- Number of off-spine vertices. -/
def extras : Spine → Int
  | .single t => t.order-1
  | .cons t s => (t.order-1) + s.extras

/-- Sum of attachment positions, measured in edges from the first root,
over all off-spine vertices. Prepending a bundle shifts each previous
off-spine vertex's attachment position up by one. -/
def moment : Spine → Int
  | .single _ => 0
  | .cons _ s => s.moment+s.extras

theorem core_order (s : Spine) : s.core.order = s.extras + s.len + 1 := by
  induction s with
  | single t => simp only [core,extras,len]; omega
  | cons t s ih => simp only [core,order_join,extras,len]; omega

theorem right_order (s : Spine) : s.atRight.order = s.core.order+1 := by
  induction s with
  | single t => rfl
  | cons t s ih => simp only [core,atRight,order_join,ih]; omega

theorem same_order (s : Spine) : s.atRight.order = s.atLeft.order := by
  rw [right_order]; rfl

theorem right_transmission (s : Spine) :
    s.atRight.transmission = s.core.transmission+s.len+1 := by
  induction s with
  | single t => simp [atRight,core,len]
  | cons t s ih =>
    simp only [atRight,core,transmission_join,right_order,len,ih]
    omega

theorem right_wiener (s : Spine) :
    s.atRight.twiceW = s.core.twiceW + 2*(s.rightTrans+s.core.order) := by
  induction s with
  | single t => simp [atRight,core,rightTrans]
  | cons t s ih =>
    simp only [atRight,core,rightTrans,twiceW_join,order_join,
      right_transmission,right_order,ih]
    grind

theorem endpoint_transmissions (s : Spine) :
    s.rightTrans-s.core.transmission = s.len*s.extras-2*s.moment := by
  induction s with
  | single t => simp [core,len,extras,moment,rightTrans]
  | cons t s ih =>
    have hord := core_order s
    simp only [core,rightTrans,transmission_join,len,extras,moment]
    grind

/-- Twice the score gain of moving the left leaf to the right root. The
quantity on either side is measured on actual trees. -/
theorem score_gain (s : Spine) : s.atRight.twiceW-s.atLeft.twiceW =
    2*(s.len*s.extras-2*s.moment) := by
  have hm := s.endpoint_transmissions
  simp [atLeft,right_wiener]
  grind

/-- Algebraic form used for the two-ended trees of the paper. The totals
`b+1` include the right endpoint of the old diametral path. -/
theorem gain_two_ends (s : Spine) (a b t : Int)
    (hc : s.extras = a+b+1) (hi : s.moment = t+(b+1)*s.len) :
    s.atRight.twiceW-s.atLeft.twiceW = 2*((a-b-1)*s.len-2*t) := by
  rw [score_gain,hc,hi]
  grind

theorem right_height (s : Spine) :
    s.atRight.height = max s.core.height (s.len+1) := by
  induction s with
  | single t => simp [core,atRight,len,height]
  | cons t s ih =>
    simp only [atRight,core,height,len,ih]
    omega

/-- Attach at the right root: all old distances survive, and distances
from the new leaf are bounded by one plus that root's eccentricity. -/
theorem right_diameter (s : Spine) :
    s.atRight.diameter = max s.core.diameter (s.rightHeight+1) := by
  induction s with
  | single t =>
    have hn := height_nonneg t
    simp only [atRight, core, rightHeight, diameter, height]
    omega
  | cons t s ih =>
    simp only [atRight,core,diameter,rightHeight,right_height,ih]
    omega

theorem left_diameter (s : Spine) :
    s.atLeft.diameter = max s.core.diameter (s.core.height+1) := by
  have hn := height_nonneg s.core
  simp only [atLeft,diameter,height]
  omega

theorem same_diameter (s : Spine)
    (hl : s.core.height+1 ≤ s.core.diameter)
    (hr : s.rightHeight+1 ≤ s.core.diameter) :
    s.atRight.diameter = s.atLeft.diameter := by
  rw [right_diameter, left_diameter]
  omega

/-- Under the two end-height bounds, a global maximiser cannot have the
positive gain predicted by excess vertices with bounded attachment positions. -/
theorem no_excess_at_extremum (s : Spine) (m r a b e t : Int)
    (hl : s.core.height+1 ≤ s.core.diameter)
    (hr : s.rightHeight+1 ≤ s.core.diameter)
    (hc : s.extras = a+b+1) (hi : s.moment = t+(b+1)*s.len)
    (he : 1 ≤ e) (ha : a = m+e) (hb : b = r-a)
    (har : a ≤ r) (hbudget : r ≤ 2*m)
    (hlong : 2*r < s.len) (ht : t ≤ e*a) :
    ¬ s.atLeft.Maximises := by
  intro hopt
  have hcan := hopt s.atRight s.same_order (s.same_diameter hl hr)
  have hg := s.gain_two_ends a b t hc hi
  have hpos := Wiener.Fork.leaf_move_positive m r a b e (s.len+2) t he ha hb har
    hbudget (by omega) ht
  have hred : s.len+2-2 = s.len := by omega
  rw [hred] at hpos
  omega

end Spine
end Wiener.Relocate
