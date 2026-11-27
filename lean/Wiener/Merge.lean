import Wiener.Trees
import Lean.Elab.Tactic.Grind

/-! The terminal-fork comparison, proved from all ordered vertex-pair
distances on the joined trees. The ambient component rooted at the fork
may be any finite rooted tree. -/
namespace Wiener.Trees.Tree

/-- A path of length `h` from the root to the centre of a `t`-leaf star. -/
def stemStar : Nat → Nat → Wiener.Trees.Tree
  | 0, t => star t
  | h+1, t => join point (stemStar h t)

theorem twice_transmission_join (l r : Wiener.Trees.Tree) :
    2*(join l r).transmission = 2*l.transmission + 2*r.transmission + 2*r.order := by
  rw [transmission_join]
  grind

theorem three_twiceW_join (l r : Wiener.Trees.Tree) :
    3*(join l r).twiceW = 3*l.twiceW + 3*r.twiceW +
      3*(2*l.transmission)*r.order + 3*(2*r.transmission)*l.order +
      6*l.order*r.order := by
  rw [twiceW_join]
  grind

@[simp] theorem stem_order (h t : Nat) :
    (stemStar h t).order = (t:Int)+((h:Int)+1) := by
  induction h with
  | zero => simp [stemStar]
  | succ h ih =>
    simp only [stemStar, order_join, order_point, ih, Int.natCast_succ]
    omega

theorem stem_transmission (h t : Nat) :
    2*(stemStar h t).transmission =
      ((h:Int)+1)*((h:Int)+1-1) + 2*(t:Int)*((h:Int)+1) := by
  induction h with
  | zero => simp [stemStar]
  | succ h ih =>
    simp only [stemStar, twice_transmission_join, transmission_point, ih,
      stem_order, Int.natCast_succ]
    grind

theorem stem_twiceW (h t : Nat) :
    3*(stemStar h t).twiceW =
      ((h:Int)+1)^3-((h:Int)+1) + 3*(t:Int)*((h:Int)+1)*((h:Int)+1+1) +
        6*(t:Int)*((t:Int)-1) := by
  induction h with
  | zero => simp only [stemStar, star_twiceW, Int.natCast_zero]; grind
  | succ h ih =>
    simp only [stemStar, three_twiceW_join, twiceW_point, transmission_point,
      order_point, ih, stem_transmission, stem_order, Int.natCast_succ]
    grind

/-- The old tree has two arms of equal length from the root of `X` to
their respective supports. The parameter `h` omits the first edge. -/
def forked (X : Wiener.Trees.Tree) (h t₁ t₂ : Nat) :=
  (X.join (stemStar h t₁)).join (stemStar h t₂)

/-- The old second arm is reattached as leaves on the first support. -/
def merged (X : Wiener.Trees.Tree) (h t₁ t₂ : Nat) :=
  X.join (stemStar h (t₁+t₂+(h+1)))

theorem merge_preserves_order (X : Wiener.Trees.Tree) (h t₁ t₂ : Nat) :
    (merged X h t₁ t₂).order = (forked X h t₁ t₂).order := by
  simp only [merged, forked, order_join, stem_order, Int.natCast_add,
    Int.natCast_succ]
  omega

/-- Six times the Wiener-index gain. No division or rounding is required.
Here `h + 1` is the distance from the fork to a support, and `n` is the
order of the entire tree as measured by `order`. -/
theorem merge_wiener (X : Wiener.Trees.Tree) (h t₁ t₂ : Nat) :
    let c := (h:Int)+1
    let n := (forked X h t₁ t₂).order
    3*((merged X h t₁ t₂).twiceW - (forked X h t₁ t₂).twiceW) =
      c*(3*n*(c+1) - 5 - 12*(t₁:Int)*(t₂:Int) - 12*((t₁:Int)+(t₂:Int))*c -
        10*c^2 - 3*c) := by
  dsimp only
  rw [Int.mul_sub]
  simp only [merged, forked, three_twiceW_join, twice_transmission_join,
    stem_transmission, stem_twiceW, order_join, stem_order,
    Int.natCast_add, Int.natCast_succ]
  grind

end Wiener.Trees.Tree
