import Wiener.ExtremalFork

/-! Moving a pendant component one edge toward a smaller neighbouring
component. This is the local argument underlying peripheral leaves. -/
namespace Wiener.Peripheral
open Wiener.Trees Wiener.Trees.Tree

def original (Y A S : Tree) := (Y.join A).join S
def shifted (Y A S : Tree) := Y.join (A.join S)

theorem shift_order (Y A S : Tree) :
    (shifted Y A S).order = (original Y A S).order := by
  simp only [shifted,original,order_join]
  omega

/-- Distances from the moved vertices to the two exterior components change
by +1 and -1 respectively. This identity follows from all-pairs sums. -/
theorem shift_gain (Y A S : Tree) :
    (shifted Y A S).twiceW-(original Y A S).twiceW = 2*S.order*(Y.order-A.order) := by
  simp only [original,shifted,twiceW_join,transmission_join,order_join]
  grind

/-- If the old maximum is strictly larger than the longest path crossing
the attachment of S, moving S one edge does not change the diameter. -/
theorem shift_diameter (Y A S : Tree)
    (h : S.height+1+(Y.join A).height < (original Y A S).diameter) :
    (shifted Y A S).diameter = (original Y A S).diameter := by
  simp only [original,shifted,diameter,height] at *
  omega

/-- In a maximiser, when the exterior at the old root is strictly larger
than the component at its neighbour, a farthest pair must cross the
attachment of S. The size hypothesis follows from having two other branches
of which the chosen one is the smaller. -/
theorem a_diameter_crosses (Y A S : Tree)
    (size : A.order < Y.order) (opt : (original Y A S).Maximises) :
    (original Y A S).diameter = S.height+1+(Y.join A).height := by
  have upper : (original Y A S).diameter ≤ S.height+1+(Y.join A).height := by
    by_cases h : S.height+1+(Y.join A).height < (original Y A S).diameter
    · have ho := opt (shifted Y A S) (shift_order Y A S) (shift_diameter Y A S h)
      have hg := shift_gain Y A S
      have hs := order_pos S
      have hp := Int.mul_pos (show 0 < 2*S.order by omega) (show 0 < Y.order-A.order by omega)
      omega
    · omega
  change max (max (join Y A).diameter S.diameter) ((join Y A).height+1+S.height) = _
  change max (max (join Y A).diameter S.diameter) ((join Y A).height+1+S.height) ≤ _ at upper
  omega

/-- Every farthest vertex from the root of S is itself peripheral in the
whole extremal tree, with an explicit witness in the exterior. -/
theorem farthest_vertex_is_peripheral (Y A S : Tree) (x : S.Vertex)
    (hd : S.depth x = S.height)
    (size : A.order < Y.order) (opt : (original Y A S).Maximises) :
    ∃ y : (join Y A).Vertex,
      (original Y A S).dist (.inr x) (.inl y) = (original Y A S).diameter := by
  obtain ⟨y,hy⟩ := height_attained (Y.join A)
  refine ⟨y, ?_⟩
  change S.depth x+1+(Y.join A).depth y = _
  rw [hd, hy, a_diameter_crosses Y A S size opt]

end Wiener.Peripheral
