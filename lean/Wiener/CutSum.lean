import Wiener.WienerIndex
import Lean.Elab.Tactic.Grind

namespace Wiener.Trees.Tree

/-- One component order for each edge, taking the component away from the chosen root.
At a join the new edge separates exactly the vertices of the two joined trees. -/
def cutOrders : Tree → List Int
  | .point => []
  | .join l r => r.order :: (l.cutOrders ++ r.cutOrders)

/-- The edge sum at an ambient order `n`, which can include an exterior tree. -/
def edgeCutSum (n : Int) (t : Tree) : Int :=
  (t.cutOrders.map (fun q => q*(n-q))).sum

private theorem int_sum_append (xs ys : List Int) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; omega

theorem edgeCutSum_join (n : Int) (l r : Tree) :
    edgeCutSum n (l.join r) = r.order*(n-r.order)+edgeCutSum n l+edgeCutSum n r := by
  simp only [edgeCutSum, cutOrders, List.map_cons, List.map_append, List.sum_cons, int_sum_append]
  omega

theorem twice_edgeCutSum_ambient (n : Int) (t : Tree) :
    2*edgeCutSum n t = t.twiceW + 2*(n-t.order)*t.transmission := by
  induction t with
  | point => simp [edgeCutSum, cutOrders]
  | join l r hl hr =>
    rw [edgeCutSum_join]
    simp only [order_join, transmission_join, twiceW_join]
    grind

/-- The edge-cut identity for the ordinary unordered-pair Wiener index. -/
theorem wienerIndex_eq_edgeCutSum (t : Tree) : t.wienerIndex = edgeCutSum t.order t := by
  have h := twice_edgeCutSum_ambient t.order t
  rw [twiceW_eq] at h
  simp only [Int.sub_self, Int.mul_zero, Int.zero_mul, Int.add_zero] at h
  omega

end Wiener.Trees.Tree
