import Wiener.Metric
import Wiener.Isometry

namespace Wiener.Trees.Tree

/-- One term for each unordered pair of distinct vertices. A crossing
pair contributes once, with its first vertex in the left component. -/
def unorderedPairs : (t : Tree) → (t.Vertex → t.Vertex → Int) → Int
  | .point, _ => 0
  | .join l r, f =>
    unorderedPairs l (fun x y => f (.inl x) (.inl y)) +
    unorderedPairs r (fun x y => f (.inr x) (.inr y)) +
    l.total (fun x => r.total (fun y => f (.inl x) (.inr y)))

def wienerIndex (t : Tree) := t.unorderedPairs t.dist

theorem metric_symmetric (t : Tree) (x y : t.Vertex) : t.dist x y=t.dist y x := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    cases x with
    | inl x => cases y with | inl y => exact hl x y | inr y => simp only [dist]; omega
    | inr x => cases y with | inr y => exact hr x y | inl y => simp only [dist]; omega

theorem ordered_eq_twice (t : Tree) (f : t.Vertex → t.Vertex → Int)
    (sym : ∀ x y, f x y=f y x) (diag : ∀ x, f x x=0) :
    t.total (fun x=>t.total (f x))=2*t.unorderedPairs f := by
  induction t with
  | point => simpa [total,unorderedPairs] using diag ()
  | join l r hl hr =>
    have left := hl (fun x y=>f (.inl x) (.inl y)) (fun x y=>sym _ _) (fun x=>diag _)
    have right := hr (fun x y=>f (.inr x) (.inr y)) (fun x y=>sym _ _) (fun x=>diag _)
    have cross := total_swap l r (fun x y=>f (.inl x) (.inr y))
    dsimp only at left right cross
    have oriented : (fun y : r.Vertex=>l.total (fun x=>f (.inr y) (.inl x))) =
        fun y=>l.total (fun x=>f (.inl x) (.inr y)) := by
      funext y; congr 1; funext x; apply sym
    simp only [total,unorderedPairs,total_add,oriented] 
    omega

/-- The objective used for the threshold is exactly twice the classical
Wiener index. The graph_distance theorem identifies every summand with
the shortest path distance in the separately defined edge relation. -/
theorem twiceW_eq (t : Tree) : t.twiceW=2*t.wienerIndex :=
  ordered_eq_twice t t.dist (metric_symmetric t) (metric_self t)

theorem maximises_wiener_iff (t : Tree) : t.Maximises ↔
    ∀ u : Tree, u.order=t.order → u.diameter=t.diameter → u.wienerIndex ≤ t.wienerIndex := by
  unfold Maximises
  constructor
  · intro mx u ho hd
    have b := mx u ho hd
    rw [twiceW_eq,twiceW_eq] at b; omega
  · intro mx u ho hd
    have b := mx u ho hd
    rw [twiceW_eq,twiceW_eq]; omega

/-- Bijection preserving edges in both directions, without any prior
assumption about path lengths. -/
structure GraphIso (a b : Tree) where
  f : a.Vertex → b.Vertex
  g : b.Vertex → a.Vertex
  gf : ∀ x, g (f x)=x
  fg : ∀ y, f (g y)=y
  edges : ∀ x y, a.Adj x y ↔ b.Adj (f x) (f y)

private theorem mapWalk {t u : Tree} (f : t.Vertex → u.Vertex)
    (ok : ∀ x y, t.Adj x y → u.Adj (f x) (f y)) {x y n}
    (w : EdgeWalk t x y n) : EdgeWalk u (f x) (f y) n := by
  induction w with
  | nil => apply EdgeWalk.nil
  | step e _ ih => exact EdgeWalk.step (ok _ _ e) ih

theorem iso_iff_graph_iso (a b : Tree) : Nonempty (Iso a b) ↔ Nonempty (GraphIso a b) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.toFun,e.invFun,e.left_inv,e.right_inv,fun x y=>by
      rw [adj_iff_dist_one,adj_iff_dist_one,e.isometry]⟩⟩
  · rintro ⟨e⟩
    refine ⟨⟨e.f,e.g,e.gf,e.fg,?_⟩⟩
    intro x y
    have forward := (mapWalk e.f (fun v w=>(e.edges v w).mp) (shortest_walk a x y)).lower
    have backEdges (v w : b.Vertex) (q : b.Adj v w) : a.Adj (e.g v) (e.g w) :=
      (e.edges _ _).mpr (by simpa [e.fg] using q)
    have backward := (mapWalk e.g backEdges (shortest_walk b (e.f x) (e.f y))).lower
    rw [e.gf,e.gf] at backward
    exact Int.le_antisymm backward forward

end Wiener.Trees.Tree
