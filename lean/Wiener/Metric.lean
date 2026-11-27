import Wiener.Leaves

namespace Wiener.Trees.Tree

def root : (t : Tree) → t.Vertex
  | .point => ()
  | .join l _ => .inl l.root

/-- The finite graph itself: retain the old edges and insert precisely
one undirected edge, between the roots of the two disjoint components. -/
def Adj : (t : Tree) → t.Vertex → t.Vertex → Prop
  | .point, _, _ => False
  | .join l _, .inl x, .inl y => l.Adj x y
  | .join _ r, .inr x, .inr y => r.Adj x y
  | .join l r, .inl x, .inr y => x=l.root ∧ y=r.root
  | .join l r, .inr x, .inl y => x=r.root ∧ y=l.root

@[simp] theorem root_depth (t : Tree) : t.depth t.root=0 := by induction t <;> simp_all [root,depth]

theorem depth_zero (t : Tree) (x : t.Vertex) : t.depth x=0 ↔ x=t.root := by
  induction t with
  | point => cases x; simp [root,depth]
  | join l r hl hr =>
    cases x with
    | inl x => simp [depth,root,hl]; grind
    | inr x =>
      have := Wiener.Reroot.depth_nonnegative r x
      simp [root,depth]; omega

theorem dist_root (t : Tree) (x : t.Vertex) : t.dist x t.root=t.depth x ∧ t.dist t.root x=t.depth x := by
  induction t with
  | point => exact ⟨rfl,rfl⟩
  | join l r hl hr =>
    cases x with
    | inl x => exact hl x
    | inr y => simp [root,depth,dist]; omega

theorem metric_self (t : Tree) (x : t.Vertex) : t.dist x x=0 := by
  induction t with
  | point => rfl
  | join l r hl hr => cases x with | inl x => exact hl x | inr y => exact hr y

theorem metric_via_root (t : Tree) (x y : t.Vertex) :
    t.dist x y ≤ t.depth x + t.depth y ∧ t.depth x ≤ t.dist x y + t.depth y ∧
      t.depth y ≤ t.dist x y+t.depth x := by
  induction t with
  | point => simp [dist,depth]
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hl x y
      | inr y =>
        have := Wiener.Reroot.depth_nonnegative l x; have := Wiener.Reroot.depth_nonnegative r y
        simp only [depth,dist]; omega
    | inr x =>
      cases y with
      | inl y =>
        have := Wiener.Reroot.depth_nonnegative r x; have := Wiener.Reroot.depth_nonnegative l y
        simp only [depth,dist]; omega
      | inr y => have := hr x y; simp only [depth,dist]; omega

theorem metric_triangle (t : Tree) (x y z : t.Vertex) : t.dist x z≤t.dist x y+t.dist y z := by
  induction t with
  | point => simp [dist]
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        cases z with
        | inl z => exact hl x y z
        | inr z => have := metric_via_root l x y; simp only [dist]; omega
      | inr y =>
        cases z with
        | inl z =>
          have := metric_via_root l x z; have := Wiener.Reroot.depth_nonnegative r y
          simp only [dist]; omega
        | inr z => have := metric_via_root r y z; simp only [dist]; omega
    | inr x =>
      cases y with
      | inr y =>
        cases z with
        | inr z => exact hr x y z
        | inl z => have := metric_via_root r x y; simp only [dist]; omega
      | inl y =>
        cases z with
        | inr z =>
          have := metric_via_root r x z; have := Wiener.Reroot.depth_nonnegative l y
          simp only [dist]; omega
        | inl z => have := metric_via_root l y z; simp only [dist]; omega

theorem adj_iff_dist_one (t : Tree) (x y : t.Vertex) : t.Adj x y ↔ t.dist x y=1 := by
  induction t with
  | point => simp [Adj,dist]
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hl x y
      | inr y =>
        have := Wiener.Reroot.depth_nonnegative l x; have := Wiener.Reroot.depth_nonnegative r y
        simp only [Adj,dist,←depth_zero]; omega
    | inr x =>
      cases y with
      | inr y => exact hr x y
      | inl y =>
        have := Wiener.Reroot.depth_nonnegative r x; have := Wiener.Reroot.depth_nonnegative l y
        simp only [Adj,dist,←depth_zero]; omega

inductive EdgeWalk (t : Tree) : t.Vertex → t.Vertex → Int → Prop where
  | nil (x) : EdgeWalk t x x 0
  | step {x y z n} : t.Adj x y → EdgeWalk t y z n → EdgeWalk t x z (1+n)

theorem EdgeWalk.append {t : Tree} {x y z : t.Vertex} {m n}
    (a : EdgeWalk t x y m) (b : EdgeWalk t y z n) : EdgeWalk t x z (m+n) := by
  induction a with
  | nil => simpa using b
  | step e w ih => simpa only [Int.add_assoc] using EdgeWalk.step e (ih b)

private theorem liftWalk {t u : Tree} (f : t.Vertex → u.Vertex)
    (edge : ∀ x y, t.Adj x y → u.Adj (f x) (f y)) {x y n}
    (w : EdgeWalk t x y n) : EdgeWalk u (f x) (f y) n := by
  induction w with
  | nil => apply EdgeWalk.nil
  | step e _ ih => exact EdgeWalk.step (edge _ _ e) ih

theorem shortest_walk (t : Tree) (x y : t.Vertex) : EdgeWalk t x y (t.dist x y) := by
  induction t with
  | point => cases x; cases y; apply EdgeWalk.nil
  | join l r hl hr =>
    have left {x y n} (w : EdgeWalk l x y n) : EdgeWalk (l.join r) (.inl x) (.inl y) n :=
      liftWalk (t:=l) (u:=l.join r) Sum.inl (fun _ _ e=>e) w
    have right {x y n} (w : EdgeWalk r x y n) : EdgeWalk (l.join r) (.inr x) (.inr y) n :=
      liftWalk (t:=r) (u:=l.join r) Sum.inr (fun _ _ e=>e) w
    cases x with
    | inl x =>
      cases y with
      | inl y => exact left (hl x y)
      | inr y =>
        have bridge : (l.join r).Adj (.inl l.root) (.inr r.root) := ⟨rfl,rfl⟩
        have walk := (left (hl x l.root)).append (.step bridge (right (hr r.root y)))
        simpa only [dist,(dist_root l x).1,(dist_root r y).2,Int.add_assoc] using walk
    | inr x =>
      cases y with
      | inr y => exact right (hr x y)
      | inl y =>
        have bridge : (l.join r).Adj (.inr r.root) (.inl l.root) := ⟨rfl,rfl⟩
        have walk := (right (hr x r.root)).append (.step bridge (left (hl l.root y)))
        simpa only [dist,(dist_root r x).1,(dist_root l y).2,Int.add_assoc] using walk

theorem EdgeWalk.lower {t : Tree} {x y : t.Vertex} {n : Int} (w : EdgeWalk t x y n) :
    t.dist x y≤n := by
  induction w with
  | nil => rw [metric_self]; exact Int.le_refl _
  | @step x y z n e _ ih =>
    have := (adj_iff_dist_one t x y).mp e
    have := metric_triangle t x y z
    omega

/-- The distance summed by the main theorem is exactly the shortest
walk length in the independently defined undirected edge relation. -/
theorem graph_distance (t : Tree) (x y : t.Vertex) :
    EdgeWalk t x y (t.dist x y) ∧ ∀ n, EdgeWalk t x y n → t.dist x y≤n :=
  ⟨shortest_walk t x y,fun _ w=>w.lower⟩

end Wiener.Trees.Tree
