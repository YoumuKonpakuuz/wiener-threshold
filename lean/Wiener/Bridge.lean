import Wiener.Graph
import Wiener.Metric

namespace Wiener.Trees.Tree

/-- Attach a leaf at any chosen vertex, retaining the original root. -/
def attachAt : (t : Tree) → t.Vertex → Tree
  | .point, _ => point.join point
  | .join l r, .inl x => (attachAt l x).join r
  | .join l r, .inr x => l.join (attachAt r x)

def oldVertex : (t : Tree) → (x : t.Vertex) → t.Vertex → (attachAt t x).Vertex
  | .point, _, _ => .inl ()
  | .join l _, .inl x, .inl y => .inl (oldVertex l x y)
  | .join _ _, .inl _, .inr y => .inr y
  | .join _ _, .inr _, .inl y => .inl y
  | .join _ r, .inr x, .inr y => .inr (oldVertex r x y)

def newVertex : (t : Tree) → (x : t.Vertex) → (attachAt t x).Vertex
  | .point, _ => .inr ()
  | .join l _, .inl x => .inl (newVertex l x)
  | .join _ r, .inr x => .inr (newVertex r x)

def forgetLeaf : (t : Tree) → (x : t.Vertex) → (attachAt t x).Vertex → Option t.Vertex
  | .point, _, .inl _ => some ()
  | .point, _, .inr _ => none
  | .join l _, .inl x, .inl y => (forgetLeaf l x y).map Sum.inl
  | .join _ _, .inl _, .inr y => some (.inr y)
  | .join _ _, .inr _, .inl y => some (.inl y)
  | .join _ r, .inr x, .inr y => (forgetLeaf r x y).map Sum.inr

theorem forget_old (t : Tree) (x y : t.Vertex) : forgetLeaf t x (oldVertex t x y)=some y := by
  induction t with
  | point => cases y; rfl
  | join l r hl hr => cases x <;> cases y <;> simp [forgetLeaf,oldVertex,hl,hr]

theorem forget_new (t : Tree) (x : t.Vertex) : forgetLeaf t x (newVertex t x)=none := by
  induction t with
  | point => rfl
  | join l r hl hr => cases x <;> simp [forgetLeaf,newVertex,hl,hr]

theorem all_attached (t : Tree) (x : t.Vertex) (z : (attachAt t x).Vertex) :
    z=newVertex t x ∨ ∃ y, z=oldVertex t x y := by
  induction t with
  | point =>
    cases z with
    | inl v => cases v; exact Or.inr ⟨(),rfl⟩
    | inr v => cases v; exact Or.inl rfl
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases z with
      | inl u =>
        rcases hl x u with (eq|⟨y,eq⟩)
        · exact Or.inl (congrArg Sum.inl eq)
        · exact Or.inr ⟨.inl y,congrArg Sum.inl eq⟩
      | inr y => exact Or.inr ⟨.inr y,rfl⟩
    | inr x =>
      cases z with
      | inl y => exact Or.inr ⟨.inl y,rfl⟩
      | inr u =>
        rcases hr x u with (eq|⟨y,eq⟩)
        · exact Or.inl (congrArg Sum.inr eq)
        · exact Or.inr ⟨.inr y,congrArg Sum.inr eq⟩

theorem attach_depth (t : Tree) (x y : t.Vertex) :
    (attachAt t x).depth (oldVertex t x y)=t.depth y ∧
    (attachAt t x).depth (newVertex t x)=t.depth x+1 := by
  induction t with
  | point => exact ⟨rfl,rfl⟩
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hl x y
      | inr y => exact ⟨rfl,(hl x x).2⟩
    | inr x =>
      cases y with
      | inl y =>
        have := (hr x x).2; simp only [attachAt,oldVertex,newVertex,depth]; exact ⟨True.intro,by omega⟩
      | inr y =>
        have := hr x y; simp only [attachAt,oldVertex,newVertex,depth]; omega

theorem attach_dist_old (t : Tree) (x y z : t.Vertex) :
    (attachAt t x).dist (oldVertex t x y) (oldVertex t x z)=t.dist y z := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y <;> cases z <;> simp [attachAt,oldVertex,dist,hl,(attach_depth l x _).1]
    | inr x =>
      cases y <;> cases z <;> simp [attachAt,oldVertex,dist,hr,(attach_depth r x _).1]

theorem attach_dist_new (t : Tree) (x y : t.Vertex) :
    (attachAt t x).dist (newVertex t x) (oldVertex t x y) = t.dist x y+1 ∧
    (attachAt t x).dist (oldVertex t x y) (newVertex t x) = t.dist y x+1 := by
  induction t with
  | point => exact ⟨rfl,rfl⟩
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hl x y
      | inr y =>
        have := (attach_depth l x x).2
        simp only [attachAt,oldVertex,newVertex,dist]; omega
    | inr x =>
      cases y with
      | inr y => exact hr x y
      | inl y =>
        have := (attach_depth r x x).2
        simp only [attachAt,oldVertex,newVertex,dist]; omega

end Wiener.Trees.Tree

namespace Wiener.Finite
open Wiener.Trees.Tree

/-- Every increasingly labelled finite tree maps to the main theorem's
tree universe by an explicit bijection preserving its shortest paths. -/
structure Realisation {n : Nat} (s : Tree n) where
  graph : Wiener.Trees.Tree
  f : Vertex n → graph.Vertex
  g : graph.Vertex → Vertex n
  gf : ∀ x, g (f x)=x
  fg : ∀ y, f (g y)=y
  metric : ∀ x y, graph.dist (f x) (f y)=(dist s x y : Int)

private def Realisation.sprout {n : Nat} {s : Tree n} (R : Realisation s) (p : Vertex n) :
    Realisation (.sprout s p) where
  graph := attachAt R.graph (R.f p)
  f := fun | none=>newVertex R.graph (R.f p) | some x=>oldVertex R.graph (R.f p) (R.f x)
  g := fun y=>(forgetLeaf R.graph (R.f p) y).map R.g
  gf x := by cases x <;> simp [forget_new,forget_old,R.gf]
  fg y := by
    rcases all_attached R.graph (R.f p) y with (rfl|⟨x,rfl⟩)
    · simp [forget_new]
    · simp [forget_old,R.fg]
  metric x y := by
    cases x with
    | none =>
      cases y with
      | none => simp [metric_self,dist]
      | some y => simp [dist,(attach_dist_new R.graph (R.f p) (R.f y)).1,R.metric]
    | some x =>
      cases y with
      | none => simp [dist,(attach_dist_new R.graph (R.f p) (R.f x)).2,R.metric]
      | some y => simp [dist,attach_dist_old,R.metric]

def realise : {n : Nat} → (s : Tree n) → Realisation s
  | _, .root => ⟨.point,fun _=>(),fun _=>(),fun _=>rfl,fun _=>rfl,fun _ _=>rfl⟩
  | _, .sprout s p => (realise s).sprout p

end Wiener.Finite
