import Wiener.EndCheck
import Wiener.SimpleEnds

namespace Wiener.Exceptions
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

deriving instance DecidableEq for Wiener.Trees.Tree

/-- A deterministic sorting key for the *order* of children. Equality is
always tested on the whole sorted tree; correctness never assumes injectivity
of this key. -/
private def key : Tree → Nat
  | .point => 1
  | .join a b => (37*key a+127*key b+23)%131071

private def insertChild (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y::ys => if key x ≤ key y then x::y::ys else y::insertChild x ys

private def normChildren : Tree → List Tree
  | .point => []
  | .join a b => insertChild (plant id (normChildren b)) (normChildren a)

def normalized (t : Tree) := plant id (normChildren t)

private noncomputable def insert_iso (x : Tree) (xs : List Tree) :
    RootIso ((plant id xs).join x) (plant id (insertChild x xs)) := by
  induction xs with
  | nil => exact RootIso.refl _
  | cons y ys ih =>
    by_cases c : key x ≤ key y
    · simp only [insertChild,if_pos c]; exact RootIso.refl _
    · simp only [insertChild,if_neg c]
      exact (siblings (plant id ys) y x).trans (ih.join (RootIso.refl y))

noncomputable def normalized_iso (t : Tree) : RootIso t (normalized t) := by
  induction t with
  | point => exact RootIso.refl _
  | join a b ia ib => exact (ia.join ib).trans (insert_iso _ _)

def shapeMatch (left right t : Tree) : Bool :=
  decide (normalized (left.join right) = normalized t) ||
  decide (normalized (right.join left) = normalized t)

theorem matches_iso (l r t : Tree) (hm : shapeMatch l r t=true) : Nonempty (Iso (l.join r) t) := by
  simp only [shapeMatch,Bool.or_eq_true,decide_eq_true_eq] at hm
  have same (a : Tree) (c : normalized a=normalized t) : Iso a t :=
    ((normalized_iso a).toIso.trans (c ▸ (normalized_iso t).toIso.symm : Iso (normalized a) t))
  rcases hm with direct | flip
  · exact ⟨same _ direct⟩
  · exact ⟨(edgeSwap l r).trans (same _ flip)⟩

private def S := Tree.star
private def U := extendStem
private def node := plant (id : Tree → Tree)

/-- Appendix codes. `node` represents a root with the displayed children;
`U q` adds q successive unary roots; `join` glues the central edge. -/
def winners : Nat → Nat → List Tree
  | 6,4 => [node [S 2,S 2,S 2]]
  | 6,5 => [(U 1 (S 2)).join (node [S 2,S 2]), (U 1 (S 3)).join (node [S 1,S 2])]
  | 6,6 => [node [U 1 (S 1),U 1 (S 2),U 1 (S 2)]]
  | 6,7 => [(U 2 (S 2)).join (node [U 1 (S 1),U 1 (S 2)]),
    (U 2 (S 3)).join (U 1 (node [S 1,S 2])), (U 2 (S 3)).join (U 2 (S 4))]
  | 7,4 => [node [S 2,S 2,S 3]]
  | 7,5 => [(U 1 (S 3)).join (node [S 2,S 2])]
  | 7,6 => [node [U 1 (S 2),U 1 (S 2),U 1 (S 2)]]
  | 7,7 => [(U 2 (S 2)).join (node [U 1 (S 2),U 1 (S 2)])]
  | 7,8 => [node [U 2 (S 1),U 2 (S 2),U 2 (S 2)]]
  | 8,4 => [node [S 2,S 3,S 3]]
  | 8,5 => [(U 1 (S 3)).join (node [S 2,S 3]), (node [S 1,S 2]).join (node [S 2,S 2]),
    (U 1 (S 4)).join (node [S 2,S 2])]
  | 8,6 => [node [U 1 (S 2),U 1 (S 2),U 1 (S 3)]]
  | 8,7 => [(U 2 (S 3)).join (node [U 1 (S 2),U 1 (S 2)])]
  | 8,8 => [node [U 2 (S 2),U 2 (S 2),U 2 (S 2)]]
  | 8,9 => [(U 3 (S 2)).join (node [U 2 (S 2),U 2 (S 2)])]
  | 8,10 => [node [U 3 (S 1),U 3 (S 2),U 3 (S 2)]]
  | 8,11 => [(U 4 (S 4)).join (U 3 (node [S 2,S 2])), (U 4 (S 4)).join (U 4 (S 5))]
  | _,_ => []

def exceptional (k d : Nat) : Prop :=
  (k=6 ∧ 4≤d ∧ d≤7) ∨ (k=7 ∧ 4≤d ∧ d≤8) ∨ (k=8 ∧ 4≤d ∧ d≤11)

def score : Nat → Nat → Int
  | 6,4 => 117 | 6,5 => 160 | 6,6 => 220 | 6,7 => 284
  | 7,4 => 146 | 7,5 => 198 | 7,6 => 270 | 7,7 => 342 | 7,8 => 436
  | 8,4 => 179 | 8,5 => 238 | 8,6 => 322 | 8,7 => 406 | 8,8 => 516
  | 8,9 => 624 | 8,10 => 759 | 8,11 => 912 | _,_ => 0

end Wiener.Exceptions
