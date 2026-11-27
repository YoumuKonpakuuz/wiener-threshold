import Wiener.Reroot

namespace Wiener.Reroot
open Wiener.Trees Wiener.Trees.Tree

theorem depth_nonnegative (t : Tree) (x : t.Vertex) : 0 ≤ t.depth x := by
  induction t with
  | point => exact Int.le_refl _
  | join l r hl hr =>
    cases x with
    | inl u => exact hl u
    | inr u => have := hr u; simp only [depth]; omega

/-- There is exactly one vertex at distance zero from the root. -/
theorem root_count (t : Tree) :
    t.total (fun y => if t.depth y = 0 then 1 else 0) = 1 := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    have f : (fun y => if 1+r.depth y=0 then (1:Int) else 0) = (fun _ => 0) := by
      funext y
      have h := depth_nonnegative r y
      split <;> omega
    simp only [total,depth,hl,f,total_const,Int.mul_zero,Int.add_zero]

private theorem count_across (r : Tree) (d : Int) (hd : 0 ≤ d) :
    r.total (fun y => if d+1+r.depth y = 1 then 1 else 0) =
      if d=0 then 1 else 0 := by
  by_cases h : d=0
  · subst d
    have f : (fun y => if 0+1+r.depth y=1 then (1:Int) else 0) =
      (fun y => if r.depth y=0 then 1 else 0) := by
      funext y
      split <;> split <;> omega
    rw [f, root_count]
    decide
  · have f : (fun y => if d+1+r.depth y=1 then (1:Int) else 0) = (fun _ => 0) := by
      funext y
      have hh := depth_nonnegative r y
      split <;> omega
    simp [f,h,total_const]

def neighbours (t : Tree) (x : t.Vertex) :=
  t.total (fun y => if t.dist x y = 1 then 1 else 0)

/-- The recursive degree agrees with counting all other vertices at
distance exactly one, with each vertex counted once. -/
theorem neighbours_eq_degree (t : Tree) (x : t.Vertex) :
    neighbours t x = (degree t x : Int) := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    cases x with
    | inl x =>
      change neighbours l x + r.total (fun y => if l.depth x+1+r.depth y=1 then 1 else 0) = _
      rw [hl, count_across _ _ (depth_nonnegative l x)]
      simp only [degree,Int.natCast_add]
      split <;> simp
    | inr x =>
      change l.total (fun y => if r.depth x+1+l.depth y=1 then 1 else 0) + neighbours r x = _
      rw [hr, count_across _ _ (depth_nonnegative r x)]
      simp only [degree,Int.natCast_add]
      split <;> simp <;> omega

/-- Every vertex with exactly one neighbour in a globally maximising
tree has an actual witness at the maximum distance. No structural
decomposition or eccentricity hypothesis is required. -/
theorem peripheral_leaf (t : Tree) (hm : t.Maximises) (x : t.Vertex)
    (h : neighbours t x = 1) : ∃ y, t.dist x y = t.diameter := by
  rw [neighbours_eq_degree] at h
  exact every_leaf_is_peripheral t hm x (by omega)

end Wiener.Reroot
