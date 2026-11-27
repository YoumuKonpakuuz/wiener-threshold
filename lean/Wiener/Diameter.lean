import Wiener.Trees

namespace Wiener.Trees.Tree

def height : Tree → Int
  | .point => 0
  | .join l r => max l.height (1+r.height)

def diameter : Tree → Int
  | .point => 0
  | .join l r => max (max l.diameter r.diameter) (l.height+1+r.height)

theorem height_bound (t : Tree) (x : t.Vertex) : t.depth x ≤ t.height := by
  induction t with
  | point => exact Int.le_refl _
  | join l r hl hr =>
    cases x with
    | inl x => have := hl x; simp only [depth, height]; omega
    | inr x => have := hr x; simp only [depth, height]; omega

theorem height_attained (t : Tree) : ∃ x, t.depth x = t.height := by
  induction t with
  | point => exact ⟨(), rfl⟩
  | join l r hl hr =>
    obtain ⟨x,hx⟩ := hl
    obtain ⟨y,hy⟩ := hr
    by_cases h : l.height ≥ 1+r.height
    · exact ⟨.inl x, by simp [depth,height,hx,Int.max_eq_left h]⟩
    · exact ⟨.inr y, by simp only [depth,height,hy]; omega⟩

theorem diameter_bound (t : Tree) (x y : t.Vertex) : t.dist x y ≤ t.diameter := by
  induction t with
  | point => exact Int.le_refl _
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y with
      | inl y => have := hl x y; simp only [diameter,dist]; omega
      | inr y =>
        have := height_bound l x; have := height_bound r y
        simp only [diameter,dist]; omega
    | inr x =>
      cases y with
      | inr y => have := hr x y; simp only [diameter,dist]; omega
      | inl y =>
        have := height_bound r x; have := height_bound l y
        simp only [diameter,dist]; omega

theorem diameter_attained (t : Tree) : ∃ x y, t.dist x y = t.diameter := by
  induction t with
  | point => exact ⟨(), (), rfl⟩
  | join l r hl hr =>
    by_cases h : max l.diameter r.diameter ≤ l.height+1+r.height
    · obtain ⟨x,hx⟩ := height_attained l
      obtain ⟨y,hy⟩ := height_attained r
      exact ⟨.inl x,.inr y,by simp only [diameter,dist,hx,hy]; omega⟩
    · by_cases q : r.diameter ≤ l.diameter
      · obtain ⟨x,y,hd⟩ := hl
        exact ⟨.inl x,.inl y,by simp only [diameter,dist,hd]; omega⟩
      · obtain ⟨x,y,hd⟩ := hr
        exact ⟨.inr x,.inr y,by simp only [diameter,dist,hd]; omega⟩

theorem height_nonneg (t : Tree) : 0 ≤ t.height := by
  induction t with
  | point => decide
  | join l r hl hr => simp only [height]; omega

@[simp] theorem height_star_succ (n : Nat) : (star (n+1)).height = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [star,height] at *; omega

theorem star_diameter_le (n : Nat) : (star n).diameter ≤ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : (star n).height ≤ 1 := by
      cases n with
      | zero => decide
      | succ n => rw [height_star_succ]; decide
    change max (max (star n).diameter 0) ((star n).height+1+0) ≤ 2
    omega

/-- Splitting a depth-two end preserves the true maximum distance whenever
the exterior has height at least two. This includes every double broom of
diameter at least four with the split based at its second path vertex. -/
theorem split_preserves_diameter (t : Tree) (p q : Nat)
    (hp : 0 < p) (hq : 0 < q) (ht : 2 ≤ t.height) :
    (unsplit t p q).diameter = (split t p q).diameter := by
  have hm := star_diameter_le (p+q+1)
  have hp' := star_diameter_le p
  have hq' := star_diameter_le q
  obtain ⟨i, rfl⟩ : ∃ i, p = i+1 := ⟨p-1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, q = j+1 := ⟨q-1, by omega⟩
  simp only [unsplit,split,diameter,height,height_star_succ]
  omega

theorem order_pos (t : Tree) : 0 < t.order := by
  induction t with
  | point => decide
  | join l r hl hr => rw [order_join]; omega

theorem height_order (t : Tree) : t.height ≤ t.order - 1 := by
  induction t with
  | point => decide
  | join l r hl hr =>
    have := order_pos l; have := order_pos r
    simp only [height,order_join]; omega

theorem diameter_order (t : Tree) : t.diameter ≤ t.order - 1 := by
  induction t with
  | point => decide
  | join l r hl hr =>
    have := height_order l; have := height_order r
    have := order_pos l; have := order_pos r
    simp only [diameter,order_join]; omega

end Wiener.Trees.Tree
