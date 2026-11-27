import Wiener.Diameter

namespace Wiener.Trees.Tree

/-- A distance-preserving bijection on actual vertices. The root and the
construction order play no role in this definition. -/
structure Iso (t u : Tree) where
  toFun : t.Vertex → u.Vertex
  invFun : u.Vertex → t.Vertex
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  isometry : ∀ x y, t.dist x y = u.dist (toFun x) (toFun y)

theorem total_swap (t u : Tree) (f : t.Vertex → u.Vertex → Int) :
    t.total (fun x => u.total (fun y => f x y)) =
      u.total (fun y => t.total (fun x => f x y)) := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    simp only [total]; rw [hl, hr, total_add]

private theorem singleton_total (t : Tree) (x : t.Vertex) (c : Int) :
    (by classical exact t.total (fun y => if y=x then c else 0)) = c := by
  classical
  induction t with
  | point => cases x; simp [total]
  | join l r hl hr =>
    cases x with
    | inl x =>
      simp [total,total_const]
      apply Eq.trans _ (hl x)
      congr 1; funext y
      by_cases h : y=x <;> simp [h] <;> grind
    | inr x =>
      simp [total,total_const]
      apply Eq.trans _ (hr x)
      congr 1; funext y
      by_cases h : y=x <;> simp [h] <;> grind

theorem Iso.transport {t u : Tree} (e : Iso t u) (H : u.Vertex → Int) :
    t.total (fun x => H (e.toFun x)) = u.total H := by
  classical
  let block := fun (x : t.Vertex) (y : u.Vertex) => if y=e.toFun x then H y else 0
  have rows (x : t.Vertex) : u.total (block x) = H (e.toFun x) := by
    have eq : block x = fun y => if y=e.toFun x then H (e.toFun x) else 0 := by
      funext y; by_cases h : y=e.toFun x <;> simp [block,h]
    rw [eq]; apply singleton_total
  have columns (y : u.Vertex) : t.total (fun x => block x y) = H y := by
    have char (x : t.Vertex) : (y=e.toFun x) ↔ x=e.invFun y := by
      constructor
      · rintro rfl; exact (e.left_inv x).symm
      · rintro rfl; exact (e.right_inv y).symm
    simpa only [block,char] using singleton_total t (e.invFun y) (H y)
  have swap := total_swap t u block
  simpa only [rows,columns] using swap

def atDepth (t : Tree) (z : Int) : Int :=
  t.total (fun x => if t.depth x=z then 1 else 0)

def pairCount (t : Tree) (d : Int) : Int :=
  t.total (fun x => t.total (fun y => if t.dist x y=d then 1 else 0))

theorem Iso.pairCount_eq {t u : Tree} (e : Iso t u) (d : Int) :
    t.pairCount d = u.pairCount d := by
  unfold pairCount
  simp only [e.isometry]
  have inner (x : t.Vertex) := e.transport (fun y => if u.dist (e.toFun x) y=d then 1 else 0)
  simp only [inner]
  exact e.transport (fun a => u.total (fun b => if u.dist a b=d then 1 else 0))

theorem total_nonneg (t : Tree) (f : t.Vertex → Int) (h : ∀ x, 0 ≤ f x) : 0 ≤ t.total f := by
  induction t with
  | point => exact h ()
  | join l r hl hr => exact Int.add_nonneg (hl _ (fun x => h (.inl x))) (hr _ (fun y => h (.inr y)))

theorem total_ge_term (t : Tree) (f : t.Vertex → Int) (h : ∀ x, 0 ≤ f x) (x : t.Vertex) :
    f x ≤ t.total f := by
  induction t with
  | point => cases x; exact Int.le_refl _
  | join l r hl hr =>
    cases x with
    | inl x =>
      have := hl _ (fun x => h (.inl x)) x
      have := total_nonneg r _ (fun y => h (.inr y))
      simp only [total]; omega
    | inr y =>
      have := hr _ (fun y => h (.inr y)) y
      have := total_nonneg l _ (fun x => h (.inl x))
      simp only [total]; omega

theorem top_count_pos (t : Tree) : 0 < t.atDepth t.height := by
  obtain ⟨x,hx⟩ := height_attained t
  have h := total_ge_term t (fun z => if t.depth z=t.height then 1 else 0)
    (fun z => by by_cases h : t.depth z=t.height <;> simp [h]) x
  simpa [hx,atDepth,Int.lt_iff_add_one_le] using h

theorem pairCount_above (t : Tree) (d : Int) (h : t.diameter < d) : t.pairCount d=0 := by
  have never (x y : t.Vertex) : t.dist x y ≠ d := by have := diameter_bound t x y; omega
  simp [pairCount,never,total_const]

private theorem cross_pairs (l r : Tree) :
    l.total (fun x => r.total (fun y =>
      if l.depth x+1+r.depth y=l.height+1+r.height then 1 else 0)) =
      l.atDepth l.height * r.atDepth r.height := by
  have inner (x : l.Vertex) : r.total (fun y =>
      if l.depth x+1+r.depth y=l.height+1+r.height then 1 else 0) =
      (if l.depth x=l.height then 1 else 0)* r.atDepth r.height := by
    by_cases hx : l.depth x=l.height
    · simp [hx,atDepth]
    · have none (y : r.Vertex) : l.depth x+1+r.depth y ≠ l.height+1+r.height := by
        have := height_bound l x; have := height_bound r y; omega
      simp [hx,none,total_const]
  simp only [inner,total_mul,atDepth]

theorem pairCount_cross (l r : Tree) (d : Int) (hd : d=l.height+1+r.height) :
    (join l r).pairCount d = l.pairCount d + r.pairCount d +
      2*l.atDepth l.height*r.atDepth r.height := by
  change l.total (fun x => l.total (fun y => if l.dist x y=d then 1 else 0) +
      r.total (fun y => if l.depth x+1+r.depth y=d then 1 else 0)) +
    r.total (fun x => l.total (fun y => if r.depth x+1+l.depth y=d then 1 else 0) +
      r.total (fun y => if r.dist x y=d then 1 else 0)) = _
  rw [total_add,total_add]
  have rev : d=r.height+1+l.height := by omega
  have c₁ := cross_pairs l r; rw [←hd] at c₁
  have c₂ := cross_pairs r l; rw [←rev] at c₂
  rw [c₁,c₂]
  change l.pairCount d + _ + (_ + r.pairCount d) = _
  grind

end Wiener.Trees.Tree
