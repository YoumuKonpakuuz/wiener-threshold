import Wiener.Ends

/-! Characterisation of the uniform-depth ends inside the metric tree type.
`RootedLeaf` means a vertex without children: the isolated root is included.
The reconstruction preserves the actual ordered tree, hence also its metric. -/

namespace Wiener.Ends

open Wiener.Trees

def IsRoot : (t : Tree) → t.Vertex → Prop
  | .point, _ => True
  | .join l _, .inl x => IsRoot l x
  | .join _ _, .inr _ => False

def RootedLeaf : (t : Tree) → t.Vertex → Prop
  | .point, _ => True
  | .join l _, .inl x => RootedLeaf l x ∧ ¬ IsRoot l x
  | .join _ r, .inr x => RootedLeaf r x

def Uniform (t : Tree) (h : Nat) : Prop :=
  ∀ x, RootedLeaf t x → t.depth x = (h : Int)

theorem exists_rooted_leaf (t : Tree) : ∃ x, RootedLeaf t x := by
  induction t with
  | point => exact ⟨(),True.intro⟩
  | join l r _ ih => obtain ⟨x,hx⟩ := ih; exact ⟨Sum.inr x,hx⟩

theorem root_not_leaf {l r : Tree} (x : (l.join r).Vertex) (hx : RootedLeaf (l.join r) x) :
    ¬ IsRoot (l.join r) x := by
  cases x with
  | inl x => exact hx.2
  | inr x => exact id

private theorem depth_nat (t : Tree) (x : t.Vertex) : 0 ≤ t.depth x := by
  induction t with
  | point => exact Int.le_refl _
  | join l r hl hr =>
    cases x with
    | inl x => exact hl x
    | inr x => have := hr x; change 0 ≤ 1+r.depth x; omega

private theorem uniform_join {l r : Tree} {h : Nat}
    (hl : l = .point ∨ Uniform l (h+1)) (hr : Uniform r h) : Uniform (l.join r) (h+1) := by
  intro x hx
  cases x with
  | inl x =>
    rcases hl with rfl | hl
    · exact False.elim (hx.2 True.intro)
    · exact hl x hx.1
  | inr x =>
    have := hr x hx
    change 1+r.depth x = _
    omega

private theorem uniform_plant {α : Type} (f : α → Tree) (h : Nat) (hf : ∀ x, Uniform (f x) h)
    (x : α) (xs : List α) : Uniform (plant f (x::xs)) (h+1) := by
  induction xs generalizing x with
  | nil => exact uniform_join (.inl rfl) (hf x)
  | cons y ys ih => exact uniform_join (.inr (ih y)) (hf x)

theorem toTree_uniform (h : Nat) (e : End h) : Uniform (toTree h e) h := by
  induction h with
  | zero => intro x hx; rfl
  | succ h ih => obtain ⟨x,xs⟩ := e; exact uniform_plant _ h ih x xs

theorem uniform_to_end (t : Tree) (h : Nat) (hu : Uniform t h) : ∃ e : End h, toTree h e = t := by
  induction t generalizing h with
  | point =>
    have hh := hu () True.intro
    change 0 = (h : Int) at hh
    have z : h=0 := by omega
    subst h
    exact ⟨(),rfl⟩
  | join l r il ir =>
    obtain ⟨x,hx⟩ := exists_rooted_leaf r
    have hh := hu (Sum.inr x) hx
    change 1 + r.depth x = _ at hh
    have dep := depth_nat r x
    obtain ⟨j,rfl⟩ : ∃ j, h=j+1 := ⟨h-1,by omega⟩
    have right : Uniform r j := by
      intro y hy
      have fact := hu (Sum.inr y) hy
      change 1 + r.depth y = _ at fact
      omega
    obtain ⟨e,he⟩ := ir j right
    cases l with
    | point => exact ⟨(e,[]),by change Tree.join .point (toTree j e) = _; rw [he]⟩
    | join l₁ l₂ =>
      have left : Uniform (l₁.join l₂) (j+1) := by
        intro y hy
        exact hu (Sum.inl y) ⟨hy,root_not_leaf y hy⟩
      obtain ⟨⟨a,as⟩,hprev⟩ := il (j+1) left
      refine ⟨(e,a::as),?_⟩
      change (toTree (j+1) (a,as)).join (toTree j e) = _
      rw [hprev,he]

theorem uniform_iff_end (t : Tree) (h : Nat) : Uniform t h ↔ ∃ e : End h, toTree h e = t := by
  constructor
  · exact uniform_to_end t h
  · rintro ⟨e,rfl⟩; exact toTree_uniform h e

end Wiener.Ends
