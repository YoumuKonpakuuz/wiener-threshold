import Wiener.Fork
import Wiener.Merge
import Wiener.Diameter

/-! An end of height `h` has all leaves exactly `h` edges from its
root. Each internal vertex has a first child and an arbitrary finite list
of further children. This is an ordered encoding; the structural claims
hold independently of the order used. -/

namespace Wiener.Ends

open Wiener.Trees

def End : Nat → Type
  | 0 => Unit
  | h+1 => End h × List (End h)

def size : (h : Nat) → End h → Nat
  | 0, _ => 1
  | h+1, (head,tail) => 1 + size h head + (tail.map (size h)).sum

theorem size_pos (h : Nat) (e : End h) : 0 < size h e := by
  cases h with
  | zero => exact Nat.zero_lt_one
  | succ h => cases e; simp [size]; omega

def plant {α : Type} (f : α → Tree) : List α → Tree
  | [] => .point
  | a::as => (plant f as).join (f a)

def toTree : (h : Nat) → End h → Tree
  | 0, _ => .point
  | h+1, (head,tail) => plant (toTree h) (head::tail)

private theorem plant_order {α : Type} (f : α → Tree) (v : α → Nat)
    (hv : ∀ x, (f x).order = (v x : Int)) (xs : List α) :
    (plant f xs).order = 1+((xs.map v).sum : Nat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [plant, Tree.order_join, List.map_cons, List.sum_cons, ih, hv,
      Int.natCast_add]
    omega

theorem order_toTree (h : Nat) (e : End h) : (toTree h e).order = (size h e : Int) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨a,as⟩ := e
    simp only [toTree, size, plant_order (toTree h) (size h) ih,
      List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_one]
    omega

private theorem plant_height {α : Type} (f : α → Tree) (h : Nat)
    (hf : ∀ x, (f x).height = (h : Int)) (x : α) (xs : List α) :
    (plant f (x::xs)).height = (h : Int)+1 := by
  induction xs generalizing x with
  | nil => simp only [plant,Tree.height,hf]; omega
  | cons y ys ih =>
    change max (plant f (y::ys)).height (1+(f x).height) = _
    rw [ih, hf]; omega

theorem height_toTree (h : Nat) (e : End h) : (toTree h e).height = (h : Int) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨a,as⟩ := e
    exact plant_height (toTree h) h ih a as

/-- An arm with `u` stem edges above a support with `a+1` leaves. -/
def arm : (u : Nat) → Nat → End (u+1)
  | 0, a => ((), List.replicate a ())
  | u+1, a => (arm u a, [])

private theorem plant_units (xs : List Unit) : plant (toTree 0) xs = Tree.star xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (plant (toTree 0) xs).join .point = (Tree.star xs.length).join .point
    rw [ih]

theorem arm_is_stemStar (u a : Nat) : toTree (u+1) (arm u a) = Tree.stemStar u (a+1) := by
  induction u with
  | zero =>
    change plant (toTree 0) (()::List.replicate a ()) = Tree.star (a+1)
    rw [plant_units]
    simp
  | succ u ih =>
    change Tree.join .point (toTree (u+1) (arm u a)) = Tree.join .point _
    rw [ih]

theorem arm_size (u a : Nat) : size (u+1) (arm u a) = u+a+2 := by
  have h := order_toTree (u+1) (arm u a)
  rw [arm_is_stemStar, Tree.stem_order] at h
  omega

/-- Either the displayed arms are at the root or they occur in an actual
child of the current end. -/
inductive HasFork (u a b : Nat) : (h : Nat) → End h → Prop where
  | here (more : List (End (u+1))) : HasFork u a b (u+2) (arm u a, arm u b :: more)
  | down {h} {c first : End h} {rest : List (End h)} :
      c ∈ first::rest → HasFork u a b h c → HasFork u a b (h+1) (first, rest)

private theorem units_replicate (xs : List Unit) : xs = List.replicate xs.length () := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [List.replicate_succ, ← ih]

theorem arm_or_fork (h : Nat) (e : End (h+1)) :
    (∃ a, e = arm h a) ∨ ∃ u a b, HasFork u a b (h+1) e := by
  induction h with
  | zero =>
    obtain ⟨x,xs⟩ := e
    cases x
    exact Or.inl ⟨xs.length, Prod.ext rfl (units_replicate xs)⟩
  | succ h ih =>
    obtain ⟨x,xs⟩ := e
    rcases ih x with ⟨a,ha⟩ | ⟨u,a,b,hf⟩
    · cases xs with
      | nil => exact Or.inl ⟨a, Prod.ext ha rfl⟩
      | cons y ys =>
        rcases ih y with ⟨b,hb⟩ | ⟨u,a,b,hf⟩
        · subst x; subst y; exact Or.inr ⟨h,a,b,.here ys⟩
        · exact Or.inr ⟨u,a,b,.down (by simp) hf⟩
    · exact Or.inr ⟨u,a,b,.down (by simp) hf⟩

theorem rootFork_metric (u a b : Nat) (xs : List (End (u+1))) :
    toTree (u+2) (arm u a, arm u b::xs) =
      Tree.forked (plant (toTree (u+1)) xs) u (b+1) (a+1) := by
  change ((plant _ xs).join (toTree (u+1) (arm u b))).join (toTree (u+1) (arm u a)) = _
  rw [arm_is_stemStar, arm_is_stemStar]
  rfl

private theorem forest_cost (h : Nat) (xs : List (End h)) : xs.length ≤ (xs.map (size h)).sum := by
  induction xs with
  | nil => simp
  | cons y ys hy =>
    have yp := size_pos h y
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem child_cost {h : Nat} {c : End h} {xs : List (End h)}
    (member : c ∈ xs) : size h c + (xs.length-1) ≤ (xs.map (size h)).sum := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with hc | hc
    · subst c
      have hsum := forest_cost h xs
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    · have step := ih hc
      have xpos := size_pos h x
      have xn := List.length_pos_of_mem hc
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- A fork at leaf distance `u+2` uses at least `(a+1)+(b+1)+(u+2)-2`
vertices in excess of the `h+1` vertices in a root-to-leaf path. -/
theorem HasFork.budget {u a b h : Nat} {e : End h} (hf : HasFork u a b h e) :
    (h+1)+(a+b+u+2) ≤ size h e := by
  induction hf with
  | here more => simp only [size, List.map_cons, List.sum_cons, arm_size]; omega
  | @down h c first rest member child ih =>
    have hh := child_cost member
    simp only [size, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

theorem child_size_le_parent {h : Nat} {c x : End h} {xs : List (End h)} (mem : c ∈ x::xs) :
    size h c+1 ≤ size (h+1) (x,xs) := by
  have cc := child_cost mem
  simp only [size,List.map_cons,List.sum_cons,List.length_cons] at *
  omega

/-- The entire end is a unary path above just the displayed pair of arms. -/
inductive ExactFork (u a b : Nat) : (h : Nat) → End h → Prop where
  | here : ExactFork u a b (u+2) (arm u a, [arm u b])
  | up {h} {e : End h} : ExactFork u a b h e → ExactFork u a b (h+1) (e,[])

theorem HasFork.exhaustion {u a b h : Nat} {e : End h} (hf : HasFork u a b h e)
    (noRoom : size h e ≤ (h+1)+(a+b+u+2)) : ExactFork u a b h e := by
  induction hf with
  | here more =>
    cases more with
    | nil => exact .here
    | cons x xs =>
      have pos := size_pos _ x
      simp only [size, List.map_cons, List.sum_cons, arm_size] at noRoom
      omega
  | @down h c first rest member child ih =>
    have required := child.budget
    have cc := child_cost member
    have lengths : rest.length = 0 := by
      simp only [size, List.length_cons, List.map_cons, List.sum_cons] at *
      omega
    have empty := List.length_eq_zero_iff.mp lengths
    subst rest
    have eqc : c = first := by simpa using member
    subst c
    apply ExactFork.up
    apply ih
    simp only [size,List.map_nil,List.sum_nil] at noRoom
    omega

theorem path_fits (h : Nat) (e : End h) : h+1 ≤ size h e := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    obtain ⟨x,xs⟩ := e
    have sub := ih x
    simp only [size]
    omega

/-- The children off the chosen path are either absent or include a whole
root-to-leaf branch of the prescribed length. -/
private theorem sibling_size (h : Nat) (c x : End h) (xs : List (End h))
    (member : c ∈ x::xs) :
    size (h+1) (x,xs) = 1+size h c ∨
    size h c+(h+1)+1 ≤ size (h+1) (x,xs) := by
  cases xs with
  | nil =>
    have eq : c=x := by simpa using member
    simp [size,eq]
  | cons y ys =>
    right
    rcases List.mem_cons.mp member with he | he
    · subst c
      have bound := path_fits h y
      simp only [size,List.map_cons,List.sum_cons]
      omega
    · have bound := path_fits h x
      have cc := child_cost he
      simp only [size,List.length_cons,List.map_cons,List.sum_cons] at *
      omega

/-- Record one attachment index for each off-path vertex. At the fork choose
a leaf in the first arm. At every ancestor follow the child already carrying
that path, so its siblings attach at the current distance from the leaf. -/
inductive Projection (u a b : Nat) : (h : Nat) → End h → List Nat → Prop where
  | here (xs : List (End (u+1))) : Projection u a b (u+2) (arm u a,arm u b::xs)
      (List.replicate a 1 ++ List.replicate (u+b+2+(xs.map (size (u+1))).sum) (u+2))
  | down {h} {c x : End h} {xs : List (End h)} {is : List Nat} :
      c ∈ x::xs → Projection u a b h c is → Projection u a b (h+1) (x,xs)
      (is ++ List.replicate (size (h+1) (x,xs)-(1+size h c)) (h+1))

theorem HasFork.projection {u a b h : Nat} {e : End h} (hf : HasFork u a b h e) :
    ∃ is, Projection u a b h e is := by
  induction hf with
  | here xs => exact ⟨_,.here xs⟩
  | down mem _ ih => obtain ⟨is,hp⟩ := ih; exact ⟨_,.down mem hp⟩

theorem Projection.properties {u a b h : Nat} {e : End h} {is : List Nat}
    (hp : Projection u a b h e is) :
    is.length+(h+1) = size h e ∧ (h+1)+(a+b+u+2) ≤ size h e ∧
    ∀ i ∈ is, i=1 ∨ i=u+2 ∨ i+(h+1)+(a+b+u+2) ≤ size h e := by
  induction hp with
  | here xs =>
    simp only [size, List.map_cons, List.sum_cons, arm_size, List.length_append,
      List.length_replicate, List.mem_append, List.mem_replicate]
    grind
  | @down h c x xs is mem child ih =>
    obtain ⟨hlen,hbudget,hindices⟩ := ih
    have ss := sibling_size h c x xs mem
    simp only [List.length_append,List.length_replicate,List.mem_append,List.mem_replicate]
    refine ⟨by omega, by omega, ?_⟩
    intro i memi
    rcases memi with cin | added
    · have hi := hindices i cin
      omega
    · omega

/-- The available excess of the end above `m` bounds every shifted
attachment index. The two numerical fork constraints come from `fork_budget`.
The sum is therefore bounded by the excess times the number of extra vertices. -/
theorem Projection.moment_bound {u a b h : Nat} {e : End h} {is : List Nat}
    (hp : Projection u a b h e is) (m : Int) (A : Int)
    (hA : A = (size h e : Int) - ((h:Int)+1)) (hex : m < A)
    (hmin : m ≤ (a:Int)+(b:Int)+2) (heq : (a:Int)+(b:Int)+2 = m → u = 0) :
    ((is.map (fun (i : Nat) => (i:Int)-1)).sum) ≤ (A-m)*A := by
  obtain ⟨hs, hb, hindices⟩ := hp.properties
  have bound : ∀ i ∈ is, (i:Int)-1 ≤ A-m := by
    intro i hi
    have choice := hindices i hi
    apply Wiener.Fork.attachment_index ((a:Int)+(b:Int)+2) ((u:Int)+2) m A i hex hmin (by omega) (by omega)
    · intro eq; have := heq eq; omega
    · omega
  have total := Wiener.Fork.attachment_sum (is.map (fun (i : Nat) => (i:Int))) (A-m) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact bound i hi)
  have len : (is.length : Int) = A := by omega
  simpa [List.map_map, Function.comp_def,len] using total

/-- End classification assuming the two extremal comparisons (merge at a
selected fork, cross-end move along its chosen path). All combinatorial
budgets, the bound on the sum of attachment indices, and the reconstruction
of the end at equality are conclusions of the proof. -/
theorem extremal_end (h : Nat) (E : End (h+1)) (m n r d A : Int)
    (hm : 12 ≤ m) (hn : Wiener.Fork.boundary m ≤ n) (hr : r ≤ 2*m)
    (hA : A = (size (h+1) E : Int) - ((h:Int)+2)) (har : A ≤ r) (hd : 2*r < d-2)
    (hMerge : ∀ u a b, HasFork u a b (h+1) E →
      let x := (a:Int)+1; let y := (b:Int)+1; let p := (u:Int)+2
      3*n*p ≤ 5+12*x*y+12*(x+y)*(p-1)+10*(p-1)^2+3*(p-1))
    (hMove : ∀ u a b is, Projection u a b (h+1) E is → m < A →
      (A-(r-A)-1)*(d-2) - 2*(is.map (fun (i:Nat) => (i:Int)-1)).sum ≤ 0) :
    (∃ l, E = arm h l) ∨ (n = Wiener.Fork.boundary m ∧ A = m ∧
      ∃ a b, ExactFork 0 a b (h+1) E ∧ (a:Int)+b+2 = m ∧ a ≤ b+1 ∧ b ≤ a+1) := by
  rcases arm_or_fork h E with simple | ⟨u,a,b,hf⟩
  · exact Or.inl simple
  · right
    have hmrg := hMerge u a b hf
    have budget := hf.budget
    have fits : ((a:Int)+1)+((b:Int)+1)+((u:Int)+2)-2 ≤ A := by omega
    have ⟨hmin,heq⟩ := Wiener.Fork.fork_budget m n ((a:Int)+1) ((b:Int)+1) ((u:Int)+2)
      hm hn (by omega) (by omega) (by omega) (by omega) hmrg
    obtain ⟨is,hp⟩ := hf.projection
    have hmoment (hex : m < A) := hp.moment_bound m A (by omega) hex (by omega)
      (fun eq => by have hc := heq (by omega); omega)
    have sat := Wiener.Fork.saturated_fork m n r A d _ ((a:Int)+1) ((b:Int)+1) ((u:Int)+2)
      hm hn hr har (by omega) (by omega) (by omega) fits hd hmrg hmoment (hMove u a b is hp)
    obtain ⟨hAm, hxys, hbound, hu, hab, hba⟩ := sat
    have uz : u=0 := by omega
    subst u
    refine ⟨hbound,hAm,a,b,hf.exhaustion (by omega),by omega,by omega,by omega⟩

end Wiener.Ends
