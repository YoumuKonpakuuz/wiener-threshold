import Std

/-! Increasingly labelled trees, their shortest-path metric, and exhaustive examples.
A value of `Tree n` has n+1 vertices. At each step a new leaf is attached
to any old vertex. The ordering records a construction history; different
histories may represent isomorphic unlabelled trees.
-/
namespace Wiener.Finite

def Vertex : Nat → Type
  | 0 => Unit
  | n + 1 => Option (Vertex n)

inductive Tree : Nat → Type
  | root : Tree 0
  | sprout {n : Nat} (old : Tree n) (parent : Vertex n) : Tree (n + 1)

/-- Newest vertex first. -/
def vertices : (n : Nat) → List (Vertex n)
  | 0 => [()]
  | n + 1 => none :: (vertices n).map some

theorem mem_vertices {n : Nat} (x : Vertex n) : x ∈ vertices n := by
  induction n with
  | zero => cases x; simp [vertices]
  | succ n ih =>
    cases x with
    | none => simp [vertices]
    | some x => exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨x, ih x, rfl⟩)

theorem vertices_nodup (n : Nat) : (vertices n).Nodup := by
  induction n with
  | zero => simp [vertices]
  | succ n ih =>
    simp only [vertices, List.nodup_cons, List.mem_map]
    constructor
    · intro ⟨_, _, h⟩
      cases h
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact ih.imp (fun h e => h (Option.some.inj e))

theorem vertex_count (n : Nat) : (vertices n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vertices, ih]

def trees : (n : Nat) → List (Tree n)
  | 0 => [.root]
  | n + 1 => (trees n).flatMap fun t => (vertices n).map fun p => .sprout t p

theorem mem_trees {n : Nat} (t : Tree n) : t ∈ trees n := by
  induction t with
  | root => simp [trees]
  | @sprout n t p ih =>
    simp only [trees, List.mem_flatMap, List.mem_map]
    exact ⟨t, ih, p, mem_vertices p, rfl⟩

/-- Joining a new leaf preserves old distances and adds one to the distance
from its parent. Edges below are exactly the pairs at distance one. -/
def dist : {n : Nat} → (t : Tree n) → Vertex n → Vertex n → Nat
  | _, .root, _, _ => 0
  | _, .sprout _ _, none, none => 0
  | _, .sprout t p, none, some y => dist t p y + 1
  | _, .sprout t p, some x, none => dist t x p + 1
  | _, .sprout t _, some x, some y => dist t x y

theorem dist_self {n : Nat} (t : Tree n) (x : Vertex n) : dist t x x = 0 := by
  induction t with
  | root => rfl
  | sprout t p ih => cases x <;> simp [dist, ih]

theorem dist_symm {n : Nat} (t : Tree n) (x y : Vertex n) : dist t x y = dist t y x := by
  induction t with
  | root => rfl
  | sprout t p ih => cases x <;> cases y <;> simp [dist, ih]

theorem dist_zero_iff {n : Nat} (t : Tree n) (x y : Vertex n) :
    dist t x y = 0 ↔ x = y := by
  induction t with
  | root => cases x; cases y; simp [dist]
  | sprout t p ih => cases x <;> cases y <;> simp [dist, ih] <;> exact ⟨fun e => congrArg some e, Option.some.inj⟩



/-- The newly added vertex is adjacent to its parent alone. -/
theorem new_edge_iff {n : Nat} (t : Tree n) (p x : Vertex n) :
    dist (.sprout t p) none (some x) = 1 ↔ p = x := by simp [dist, dist_zero_iff]

theorem dist_triangle {n : Nat} (t : Tree n) (x y z : Vertex n) :
    dist t x z ≤ dist t x y + dist t y z := by
  induction t with
  | root => simp [dist]
  | sprout t p ih =>
    cases x with
    | none =>
      cases y with
      | none => cases z <;> simp [dist]
      | some b =>
        cases z with
        | none => simp [dist]
        | some c => simpa [dist, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            Nat.add_le_add_right (ih p b c) 1
    | some a =>
      cases y with
      | none =>
        cases z with
        | none => simp [dist]
        | some c => have h := ih a p c; simp only [dist]; omega
      | some b =>
        cases z with
        | none => have h := ih a b p; simp only [dist]; omega
        | some c => exact ih a b c

/-- Walks can be extended at either end by a single edge. -/
inductive Walk {n : Nat} (t : Tree n) : Vertex n → Vertex n → Nat → Prop
  | nil (x : Vertex n) : Walk t x x 0
  | cons {x y z l} : dist t x y = 1 → Walk t y z l → Walk t x z (l + 1)
  | snoc {x y z l} : Walk t x y l → dist t y z = 1 → Walk t x z (l + 1)

theorem Walk.lift {n : Nat} {t : Tree n} {x y : Vertex n} {l : Nat}
    (w : Walk t x y l) (p : Vertex n) : Walk (.sprout t p) (some x) (some y) l := by
  induction w with
  | nil => exact .nil _
  | @cons x y z l h _ ih => exact Walk.cons (t := .sprout t p) (y := some y) h ih
  | snoc _ h ih => exact .snoc ih h

theorem walk_dist {n : Nat} (t : Tree n) (x y : Vertex n) : Walk t x y (dist t x y) := by
  induction t with
  | root => cases x; cases y; exact .nil _
  | sprout t p ih =>
    cases x with
    | none =>
      cases y with
      | none => exact .nil _
      | some y => exact .cons (by simp [dist, dist_self]) ((ih p y).lift p)
    | some x =>
      cases y with
      | none => exact .snoc ((ih x p).lift p) (by simp [dist, dist_self])
      | some y => exact (ih x y).lift p

theorem Walk.lower {n : Nat} {t : Tree n} {x y : Vertex n} {l : Nat}
    (w : Walk t x y l) : dist t x y ≤ l := by
  induction w with
  | nil x => simp [dist_self]
  | @cons x y z l edge _ ih => have h := dist_triangle t x y z; omega
  | @snoc x y z l _ edge ih => have h := dist_triangle t x y z; omega

/-- Least length in the graph whose edges are precisely the pairs at distance one. -/
theorem shortest {n : Nat} (t : Tree n) (x y : Vertex n) :
    Walk t x y (dist t x y) ∧ (∀ l, Walk t x y l → dist t x y ≤ l) :=
  ⟨walk_dist t x y, fun _ w => w.lower⟩

def matrix {n : Nat} (t : Tree n) : List (List Nat) :=
  (vertices n).map fun x => (vertices n).map fun y => dist t x y

def diameter {n : Nat} (t : Tree n) : Nat := (matrix t).foldl (fun a row => row.foldl max a) 0

def wiener {n : Nat} (t : Tree n) : Nat := ((matrix t).map List.sum).sum / 2

def leafCount {n : Nat} (t : Tree n) : Nat :=
  ((matrix t).filter fun row => row.count 1 == 1).length

def newest : (n : Nat) → Vertex n
  | 0 => ()
  | _ + 1 => none

/-- Parent numbers are ordinary zero-based insertion labels, newest step first.
Only used to give concrete witnesses. -/
def plan : (parents : List Nat) → Tree parents.length
  | [] => .root
  | p :: ps => (plan ps).sprout ((vertices ps.length).reverse.getD p (newest ps.length))

end Wiener.Finite