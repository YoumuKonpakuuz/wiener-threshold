import Wiener.Relocate
import Wiener.RootLeaf

namespace Wiener.Reroot
open Wiener.Trees Wiener.Trees.Tree Wiener.Relocate

/-- The number of neighbours of a vertex. Each joining edge has its two
ends at the old roots, which are precisely the vertices at depth zero. -/
def degree : (t : Tree) → t.Vertex → Nat
  | .point, _ => 0
  | .join l _, .inl x => degree l x + if l.depth x = 0 then 1 else 0
  | .join _ r, .inr y => degree r y + if r.depth y = 0 then 1 else 0

def ecc : (t : Tree) → t.Vertex → Int
  | .point, _ => 0
  | .join l r, .inl x => max (ecc l x) (l.depth x+1+r.height)
  | .join l r, .inr y => max (ecc r y) (r.depth y+1+l.height)

theorem ecc_bound (t : Tree) (x y : t.Vertex) : t.dist x y ≤ ecc t x := by
  induction t with
  | point => exact Int.le_refl _
  | join l r hl hr =>
    cases x with
    | inl x =>
      cases y with
      | inl y => have := hl x y; simp only [ecc,dist]; omega
      | inr y => have := height_bound r y; simp only [ecc,dist]; omega
    | inr x =>
      cases y with
      | inr y => have := hr x y; simp only [ecc,dist]; omega
      | inl y => have := height_bound l y; simp only [ecc,dist]; omega

theorem ecc_attained (t : Tree) (x : t.Vertex) : ∃ y, t.dist x y = ecc t x := by
  induction t with
  | point => exact ⟨(),rfl⟩
  | join l r hl hr =>
    cases x with
    | inl x =>
      obtain ⟨y,hy⟩ := hl x
      obtain ⟨z,hz⟩ := height_attained r
      by_cases h : l.depth x+1+r.height ≤ ecc l x
      · exact ⟨.inl y,by simp only [ecc,dist,hy]; omega⟩
      · exact ⟨.inr z,by simp only [ecc,dist,hz]; omega⟩
    | inr x =>
      obtain ⟨y,hy⟩ := hr x
      obtain ⟨z,hz⟩ := height_attained l
      by_cases h : r.depth x+1+l.height ≤ ecc r x
      · exact ⟨.inr y,by simp only [ecc,dist,hy]; omega⟩
      · exact ⟨.inl z,by simp only [ecc,dist,hz]; omega⟩

private structure Stats (a b : Tree) : Prop where
  ord : a.order=b.order
  tr : a.transmission=b.transmission
  wi : a.twiceW=b.twiceW
  ht : a.height=b.height
  di : a.diameter=b.diameter

private theorem statsRefl (a : Tree) : Stats a a := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem statsTrans {a b c : Tree} (ab : Stats a b) (bc : Stats b c) : Stats a c :=
  ⟨ab.ord.trans bc.ord,ab.tr.trans bc.tr,ab.wi.trans bc.wi,
   ab.ht.trans bc.ht,ab.di.trans bc.di⟩

private theorem statsJoin {a b c d : Tree} (ab : Stats a b) (cd : Stats c d) :
    Stats (a.join c) (b.join d) := by
  constructor <;> simp only [order_join,transmission_join,twiceW_join,height,diameter,
    ab.ord,ab.tr,ab.wi,ab.ht,ab.di,cd.ord,cd.tr,cd.wi,cd.ht,cd.di]

/-- Attach another bundle at the initial vertex of the chosen spine. -/
def initialJoin : Spine → Tree → Spine
  | .single t,b => .single (t.join b)
  | .cons t s,b => .cons (t.join b) s

private theorem initial_stats (s : Spine) (b : Tree) :
    Stats (initialJoin s b).core (s.core.join b) := by
  cases s with
  | single => exact statsRefl _
  | cons t r =>
    constructor
    · simp only [initialJoin,Spine.core,order_join]; omega
    · simp only [initialJoin,Spine.core,transmission_join]; omega
    · simp only [initialJoin,Spine.core,twiceW_join,transmission_join,order_join]; grind
    · simp only [initialJoin,Spine.core,height]; omega
    · simp only [initialJoin,Spine.core,height,diameter]; omega

private theorem len_initial (s : Spine) (b : Tree) : (initialJoin s b).len=s.len := by
  cases s <;> rfl

private theorem rightHeight_initial (s : Spine) (b : Tree) :
    (initialJoin s b).rightHeight = max s.rightHeight (s.len+1+b.height) := by
  cases s <;> simp only [initialJoin,Spine.rightHeight,Spine.len,height] <;> omega

/-- Decompose the tree along the unique path from its root to x, leaving
all other vertices in their incident rooted bundles. -/
def decompose : (t : Tree) → t.Vertex → Spine
  | .point, _ => .single .point
  | .join l r, .inl x => initialJoin (decompose l x) r
  | .join l r, .inr x => .cons l (decompose r x)

private theorem decomposition_stats (t : Tree) (x : t.Vertex) :
    Stats (decompose t x).core t := by
  induction t with
  | point => exact statsRefl _
  | join l r hl hr =>
    cases x with
    | inl x => exact statsTrans (initial_stats _ _) (statsJoin (hl x) (statsRefl _))
    | inr y => exact statsJoin (statsRefl _) (hr y)

theorem decomposition_length (t : Tree) (x : t.Vertex) :
    (decompose t x).len=t.depth x := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    cases x with
    | inl x => exact (len_initial _ _).trans (hl x)
    | inr y => simp only [decompose,Spine.len,depth,hr]; omega

theorem decomposition_rightHeight (t : Tree) (x : t.Vertex) :
    (decompose t x).rightHeight=ecc t x := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    cases x with
    | inl x => simp only [decompose,rightHeight_initial,hl,decomposition_length,ecc]
    | inr y => simp only [decompose,Spine.rightHeight,hr,decomposition_length,ecc]; omega

def lastDegree : Spine → Nat
  | .single t => t.rootDegree
  | .cons _ s => lastDegree s

def rightDegree : Spine → Nat
  | .single t => t.rootDegree
  | .cons _ s => lastDegree s + 1

private theorem len_nonneg (s : Spine) : 0 ≤ s.len := by
  induction s <;> simp only [Spine.len] <;> omega

private theorem degree_one_more (s : Spine) :
    rightDegree s + (if s.len=0 then 1 else 0) = lastDegree s+1 := by
  cases s with
  | single t => simp [rightDegree,lastDegree,Spine.len]
  | cons t r =>
    have h := len_nonneg r
    have hh : r.len+1 ≠ 0 := by omega
    simp [rightDegree,lastDegree,Spine.len,hh]

private theorem degree_initial (s : Spine) (b : Tree) :
    rightDegree (initialJoin s b) = rightDegree s + (if s.len=0 then 1 else 0) := by
  cases s with
  | single t => simp [initialJoin,rightDegree,rootDegree,Spine.len]
  | cons t r =>
    have h := len_nonneg r
    have hh : r.len+1 ≠ 0 := by omega
    simp [initialJoin,rightDegree,Spine.len,hh]

theorem decomposition_rightDegree (t : Tree) (x : t.Vertex) :
    rightDegree (decompose t x) = degree t x := by
  induction t with
  | point => rfl
  | join l r hl hr =>
    cases x with
    | inl x => simp only [decompose,degree_initial,hl,decomposition_length,degree]
    | inr y =>
      have v := degree_one_more (decompose r y)
      rw [decomposition_length,hr] at v
      exact v.symm

/-- Reconstruct the spine rooted at its terminal vertex, with an external
tree b attached at the former initial vertex. -/
def backWith : Spine → Tree → Tree
  | .single t,b => t.join b
  | .cons t s,b => backWith s (t.join b)

private structure UnrootedStats (a b : Tree) : Prop where
  ord : a.order=b.order
  wi : a.twiceW=b.twiceW
  di : a.diameter=b.diameter

private theorem backWith_stats (s : Spine) (b : Tree) :
    UnrootedStats (backWith s b) (s.core.join b) := by
  induction s generalizing b with
  | single => exact ⟨rfl,rfl,rfl⟩
  | cons t s ih =>
    obtain ⟨ho,hw,hd⟩ := ih (t.join b)
    constructor
    · simp only [backWith,Spine.core,ho,order_join]; omega
    · simp only [backWith,Spine.core,hw,twiceW_join,transmission_join,order_join]; grind
    · simp only [backWith,Spine.core,hd,diameter,height]; omega

private theorem backWith_height (s : Spine) (b : Tree) :
    (backWith s b).height = max s.rightHeight (s.len+1+b.height) := by
  induction s generalizing b with
  | single t => simp only [backWith,Spine.rightHeight,Spine.len,height]; omega
  | cons t s ih => simp only [backWith,Spine.rightHeight,Spine.len,height,ih]; omega

private theorem backWith_degree (s : Spine) (b : Tree) :
    (backWith s b).rootDegree = lastDegree s+1 := by
  induction s generalizing b with
  | single => rfl
  | cons t s ih => exact ih _

def backwards : Spine → Tree
  | .single t => t
  | .cons t s => backWith s t

private theorem backwards_stats (s : Spine) : UnrootedStats (backwards s) s.core := by
  cases s with
  | single => exact ⟨rfl,rfl,rfl⟩
  | cons t s =>
    obtain ⟨ho,hw,hd⟩ := backWith_stats s t
    constructor
    · simp only [backwards,Spine.core,ho,order_join]; omega
    · simp only [backwards,Spine.core,hw,twiceW_join]; grind
    · simp only [backwards,Spine.core,hd,diameter]; omega

private theorem backwards_root (s : Spine) :
    (backwards s).height=s.rightHeight ∧ (backwards s).rootDegree=rightDegree s := by
  cases s with
  | single => exact ⟨rfl,rfl⟩
  | cons t s =>
    constructor
    · simp only [backwards,backWith_height,Spine.rightHeight]; omega
    · exact backWith_degree _ _

def reroot (t : Tree) (x : t.Vertex) := backwards (decompose t x)

theorem reroot_invariants (t : Tree) (x : t.Vertex) :
    (reroot t x).order=t.order ∧ (reroot t x).twiceW=t.twiceW ∧
    (reroot t x).diameter=t.diameter ∧ (reroot t x).height=ecc t x ∧
    (reroot t x).rootDegree=degree t x := by
  obtain ⟨a,b,c⟩ := backwards_stats (decompose t x)
  obtain ⟨h,d⟩ := backwards_root (decompose t x)
  have e := decomposition_stats t x
  exact ⟨a.trans e.ord,b.trans e.wi,c.trans e.di,h.trans (decomposition_rightHeight t x),
    d.trans (decomposition_rightDegree t x)⟩

/-- The peripheral-leaf theorem, for every vertex of every maximising
tree. It concludes the existence of a vertex at full diameter distance. -/
theorem every_leaf_is_peripheral (t : Tree) (opt : t.Maximises) (x : t.Vertex)
    (leaf : degree t x = 1) : ∃ y, t.dist x y = t.diameter := by
  obtain ⟨ho,hw,hd,hh,hg⟩ := reroot_invariants t x
  have m := transfer_maximises ho.symm hd.symm hw.symm opt
  have e := root_leaf_is_peripheral (reroot t x) (hg.trans leaf) m
  obtain ⟨y,hy⟩ := ecc_attained t x
  exact ⟨y,hy.trans (hh.symm.trans (e.symm.trans hd))⟩

end Wiener.Reroot
