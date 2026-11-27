import Wiener.Leaves
import Wiener.Reindex
import Wiener.Uniform
import Wiener.EndMerge

namespace Wiener.Centre
open Wiener.Trees Wiener.Trees.Tree Wiener.Reroot Wiener.Ends Wiener.Relocate

theorem root_iff_depth_zero (t : Tree) (x : t.Vertex) :
    IsRoot t x ↔ t.depth x = 0 := by
  induction t with
  | point => simp [IsRoot,depth]
  | join l r hl hr =>
    cases x with
    | inl x => exact hl x
    | inr x =>
      have h := depth_nonnegative r x
      change False ↔ 1+r.depth x=0
      exact ⟨False.elim,fun h => by omega⟩

/-- If a component is attached to the other centre by one root edge,
every childless vertex of the component has unrooted degree one. -/
theorem leaf_degree_with_parent (t : Tree) (x : t.Vertex) (hl : RootedLeaf t x) :
    degree t x + (if t.depth x=0 then 1 else 0) = 1 := by
  induction t with
  | point => rfl
  | join l r hl' hr' =>
    cases x with
    | inl x =>
      have h := hl' x hl.1
      have ne : l.depth x ≠ 0 := fun eq => hl.2 ((root_iff_depth_zero _ _).mpr eq)
      simpa only [depth,degree,if_neg ne,Nat.add_zero] using h
    | inr y =>
      have n := depth_nonnegative r y
      have ne : 1+r.depth y ≠ 0 := by omega
      simpa only [depth,degree,if_neg ne,Nat.add_zero] using hr' y hl

theorem ecc_via_root (t : Tree) (x : t.Vertex) :
    ecc t x ≤ t.depth x+t.height := by
  induction t with
  | point => exact Int.le_refl _
  | join l r hl hr =>
    cases x with
    | inl x => have := hl x; simp only [ecc,depth,height]; omega
    | inr y => have := hr y; simp only [ecc,depth,height]; omega

theorem uniform_central_pair (A B : Tree) (i j : Nat)
    (hi : A.height=(i:Int)) (hj : B.height=(j:Int))
    (hij : i≤j+1) (hji : j≤i+1)
    (hd : (A.join B).diameter=A.height+1+B.height)
    (hm : (A.join B).Maximises) : Uniform A i ∧ Uniform B j := by
  constructor
  · intro x hx
    have deg := leaf_degree_with_parent A x hx
    obtain ⟨y,hy⟩ := every_leaf_is_peripheral (A.join B) hm (.inl x) deg
    have b := ecc_bound (A.join B) (.inl x) y
    have e := ecc_via_root A x
    have d := height_bound A x
    simp only [ecc] at b
    omega
  · intro x hx
    have deg := leaf_degree_with_parent B x hx
    obtain ⟨y,hy⟩ := every_leaf_is_peripheral (A.join B) hm (.inr x) deg
    have b := ecc_bound (A.join B) (.inr x) y
    have e := ecc_via_root B x
    have d := height_bound B x
    simp only [ecc] at b
    omega

private theorem length_le_height (s : Spine) : s.len≤s.core.height := by
  induction s with
  | single t => exact height_nonneg t
  | cons t s ih => simp only [Spine.len,Spine.core,height]; omega

/-- Walk j edges along the path, keeping the travelled part as the left
component and the remaining part as the right component. -/
private theorem cut_from (j : Nat) (s : Spine) (t : Tree) (hj : (j:Int)≤s.len) :
    ∃ A B : Tree, Nonempty (Iso (t.join s.core) (A.join B)) ∧
      t.height+(j:Int)≤A.height ∧ s.len-(j:Int)≤B.height := by
  induction j generalizing s t with
  | zero =>
    exact ⟨t,s.core,⟨Iso.refl _⟩,by omega,by have := length_le_height s; omega⟩
  | succ j ih =>
    cases s with
    | single a => change ((j+1:Nat):Int)≤0 at hj; omega
    | cons a r =>
      change ((j+1:Nat):Int)≤r.len+1 at hj
      obtain ⟨A,B,⟨f⟩,hA,hB⟩ := ih r (a.join t) (by omega)
      let swap := ((edgeSwap t (a.join r.core)).trans (siblings a r.core t).toIso)
      refine ⟨A,B,⟨swap.trans f⟩,?_,?_⟩
      · simp only [height] at hA
        omega
      · change r.len+1-((j+1:Nat):Int)≤B.height
        omega

/-- For any two prescribed lengths adding to the diameter less one,
cut a diametral path at that edge. Both component heights are determined
exactly by the path lengths. -/
theorem split_diameter (t : Tree) (i j : Nat)
    (hd : t.diameter=(i:Int)+1+(j:Int)) :
    ∃ A B : Tree, Nonempty (Iso t (A.join B)) ∧ A.height=(i:Int) ∧ B.height=(j:Int) := by
  obtain ⟨x,y,xy⟩ := diameter_attained t
  have hx : ecc t x=t.diameter := by
    have d := ecc_bound t x y
    obtain ⟨z,zh⟩ := ecc_attained t x
    have wz := diameter_bound t x z
    omega
  let R := reroot t x
  obtain ⟨_,_,rd,rh,_⟩ := reroot_invariants t x
  change R.diameter=_ at rd
  change R.height=_ at rh
  obtain ⟨z,hz⟩ := height_attained R
  let s := decompose R z
  have len : s.len=(i:Int)+1+(j:Int) := by
    have h := decomposition_length R z
    change s.len=_ at h
    omega
  let e : Iso t s.core := (rerootIso t x).symm.trans (decompositionIso R z).toIso.symm
  cases q : s with
  | single a => rw [q] at len; change 0=_ at len; omega
  | cons a r =>
    rw [q] at len
    change r.len+1=_ at len
    obtain ⟨A,B,⟨f⟩,ha,hb⟩ := cut_from i r a (by omega)
    rw [q] at e
    let iso := e.trans f
    have hh := height_nonneg a
    have ds := iso.diameter_eq
    change t.diameter = max (max A.diameter B.diameter) (A.height+1+B.height) at ds
    exact ⟨A,B,⟨iso⟩,by omega,by omega⟩

/-- Every maximiser is isometric to a pair of actual uniform ends at its
central edge, including the even-diameter case with unequal end heights. -/
theorem central_ends (t : Tree) (i j : Nat) (hij : i≤j+1) (hji : j≤i+1)
    (hd : t.diameter=(i:Int)+1+(j:Int)) (hm : t.Maximises) :
    ∃ (e : End i) (f : End j), Nonempty (Iso t ((toTree i e).join (toTree j f))) := by
  obtain ⟨A,B,⟨u⟩,hi,hj⟩ := split_diameter t i j hd
  have hmax := transfer_maximises u.order_eq u.diameter_eq u.twiceW_eq hm
  have fit : (A.join B).diameter=A.height+1+B.height := by
    have := u.diameter_eq
    omega
  obtain ⟨l,r⟩ := uniform_central_pair A B i j hi hj hij hji fit hmax
  obtain ⟨e,he⟩ := uniform_to_end A i l
  obtain ⟨f,hf⟩ := uniform_to_end B j r
  exact ⟨e,f,he ▸ hf ▸ ⟨u⟩⟩

/-- A tall root with two children would already need its height in
off-path vertices. With at most r extras, every level above r is unary. -/
theorem strip_unary (r g : Nat) (e : End (r+g)) (budget : size (r+g) e ≤ r+g+1+r) :
    ∃ f : End r, toTree (r+g) e = extendStem g (toTree r f) := by
  induction g with
  | zero => exact ⟨e,rfl⟩
  | succ g ih =>
    obtain ⟨a,rest⟩ := e
    cases rest with
    | nil =>
      change 1+size (r+g) a+0≤_ at budget
      obtain ⟨f,hf⟩ := ih a (by omega)
      exact ⟨f,congrArg (fun z => Tree.join Tree.point z) hf⟩
    | cons b rest =>
      have ha := path_fits (r+g) a
      have hb := path_fits (r+g) b
      change 1+size (r+g) a+(size (r+g) b+(rest.map _).sum)≤_ at budget
      omega

/-- Move the join root along the string of unary vertices. A bijective
isometry certifies that all interior vertices and distances are retained. -/
noncomputable def collect_stems (a b : Tree) (p q : Nat) :
    Iso ((extendStem p a).join (extendStem q b)) (a.join (extendStem (p+q) b)) := by
  induction p generalizing q with
  | zero => simpa [extendStem] using Iso.refl (a.join (extendStem q b))
  | succ p ih =>
    let A := extendStem p a
    let B := extendStem q b
    let first : Iso ((Tree.point.join A).join B) (A.join (Tree.point.join B)) :=
      (siblings Tree.point A B).toIso.trans (edgeSwap (Tree.point.join B) A)
    have rest := ih (q+1)
    have idx : p+(q+1)=(p+1)+q := by omega
    exact idx ▸ first.trans rest

/-- The canonical-ends reduction for an arbitrary maximiser. The spine 
has diameter 2r+g+1, with r off-path vertices, and the two uniform
height-r components are separated by a path of length g+1. -/
theorem maximal_canonical (t : Tree) (r g : Nat)
    (order : t.order=3*(r:Int)+(g:Int)+2)
    (diam : t.diameter=2*(r:Int)+(g:Int)+1) (maximal : t.Maximises) :
    ∃ (a b : End r), Nonempty (Iso t (doubleEnd r g a b)) := by
  let p := g/2
  let q := g-p
  have gpq : p+q=g := by dsimp [p,q]; omega
  have balanced : p≤q+1 ∧ q≤p+1 := by dsimp [p,q]; omega
  obtain ⟨e,f,⟨iso⟩⟩ := central_ends t (r+p) (r+q) (by omega) (by omega)
    (by omega) maximal
  have count := iso.order_eq
  rw [order_join,order_toTree,order_toTree] at count
  have he := path_fits (r+p) e
  have hf := path_fits (r+q) f
  obtain ⟨a,ha⟩ := strip_unary r p e (by omega)
  obtain ⟨b,hb⟩ := strip_unary r q f (by omega)
  rw [ha,hb] at iso
  have z := iso.trans (collect_stems (toTree r a) (toTree r b) p q)
  rw [gpq] at z
  exact ⟨a,b,⟨z⟩⟩

end Wiener.Centre
