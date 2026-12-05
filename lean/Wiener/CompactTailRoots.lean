import Wiener.CompactTailShape
import Wiener.Metric

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Reroot

/-- Embed the fixed right end after the unary vertices along the connecting path. -/
def stemCoreVertex {R : Tree} : (g : Nat) → R.Vertex → (extendStem g R).Vertex
  | 0, x => x
  | g+1, x => .inr (stemCoreVertex g x)

private theorem stem_core_metrics (g : Nat) (R : Tree) (x : R.Vertex) :
    (extendStem g R).depth (stemCoreVertex g x)=(g:Int)+R.depth x ∧
    ecc (extendStem g R) (stemCoreVertex g x)≤ R.depth x+max (g:Int) R.height := by
  induction g with
  | zero =>
    have h := Wiener.Centre.ecc_via_root R x
    have n := height_nonneg R
    refine ⟨by simp [extendStem,stemCoreVertex],?_⟩
    change ecc R x≤R.depth x+max 0 R.height
    exact Int.le_trans h (Int.add_le_add_left (Int.le_max_right _ _) _)
  | succ g ih =>
    obtain ⟨depthEq,bound⟩ := ih
    simp only [extendStem,stemCoreVertex,depth,ecc,height,Int.natCast_succ,depthEq]
    omega

private theorem stem_vertex_cases (g : Nat) (R : Tree) (x : (extendStem g R).Vertex) :
    (∃ y, x=stemCoreVertex g y) ∨
    let j := (extendStem g R).depth x
    0≤j ∧ j<g ∧ ecc (extendStem g R) x≤max j ((g:Int)-j+R.height) := by
  induction g with
  | zero => exact Or.inl ⟨x,rfl⟩
  | succ g ih =>
    cases x with
    | inl x =>
      cases x
      right
      have nonnegative := height_nonneg R
      simp only [extendStem,depth,ecc,stemHeight,Int.natCast_succ]
      omega
    | inr x =>
      rcases ih x with ⟨y,rfl⟩ | ⟨lo,hi,upper⟩
      · exact Or.inl ⟨y,rfl⟩
      · right
        simp only [extendStem,depth,ecc,height,Int.natCast_succ]
        omega

/-- The two end roots are intrinsic to a separated unrooted tree. The
displayed eccentricity is its diameter minus the common end height. -/
theorem separated_roots_by_eccentricity (L R : Tree) (r g : Nat)
    (lh : L.height=(r:Int)) (rh : R.height=(r:Int))
    (x : (L.join (extendStem g R)).Vertex) :
    ecc (L.join (extendStem g R)) x=(r:Int)+g+1 ↔
      x=.inl L.root ∨ x=.inr (stemCoreVertex g R.root) := by
  cases x with
  | inl x =>
    have bound := Wiener.Centre.ecc_via_root L x
    have nonneg := depth_nonnegative L x
    rw [lh] at bound
    have form : ecc (L.join (extendStem g R)) (.inl x)=
        max (ecc L x) (L.depth x+1+(extendStem g R).height) := rfl
    rw [form,stemHeight,rh]
    constructor
    · intro e
      exact Or.inl (congrArg Sum.inl ((depth_zero L x).mp (by omega)))
    · rintro (same | impossible)
      · have rootEq := Sum.inl.inj same
        have z := (depth_zero L x).mpr rootEq
        omega
      · cases impossible
  | inr x =>
    rcases stem_vertex_cases g R x with ⟨y,rfl⟩ | ⟨lo,hi,bound⟩
    · obtain ⟨depthEq,upper⟩ := stem_core_metrics g R y
      have nonneg := depth_nonnegative R y
      constructor
      · intro h
        simp only [ecc,depthEq,lh] at h
        have zero : R.depth y=0 := by omega
        right
        rw [(depth_zero R y).mp zero]
      · rintro (impossible | same)
        · cases impossible
        · have eq := congrArg (ecc (L.join (extendStem g R))) same
          rw [eq]
          obtain ⟨dep,up⟩ := stem_core_metrics g R R.root
          simp only [ecc,lh,root_depth,Int.add_zero] at dep up ⊢
          rw [dep]
          rw [rh] at up
          omega
    · have tooSmall : ecc (L.join (extendStem g R)) (.inr x) < (r:Int)+g+1 := by
        simp only [ecc,lh]
        rw [rh] at bound
        omega
      refine ⟨fun h => False.elim (by omega),?_⟩
      rintro (impossible | same)
      · cases impossible
      · have y := Sum.inr.inj same
        rw [y] at hi
        have dep := (stem_core_metrics g R R.root).1
        simp only [root_depth,Int.add_zero] at dep
        omega

end Wiener.CompactV6
