import Wiener.EndCheck
import Wiener.Affine
import Wiener.EndMove

namespace Wiener.CompactV6

open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

/-- One tail comparison, in integer score units, from a fixed pair of ends. -/
structure AffineGap where
  initial : Int
  slope : Int
  slope_pos : 0<slope

def AffineGap.score (p : AffineGap) (offset : Nat) : Int := p.initial+(offset:Int)*p.slope

theorem affine_failure_iff (p : AffineGap) (offset : Nat) :
    p.score offset≤0 ↔ (offset:Int)≤(-p.initial)/p.slope := by
  rw [Int.le_ediv_iff_mul_le p.slope_pos]
  unfold AffineGap.score
  omega

def AffineGap.cutoff (p : AffineGap) : Nat := ((-p.initial)/p.slope+1).toNat

theorem affine_cutoff_iff (p : AffineGap) (offset : Nat) : p.cutoff≤offset ↔ 0<p.score offset := by
  have h := affine_failure_iff p offset
  unfold AffineGap.cutoff
  omega

def patternCutoff : List AffineGap → Nat
  | [] => 0
  | p::ps => max p.cutoff (patternCutoff ps)

theorem fixed_deficit_scalar_cutoff (patterns : List AffineGap) (offset : Nat) :
    patternCutoff patterns≤offset ↔ ∀ p ∈ patterns, 0<p.score offset := by
  induction patterns with
  | nil => simp [patternCutoff]
  | cons p ps ih =>
    unfold patternCutoff
    rw [Nat.max_le,affine_cutoff_iff,ih]
    simp only [List.mem_cons,forall_eq_or_imp]

/-- A finite set of pairs sufficient in the affine tail, independent of the
diameter offset. This uses only pattern enumeration at the fixed height. -/
def tailPatterns (r : Nat) : List (End r × End r) :=
  (List.range (r+1)).flatMap fun a =>
    (Wiener.EndCheck.ends r a).flatMap fun e =>
      (Wiener.EndCheck.ends r (r-a)).map fun f => (e,f)

theorem finite_patterns_cover (T : Tree) (r g : Nat) (order : T.order=3*(r:Int)+g+2)
    (diam : T.diameter=2*(r:Int)+g+1) (opt : T.Maximises) :
    ∃ p ∈ tailPatterns r, Nonempty (Iso T (doubleEnd r g p.1 p.2)) := by
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.maximal_canonical T r g order diam opt
  have ho := iso.order_eq
  simp only [doubleEnd,order_join,order_toTree,extendOrder] at ho
  have hsum : (size r e-(r+1))+(size r f-(r+1))=r := by
    have a := path_fits r e
    have b := path_fits r f
    omega
  let a := size r e-(r+1)
  have hr : r-a=size r f-(r+1) := by dsimp [a]; omega
  refine ⟨(e,f),?_,⟨iso⟩⟩
  unfold tailPatterns
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by dsimp [a]; omega),?_⟩
  exact List.mem_flatMap.mpr ⟨e,Wiener.EndCheck.ends_cover r e,
    List.mem_map.mpr ⟨f,by rw [hr]; exact Wiener.EndCheck.ends_cover r f,rfl⟩⟩

end Wiener.CompactV6
