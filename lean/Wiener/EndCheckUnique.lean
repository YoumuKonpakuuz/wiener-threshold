import Wiener.EndCheck
import Wiener.Threshold

namespace Wiener.EndCheck
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Paper

noncomputable def joinArms (h j a b : Nat) :
    Iso ((toTree (h+1) (arm h a)).join (toTree (j+1) (arm j b)))
      (doubleBroom (h+j) (a+1) (b+1)) := by
  simp only [arm_is_stemStar,doubleBroom,←extend_star]
  simpa only [extend_add] using shiftIso h (star (a+1)) (extend j (star (b+1)))

/-- A successful bounded search proves actual unrooted global uniqueness
at this order/diameter pair; the isomorphisms and existence of a maximizer
are part of the reduction and are not input assumptions. -/
theorem unique_from_check (h j r : Nat) (hj : h≤j+1) (jh : j≤h+1)
    (hc : uniqueCheck h j r = true) :
    (balancedTree (r+1) (h+j+3)).UniquelyMaximises := by
  apply unique_of_simple_ends _ _ (by omega) (by omega)
  intro t ot dt opt
  obtain ⟨e,f,⟨iso⟩⟩ := Wiener.Centre.central_ends t (h+1) (j+1) (by omega) (by omega)
    (by omega) opt
  have sh := iso.order_eq
  rw [order_join,order_toTree,order_toTree] at sh
  have sizes : size (h+1) e + size (j+1) f = h+j+r+4 := by omega
  let ref := (toTree (h+1) (arm h (r/2))).join (toTree (j+1) (arm j (r-r/2)))
  let refIso := joinArms h j (r/2) (r-r/2)
  have o := refIso.order_eq
  rw [doubleBroom_order] at o
  have d := refIso.diameter_eq
  rw [doubleBroom_diameter _ _ _ (by omega) (by omega)] at d
  have ro : ref.order=t.order := by dsimp only [ref]; omega
  have rd : ref.diameter=t.diameter := by dsimp only [ref]; omega
  have cmp := opt ref ro rd
  rw [iso.twiceW_eq] at cmp
  have score : armScore h j r ≤ pairScore (h+1) (j+1) e f := by
    simpa only [armScore,pairScore_eq] using cmp
  rcases uniqueCheck_sound hc e f sizes score with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨h+j,r/2,r-r/2,⟨iso.trans (joinArms ..)⟩⟩
  · exact ⟨h+j,r-r/2,r/2,⟨iso.trans (joinArms ..)⟩⟩

end Wiener.EndCheck
