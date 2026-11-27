import Wiener.Affine
import Wiener.EndMerge
import Wiener.Optimum

namespace Wiener.Trees.Tree

theorem extend_add (h g : Nat) (b : Tree) :
    extend h (extend g b)=extend (h+g) b := by
  induction h with
  | zero => simp [extend]
  | succ h ih => simp only [extend,Nat.succ_add,ih]

theorem extend_star (h b : Nat) : extend h (star b)=stemStar h b := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [extend,stemStar,ih]

/-- Moving an arbitrary portion of a degree-two spine from one rooted
encoding to the other preserves the unrooted vertex metric. -/
noncomputable def shiftIso (h : Nat) (a b : Tree) :
    Iso ((extend h a).join b) (a.join (extend h b)) := by
  induction h generalizing b with
  | zero => exact Iso.refl _
  | succ h ih =>
    let moved := ((siblings point (extend h a) b).toIso.trans (edgeSwap _ _)).trans
      (ih (point.join b))
    have slide : extend h (point.join b)=extend (h+1) b := extend_add h 1 b
    simpa only [slide] using moved

noncomputable def broomSwap (h a b : Nat) : Iso (doubleBroom h a b) (doubleBroom h b a) := by
  simp only [doubleBroom,←extend_star]
  exact (edgeSwap _ _).trans (shiftIso h _ _)

noncomputable def toPaperBroom (k j : Nat) :
    Iso (paperBroom k j) (doubleBroom (j+1) (k/2+1) (k-k/2)) := by
  have leaves : k/2/2+(k/2+1)/2+1=k/2+1 := by omega
  simp only [paperBroom,doubleBroom,unsplit,leaves]
  exact edgeSwap _ _

theorem doubleBroom_order (h a b : Nat) :
    (doubleBroom h a b).order=(h:Int)+a+b+2 := by simp [doubleBroom]; omega

theorem doubleBroom_diameter (h a b : Nat) (ha : 0<a) (hb : 0<b) :
    (doubleBroom h a b).diameter=(h:Int)+3 := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  have left := star_diameter_le (i+1)
  have right := stem_diameter_le h b hb
  simp only [doubleBroom,diameter,height_star_succ,stem_height h b hb]
  omega

/-- With prescribed positive sorted balanced arm sizes all globally
maximising simple double brooms belong to this one unrooted class. -/
theorem balanced_iso_of_maximum (h a b i j : Nat)
    (ha : 0<a) (hb : 0<b) (hi : 0<i) (hj : 0<j)
    (hij : i≤j) (bal : j≤i+1) (sum : a+b=i+j)
    (maximum : (doubleBroom h a b).Maximises) :
    Nonempty (Iso (doubleBroom h a b) (doubleBroom h i j)) := by
  have ord : (doubleBroom h i j).order=(doubleBroom h a b).order := by
    rw [doubleBroom_order,doubleBroom_order]; omega
  have di : (doubleBroom h i j).diameter=(doubleBroom h a b).diameter := by
    rw [doubleBroom_diameter h i j hi hj,doubleBroom_diameter h a b ha hb]
  have opp := maximum _ ord di
  by_cases sorted : a≤b
  · have pair := balanced_among_brooms h a b i j sorted hij bal sum
    obtain ⟨rfl,rfl⟩ := pair.2.mp (Int.le_antisymm pair.1 opp)
    exact ⟨Iso.refl _⟩
  · have rev := broomSwap h a b
    have pair := balanced_among_brooms h b a i j (by omega) hij bal (by omega)
    have rwScore := rev.twiceW_eq
    obtain ⟨rfl,rfl⟩ := pair.2.mp (by omega)
    exact ⟨rev⟩

end Wiener.Trees.Tree

namespace Wiener.Ends
open Wiener.Trees Wiener.Trees.Tree

theorem extend_same (h : Nat) (b : Tree) : extendStem h b = Tree.extend h b := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [extendStem,Tree.extend,ih]

noncomputable def simpleEndsIso (h g a b : Nat) :
    Iso (doubleEnd (h+1) g (arm h a) (arm h b)) (doubleBroom (h+g+h) (a+1) (b+1)) := by
  simp only [doubleEnd,doubleBroom,arm_is_stemStar,←extend_star,extend_same]
  have e := shiftIso h (star (a+1)) (extend g (extend h (star (b+1))))
  simpa only [extend_add,Nat.add_assoc] using e

end Wiener.Ends
