import Wiener.Threshold

namespace Wiener.Paper
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends

private theorem as_separated (h g : Nat) (e f : End h) :
    doubleEnd h g e f = separated (toTree h e) (toTree h f) g := by
  simp only [doubleEnd,separated,extend_same]

noncomputable def balancedEndsIso (k h g : Nat) (hk : h+2=k) :
    Iso (doubleEnd (h+1) g (arm h ((k-1)/2)) (arm h ((k-1)-(k-1)/2)))
      (balancedTree k (2*h+g+3)) := by
  have map := (simpleEndsIso h g ((k-1)/2) ((k-1)-(k-1)/2)).trans (broomSwap _ _ _)
  have eq : h+g+h=2*h+g+3-3 := by omega
  have small : (k-1)/2+1=k-k/2 := by omega
  have large : k-1-(k-1)/2+1=k/2+1 := by omega
  simpa only [balancedTree,eq,small,large] using map

/-- A maximum verified at any one diameter at or beyond the separation
point implies a *unique* maximum at every later diameter. No uniqueness
or tie classification is required at the base diameter. -/
theorem tail_after_maximum (k d₀ d : Nat) (hk : 2≤k) (sep : 2*k-1≤d₀) (later : d₀<d)
    (base : (balancedTree k d₀).Maximises) : (balancedTree k d).UniquelyMaximises := by
  let h := k-2
  let r := h+1
  let g₀ := d₀-(2*h+3)
  let g := d-(2*h+3)
  let i := (k-1)/2
  let j := k-1-i
  have hk' : h+2=k := by dsimp [h]; omega
  have dg : d=2*h+g+3 := by dsimp [g]; omega
  have dg₀ : d₀=2*h+g₀+3 := by dsimp [g₀]; omega
  have rg : (r:Int)=(h:Int)+1 := by dsimp [r]
  have bigger : (g₀:Int)<g := by omega
  apply unique_of_simple_ends k d (by omega) (by omega)
  intro t order diam maximum
  obtain ⟨e,f,⟨map⟩⟩ := Wiener.Centre.maximal_canonical t r g (by omega) (by omega) maximum
  let x := toTree (h+1) e; let y := toTree (h+1) f
  let a := toTree (h+1) (arm h i); let b := toTree (h+1) (arm h j)
  have size := map.order_eq.symm.trans order
  change (doubleEnd (h+1) g e f).order=(k:Int)+d at size
  simp only [doubleEnd,order_join,extendOrder,order_toTree] at size
  have budgets : Wiener.Ends.size (h+1) e + Wiener.Ends.size (h+1) f =
      Wiener.Ends.size (h+1) (arm h i) + Wiener.Ends.size (h+1) (arm h j) := by
    rw [arm_size,arm_size]; dsimp [i,j]; omega
  have ords : a.order+b.order=x.order+y.order := by
    simp only [a,b,x,y,order_toTree]; omega
  have slopes := maximum_slope h i j e f (by dsimp [i,j]; omega) (by dsimp [i,j]; omega) budgets
  change 0≤coefficient a b-coefficient x y ∧ _ at slopes
  let B := fun z => doubleEnd (h+1) z (arm h i) (arm h j)
  let C := fun z => doubleEnd (h+1) z e f
  have sameO (z : Nat) : (B z).order=(C z).order := by
    simp only [B,C,doubleEnd,order_join,extendOrder,order_toTree]; omega
  have sameD (z : Nat) : (B z).diameter=(C z).diameter := by simp only [B,C,doubleEnd_diameter]
  have iso₀ : Iso (B g₀) (balancedTree k d₀) := dg₀ ▸ balancedEndsIso k h g₀ hk'
  have baseOpt := iso₀.maximises_iff.mpr base
  have baseWin := baseOpt (C g₀) (sameO g₀).symm (sameD g₀).symm
  have newWin := (map.maximises_iff.mp maximum) (B g) (sameO g) (sameD g)
  have diff (z : Nat) : (B z).twiceW-(C z).twiceW =
      (B 0).twiceW-(C 0).twiceW + 2*(z:Int)*(coefficient a b - coefficient x y) := by
    simpa only [B,C,a,b,x,y,as_separated] using affine_gap a b x y z ords
  change (B g).twiceW ≤ (C g).twiceW at newWin
  have old := diff g₀; have new := diff g
  have tie : coefficient a b-coefficient x y=0 := by
    apply Classical.byContradiction; intro nz
    have pos := Int.mul_pos (show 0<2*((g:Int)-(g₀:Int)) by omega)
      (show 0<coefficient a b-coefficient x y by omega)
    have diff' : 2*(g:Int)*(coefficient a b-coefficient x y) -
      2*(g₀:Int)*(coefficient a b-coefficient x y) > 0 := by
      have fac : 2*(g:Int)*(coefficient a b-coefficient x y) -
          2*(g₀:Int)*(coefficient a b-coefficient x y)=
          2*((g:Int)-(g₀:Int))*(coefficient a b-coefficient x y) := by grind
      rwa [fac]
    omega
  rcases slopes.2 tie with ⟨he,hf⟩ | ⟨he,hf⟩
  · subst e; subst f; exact ⟨_,_,_,⟨map.trans (simpleEndsIso _ _ _ _)⟩⟩
  · subst e; subst f; exact ⟨_,_,_,⟨map.trans (simpleEndsIso _ _ _ _)⟩⟩

end Wiener.Paper
