import Wiener.SmallEnd
import Wiener.Ties
import Wiener.Threshold

namespace Wiener.SmallFork
open Wiener.Trees Wiener.Trees.Tree Wiener.Ends Wiener.Paper Wiener.Ties Wiener.Centre

private theorem range_of_allowed (k : Nat) (hk : allowed k) : 8≤k ∧ k≤23 := by
  unfold allowed at hk; omega

private theorem boundary_ge (k : Nat) (hk : allowed k) : 3*(k:Int)-1 ≤ Wiener.Fork.boundary (k/2 : Nat) := by
  rcases hk with h|h|h|h|h|h|h <;> subst k <;> decide

/-- The unique balanced tree among all trees after the tested fork bound,
whenever the two-end decomposition applies. -/
theorem above_from (k d : Nat) (hk : 8≤k ∧ k≤23) (hd : 2*(k-1)+1 ≤ d)
    (minOrder : fromOrder k ≤ (k:Int)+d) (above : Wiener.Fork.boundary (k/2 : Nat) < (k:Int)+d) :
    (balancedTree k d).UniquelyMaximises := by
  let h := k-2
  let r := h+1
  let g := d-2*r-1
  have rk : r+1=k := by dsimp [r,h]; omega
  have gd : (d:Int)=2*(r:Int)+(g:Int)+1 := by dsimp [g]; omega
  apply unique_of_simple_ends k d (by omega) (by omega)
  intro t order diam opt
  obtain ⟨e,f,⟨iso⟩⟩ := maximal_canonical t r g (by omega) (by omega) opt
  have count := iso.order_eq.symm.trans order
  have height := iso.diameter_eq.symm.trans diam
  change (doubleEnd (h+1) g e f).order=(k:Int)+d at count
  change (doubleEnd (h+1) g e f).diameter=(d:Int) at height
  obtain ⟨c,d'⟩ := classify_both_from e f k hk (iso.maximises_iff.mp opt) (by omega) (by omega)
  rcases c with ⟨a,rfl⟩ | ⟨bad,_⟩
  · rcases d' with ⟨b,rfl⟩ | ⟨bad,_⟩
    · exact ⟨h+g+h,a,b,⟨iso.trans (simpleEndsIso h g a b)⟩⟩
    · omega
  · omega

theorem above (k d : Nat) (hk : allowed k) (hn : Wiener.Fork.boundary (k/2 : Nat) < (k:Int)+d) :
    (balancedTree k d).UniquelyMaximises := by
  have b := boundary_ge k hk
  have range := range_of_allowed k hk
  exact above_from k d range (by omega) (by rw [allowed_from k hk]; omega) hn

theorem least_threshold (k : Nat) (hk : allowed k) : LeastThreshold k (claimedThreshold k) := by
  have b := boundary_ge k hk
  have range := range_of_allowed k hk
  have ic := threshold_cast k
  refine ⟨⟨by omega,?_⟩,fun N v=>eventual_lower k N range.1 v⟩
  intro n hn
  apply above k _ hk
  omega

theorem at_sharp_boundary (k : Nat) (hk : allowed k) (T : Tree)
    (order : T.order=(claimedThreshold k:Int)-1) (diam : T.diameter=T.order-k) :
    T.Maximises ↔ Family (atBoundaryGap k) ((k-1)/2) (k/2) T := by
  let G := atBoundaryGap k
  let m := k/2
  let h := k-3
  let g := G-2*h
  have range := range_of_allowed k hk
  have bound := boundary_ge k hk
  have cast := threshold_cast k
  have g0 : (G:Int)+k+5 = Wiener.Fork.boundary (k/2 : Nat) := by
    change (atBoundaryGap k:Int)+k+5 = Wiener.Fork.boundary (k/2 : Nat)
    rcases hk with w|w|w|w|w|w|w <;> subst k <;> decide
  have gsum : h+g+h=G := by dsimp [h,g]; omega
  apply iff_of_boundary_necessity k G T (by omega) _ g0 (by omega) (by omega)
  intro U ord di opt
  obtain ⟨e,f,⟨iso⟩⟩ := maximal_canonical U (h+2) g (by dsimp [h] at *; omega) (by dsimp [h] at *; omega) opt
  have ci := iso.order_eq.symm.trans ord
  have cd := iso.diameter_eq.symm.trans di
  change (doubleEnd (h+2) g e f).order=(G:Int)+k+5 at ci
  change (doubleEnd (h+2) g e f).diameter=(G:Int)+5 at cd
  have ⟨le,ri⟩ := classify_both e f k hk (iso.maximises_iff.mp opt)
    (by change _ ≤ (doubleEnd (h+2) g e f).order; omega)
    (by change (doubleEnd (h+2) g e f).order - (doubleEnd (h+2) g e f).diameter = _; omega)
  obtain ⟨l,s,lcnt,ls,⟨il⟩⟩ := identified h m e le
  obtain ⟨r,t,rcnt,rt,⟨ir⟩⟩ := identified h m f ri
  have iden := iso.trans (identifiedPair h g l r s t e f il ir)
  rw [gsum] at iden
  exact family_of_tip_representation k G U (by omega) g0 ord opt l r s t iden ls rt

end Wiener.SmallFork
