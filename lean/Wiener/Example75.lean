import Wiener.Example101
import Wiener.Ties
import Wiener.Threshold

/-! Exact fixed-diameter comparison in the manuscript. `twiceW` is the
ordered sum over vertices, so an ordinary Wiener index is half of it. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Wiener.Example75
open Wiener.Trees Wiener.Trees.Tree Wiener.Paper Wiener.EndCheck Wiener.FiniteDP

private theorem from_winner {n : Nat} {d w : Int} (t : Tree) (mx : t.Maximises)
    (o : t.order=(n:Int)) (di : t.diameter=d) (ww : t.twiceW=2*w) : IsMaximum n d w := by
  refine ⟨⟨t,o,di,ww⟩,?_⟩
  intro u ou du
  rw [←ww]
  exact mx u (ou.trans o.symm) (du.trans di.symm)

private theorem convert_value (t : Tree) (x : Int) (h : (stats t).w2=x) : t.twiceW=x :=
  (congrArg Stats.w2 (stats_eq t)).symm.trans h

theorem order99 : IsMaximum 99 75 148888 := by
  let t := Wiener.Ties.form (Wiener.Ties.atBoundaryGap 24) 11 12 false false
  have win : t.Maximises := (Wiener.Ties.boundary_winners 24 (by decide)).1
  apply from_winner t win (by decide) (by decide)
  exact convert_value t _ (by decide)

theorem order100 : IsMaximum 100 75 152662 := by
  have win := above_large 25 75 (by decide) (by decide)
  apply from_winner (balancedTree 25 75) win.1 (by decide) (by decide)
  exact convert_value _ _ (by decide)

theorem order101 : IsMaximum 101 75 156450 := Wiener.EndBounds.Example101.maximum

theorem broom_scores :
    (balancedTree 24 75).twiceW=2*148888 ∧
    (balancedTree 25 75).twiceW=2*152662 ∧
    (balancedTree 26 75).twiceW=2*(156450-12) :=
  ⟨convert_value _ _ (by decide), convert_value _ _ (by decide), convert_value _ _ (by decide)⟩

theorem tied_unique_beaten :
    (balancedTree 24 75).Maximises ∧ ¬ (balancedTree 24 75).UniquelyMaximises ∧
    (balancedTree 25 75).UniquelyMaximises ∧ ¬ (balancedTree 26 75).Maximises := by
  refine ⟨?_,?_,above_large 25 75 (by decide) (by decide),?_⟩
  · intro u ou du
    rw [broom_scores.1]
    exact order99.2 _ (ou.trans (by decide)) (du.trans (by decide))
  · intro win
    exact boundary_not_uniquely_maximising 24 71 (by decide) (by decide) (by decide)
      ((unique_iff (toPaperBroom 24 71)).mpr win)
  · intro win
    obtain ⟨t,ot,dt,wt⟩ := order101.1
    have bound := win t (ot.trans (by decide)) (dt.trans (by decide))
    rw [broom_scores.2.2,wt] at bound
    omega

end Wiener.Example75
