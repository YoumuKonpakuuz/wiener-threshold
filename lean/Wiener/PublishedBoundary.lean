import Wiener.BoundaryCount
import Wiener.SmallGlobal
import Wiener.EndCases.K8
import Wiener.EndCases.K10
import Wiener.EndCases.K12
import Wiener.EndCases.K13
import Wiener.EndCases.K14
import Wiener.EndCases.K15
import Wiener.EndCases.K17

namespace Wiener.PublishedBoundary
open Wiener.Trees Wiener.Trees.Tree Wiener.Ties Wiener.EndBounds

private theorem tagged_row (k h j : Nat) (hk : 8≤k) (hj : h≤j+1) (jh : j≤h+1)
    (gap : h+j=atBoundaryGap k) (row : Certified (h+1) (j+1) (k-1) true)
    (T : Tree) (order : T.order=(claimedThreshold k:Int)-1) (diam : T.diameter=T.order-k) :
    T.Maximises ↔ Family (atBoundaryGap k) ((k-1)/2) (k/2) T := by
  have n := gap_formula k hk
  rw [←gap] at n
  have cast := threshold_cast k
  have result := SmallTies.boundary_from_tagged h j (k-1) k (by omega) hj jh n row T
    (by omega) (by omega)
  rwa [gap] at result

private theorem exact_rows (k : Nat) (T : Tree)
    (rows : k=8 ∨ k=10 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=17)
    (order : T.order=(claimedThreshold k:Int)-1) (diam : T.diameter=T.order-k) :
    T.Maximises ↔ Family (atBoundaryGap k) ((k-1)/2) (k/2) T := by
  rcases rows with h|h|h|h|h|h|h
  · subst k; exact tagged_row 8 3 3 (by decide) (by decide) (by decide) (by decide) EndBounds.K8.D11.verified T order diam
  · subst k; exact tagged_row 10 5 5 (by decide) (by decide) (by decide) (by decide) EndBounds.K10.D15.verified T order diam
  · subst k; exact tagged_row 12 8 8 (by decide) (by decide) (by decide) (by decide) EndBounds.K12.D21.verified T order diam
  · subst k; exact tagged_row 13 7 8 (by decide) (by decide) (by decide) (by decide) EndBounds.K13.D20.verified T order diam
  · subst k; exact tagged_row 14 11 11 (by decide) (by decide) (by decide) (by decide) EndBounds.K14.D27.verified T order diam
  · subst k; exact tagged_row 15 10 11 (by decide) (by decide) (by decide) (by decide) EndBounds.K15.D26.verified T order diam
  · subst k; exact tagged_row 17 14 15 (by decide) (by decide) (by decide) (by decide) EndBounds.K17.D34.verified T order diam

/-- The complete boundary classification across the computational and
analytic parts, including k=8 and k=10 where the same conclusion holds. -/
theorem boundary_iff (k : Nat) (hk : k=8 ∨ k=10 ∨ 12≤k) (T : Tree)
    (order : T.order=(claimedThreshold k:Int)-1) (diam : T.diameter=T.order-k) :
    T.Maximises ↔ Family (atBoundaryGap k) ((k-1)/2) (k/2) T := by
  by_cases large : 24≤k
  · exact Ties.at_sharp_boundary k large T order diam
  by_cases mid : SmallFork.allowed k
  · exact SmallFork.at_sharp_boundary k mid T order diam
  exact exact_rows k T (by unfold SmallFork.allowed at mid; omega) order diam

/-- At the transition order every displayed representative is a maximiser,
every maximiser is isometric to a displayed representative, and the
pairwise nonisomorphic list has length two for even k and three for odd k. -/
theorem complete_boundary (k : Nat) (hk : k=8 ∨ k=10 ∨ 12≤k) : CompleteBoundary k :=
  complete_of_classes k (by omega) (boundary_iff k hk)

end Wiener.PublishedBoundary

