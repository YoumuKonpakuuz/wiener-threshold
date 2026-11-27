import Wiener.EndBounds

namespace Wiener.EndBounds.K3

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D5
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0)],
  [(15,0,0),(29,0,0),(43,0,0)],
  [(39,0,0),(59,0,0),(75,77,0)],
]
private theorem lev0 : validLevel 8 b 2 0 = true := by decide
private theorem lev1 : validLevel 8 b 2 1 = true := by decide
private theorem chain (h : Nat) (hh : h<2) : validLevel 8 b 2 h = true := by
  have cases : h=0 ∨ h=1 := by omega
  rcases cases with e | e
  · subst h; exact lev0
  · subst h; exact lev1
theorem verified : Certified 1 1 2 false :=
  contenders (h := 1) (j := 1) (r := 2) (b := b) (boundary := false) (H := 2) (good_of_levels (N := 8) (b := b) (R := 2) (H := 2) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 3 5).UniquelyMaximises :=
  unique_from_tagged 1 1 2 (by decide) (by decide) verified
end D5

end Wiener.EndBounds.K3
