import Wiener.EndBounds

namespace Wiener.EndBounds.K5

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D7
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(23,0,0),(45,0,0),(67,0,0),(89,0,0),(111,0,0)],
  [(63,0,0),(99,0,0),(131,125,0),(159,161,0),(183,197,193)],
  [(117,0,0),(163,0,0),(201,195,0),(231,233,233),(253,267,279)],
]
private theorem lev0 : validLevel 12 b 4 0 = true := by decide
private theorem lev1 : validLevel 12 b 4 1 = true := by decide
private theorem lev2 : validLevel 12 b 4 2 = true := by decide
private theorem chain (h : Nat) (hh : h<3) : validLevel 12 b 4 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases cases with e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
theorem verified : Certified 2 2 4 false :=
  contenders (h := 2) (j := 2) (r := 4) (b := b) (boundary := false) (H := 3) (good_of_levels (N := 12) (b := b) (R := 4) (H := 3) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 5 7).UniquelyMaximises :=
  unique_from_tagged 2 2 4 (by decide) (by decide) verified
end D7

namespace D8
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(25,0,0),(49,0,0),(73,0,0),(97,0,0),(121,0,0)],
  [(69,0,0),(109,0,0),(145,137,0),(177,177,0),(205,217,213)],
  [(129,0,0),(181,0,0),(225,217,0),(261,261,257),(289,301,309)],
  [(201,0,0),(261,0,0),(309,301,0),(345,345,341),(369,381,401)],
]
private theorem lev0 : validLevel 13 b 4 0 = true := by decide
private theorem lev1 : validLevel 13 b 4 1 = true := by decide
private theorem lev2 : validLevel 13 b 4 2 = true := by decide
private theorem lev3 : validLevel 13 b 4 3 = true := by decide
private theorem chain (h : Nat) (hh : h<4) : validLevel 13 b 4 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases cases with e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
theorem verified : Certified 2 3 4 false :=
  contenders (h := 2) (j := 3) (r := 4) (b := b) (boundary := false) (H := 4) (good_of_levels (N := 13) (b := b) (R := 4) (H := 4) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 5 8).UniquelyMaximises :=
  unique_from_tagged 2 3 4 (by decide) (by decide) verified
end D8

namespace D9
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(27,0,0),(53,0,0),(79,0,0),(105,0,0),(131,0,0)],
  [(75,0,0),(119,0,0),(159,149,0),(195,193,0),(227,237,233)],
  [(141,0,0),(199,0,0),(249,239,0),(291,289,281),(325,335,339)],
  [(221,0,0),(289,0,0),(345,335,0),(389,387,379),(421,431,441)],
]
private theorem lev0 : validLevel 14 b 4 0 = true := by decide
private theorem lev1 : validLevel 14 b 4 1 = true := by decide
private theorem lev2 : validLevel 14 b 4 2 = true := by decide
private theorem lev3 : validLevel 14 b 4 3 = true := by decide
private theorem chain (h : Nat) (hh : h<4) : validLevel 14 b 4 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases cases with e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
theorem verified : Certified 3 3 4 false :=
  contenders (h := 3) (j := 3) (r := 4) (b := b) (boundary := false) (H := 4) (good_of_levels (N := 14) (b := b) (R := 4) (H := 4) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 5 9).UniquelyMaximises :=
  unique_from_tagged 3 3 4 (by decide) (by decide) verified
end D9

end Wiener.EndBounds.K5
