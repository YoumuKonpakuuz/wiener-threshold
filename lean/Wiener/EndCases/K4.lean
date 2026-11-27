import Wiener.EndBounds

namespace Wiener.EndBounds.K4

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D5
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(17,0,0),(33,0,0),(49,0,0),(65,0,0)],
  [(45,0,0),(69,0,0),(89,89,0),(105,113,0)],
]
private theorem lev0 : validLevel 9 b 3 0 = true := by decide
private theorem lev1 : validLevel 9 b 3 1 = true := by decide
private theorem chain (h : Nat) (hh : h<2) : validLevel 9 b 3 h = true := by
  have cases : h=0 ∨ h=1 := by omega
  rcases cases with e | e
  · subst h; exact lev0
  · subst h; exact lev1
theorem verified : Certified 1 1 3 true :=
  contenders (h := 1) (j := 1) (r := 3) (b := b) (boundary := true) (H := 2) (good_of_levels (N := 9) (b := b) (R := 3) (H := 2) (by decide) chain) (by decide) (by decide) (by decide)
end D5

namespace D6
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(19,0,0),(37,0,0),(55,0,0),(73,0,0)],
  [(51,0,0),(79,0,0),(103,101,0),(123,129,0)],
  [(93,0,0),(127,0,0),(153,151,0),(171,177,185)],
]
private theorem lev0 : validLevel 10 b 3 0 = true := by decide
private theorem lev1 : validLevel 10 b 3 1 = true := by decide
private theorem lev2 : validLevel 10 b 3 2 = true := by decide
private theorem chain (h : Nat) (hh : h<3) : validLevel 10 b 3 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases cases with e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
theorem verified : Certified 1 2 3 false :=
  contenders (h := 1) (j := 2) (r := 3) (b := b) (boundary := false) (H := 3) (good_of_levels (N := 10) (b := b) (R := 3) (H := 3) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 4 6).UniquelyMaximises :=
  unique_from_tagged 1 2 3 (by decide) (by decide) verified
end D6

namespace D7
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(21,0,0),(41,0,0),(61,0,0),(81,0,0)],
  [(57,0,0),(89,0,0),(117,113,0),(141,145,0)],
  [(105,0,0),(145,0,0),(177,173,0),(201,205,209)],
]
private theorem lev0 : validLevel 11 b 3 0 = true := by decide
private theorem lev1 : validLevel 11 b 3 1 = true := by decide
private theorem lev2 : validLevel 11 b 3 2 = true := by decide
private theorem chain (h : Nat) (hh : h<3) : validLevel 11 b 3 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases cases with e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
theorem verified : Certified 2 2 3 false :=
  contenders (h := 2) (j := 2) (r := 3) (b := b) (boundary := false) (H := 3) (good_of_levels (N := 11) (b := b) (R := 3) (H := 3) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 4 7).UniquelyMaximises :=
  unique_from_tagged 2 2 3 (by decide) (by decide) verified
end D7

end Wiener.EndBounds.K4
