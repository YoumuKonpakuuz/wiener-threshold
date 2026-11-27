import Wiener.EndBounds

namespace Wiener.EndBounds.K6

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D8
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(27,0,0),(53,0,0),(79,0,0),(105,0,0),(131,0,0),(157,0,0)],
  [(75,0,0),(119,0,0),(159,149,0),(195,193,0),(227,237,233),(255,277,269)],
  [(141,0,0),(199,0,0),(249,239,0),(291,289,281),(325,335,339),(351,373,397)],
  [(221,0,0),(289,0,0),(345,335,0),(389,387,379),(421,431,441),(441,463,509)],
]
private theorem lev0 : validLevel 14 b 5 0 = true := by decide
private theorem lev1 : validLevel 14 b 5 1 = true := by decide
private theorem lev2 : validLevel 14 b 5 2 = true := by decide
private theorem lev3 : validLevel 14 b 5 3 = true := by decide
private theorem chain (h : Nat) (hh : h<4) : validLevel 14 b 5 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases cases with e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
theorem verified : Certified 2 3 5 false :=
  contenders (h := 2) (j := 3) (r := 5) (b := b) (boundary := false) (H := 4) (good_of_levels (N := 14) (b := b) (R := 5) (H := 4) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 6 8).UniquelyMaximises :=
  unique_from_tagged 2 3 5 (by decide) (by decide) verified
end D8

namespace D9
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(29,0,0),(57,0,0),(85,0,0),(113,0,0),(141,0,0),(169,0,0)],
  [(81,0,0),(129,0,0),(173,161,0),(213,209,0),(249,257,253),(281,301,293)],
  [(153,0,0),(217,0,0),(273,261,0),(321,317,305),(361,369,369),(393,413,433)],
  [(241,0,0),(317,0,0),(381,369,0),(433,429,417),(473,481,481),(501,521,557)],
]
private theorem lev0 : validLevel 15 b 5 0 = true := by decide
private theorem lev1 : validLevel 15 b 5 1 = true := by decide
private theorem lev2 : validLevel 15 b 5 2 = true := by decide
private theorem lev3 : validLevel 15 b 5 3 = true := by decide
private theorem chain (h : Nat) (hh : h<4) : validLevel 15 b 5 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases cases with e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
theorem verified : Certified 3 3 5 false :=
  contenders (h := 3) (j := 3) (r := 5) (b := b) (boundary := false) (H := 4) (good_of_levels (N := 15) (b := b) (R := 5) (H := 4) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 6 9).UniquelyMaximises :=
  unique_from_tagged 3 3 5 (by decide) (by decide) verified
end D9

namespace D10
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(31,0,0),(61,0,0),(91,0,0),(121,0,0),(151,0,0),(181,0,0)],
  [(87,0,0),(139,0,0),(187,173,0),(231,225,0),(271,277,273),(307,325,317)],
  [(165,0,0),(235,0,0),(297,283,0),(351,345,329),(397,403,399),(435,453,469)],
  [(261,0,0),(345,0,0),(417,403,0),(477,471,455),(525,531,527),(561,579,605)],
  [(371,0,0),(465,0,0),(543,529,0),(605,599,583),(651,657,653),(681,699,741)],
]
private theorem lev0 : validLevel 16 b 5 0 = true := by decide
private theorem lev1 : validLevel 16 b 5 1 = true := by decide
private theorem lev2 : validLevel 16 b 5 2 = true := by decide
private theorem lev3 : validLevel 16 b 5 3 = true := by decide
private theorem lev4 : validLevel 16 b 5 4 = true := by decide
private theorem chain (h : Nat) (hh : h<5) : validLevel 16 b 5 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases with e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
theorem verified : Certified 3 4 5 false :=
  contenders (h := 3) (j := 4) (r := 5) (b := b) (boundary := false) (H := 5) (good_of_levels (N := 16) (b := b) (R := 5) (H := 5) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 6 10).UniquelyMaximises :=
  unique_from_tagged 3 4 5 (by decide) (by decide) verified
end D10

namespace D11
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(33,0,0),(65,0,0),(97,0,0),(129,0,0),(161,0,0),(193,0,0)],
  [(93,0,0),(149,0,0),(201,185,0),(249,241,0),(293,297,293),(333,349,341)],
  [(177,0,0),(253,0,0),(321,305,0),(381,373,353),(433,437,433),(477,493,505)],
  [(281,0,0),(373,0,0),(453,437,0),(521,513,493),(577,581,577),(621,637,653)],
  [(401,0,0),(505,0,0),(593,577,0),(665,657,637),(721,725,721),(761,777,801)],
]
private theorem lev0 : validLevel 17 b 5 0 = true := by decide
private theorem lev1 : validLevel 17 b 5 1 = true := by decide
private theorem lev2 : validLevel 17 b 5 2 = true := by decide
private theorem lev3 : validLevel 17 b 5 3 = true := by decide
private theorem lev4 : validLevel 17 b 5 4 = true := by decide
private theorem chain (h : Nat) (hh : h<5) : validLevel 17 b 5 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases with e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
theorem verified : Certified 4 4 5 false :=
  contenders (h := 4) (j := 4) (r := 5) (b := b) (boundary := false) (H := 5) (good_of_levels (N := 17) (b := b) (R := 5) (H := 5) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 6 11).UniquelyMaximises :=
  unique_from_tagged 4 4 5 (by decide) (by decide) verified
end D11

end Wiener.EndBounds.K6
