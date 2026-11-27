import Wiener.EndBounds

namespace Wiener.EndBounds.K7

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D9
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(31,0,0),(61,0,0),(91,0,0),(121,0,0),(151,0,0),(181,0,0),(211,0,0)],
  [(87,0,0),(139,0,0),(187,173,0),(231,225,0),(271,277,273),(307,325,317),(339,373,369)],
  [(165,0,0),(235,0,0),(297,283,0),(351,345,329),(397,403,399),(435,453,469),(465,499,531)],
  [(261,0,0),(345,0,0),(417,403,0),(477,471,455),(525,531,527),(561,579,605),(585,619,689)],
]
private theorem lev0 : validLevel 16 b 6 0 = true := by decide
private theorem lev1 : validLevel 16 b 6 1 = true := by decide
private theorem lev2 : validLevel 16 b 6 2 = true := by decide
private theorem lev3 : validLevel 16 b 6 3 = true := by decide
private theorem chain (h : Nat) (hh : h<4) : validLevel 16 b 6 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases cases with e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
theorem verified : Certified 3 3 6 false :=
  contenders (h := 3) (j := 3) (r := 6) (b := b) (boundary := false) (H := 4) (good_of_levels (N := 16) (b := b) (R := 6) (H := 4) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 7 9).UniquelyMaximises :=
  unique_from_tagged 3 3 6 (by decide) (by decide) verified
end D9

namespace D10
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(33,0,0),(65,0,0),(97,0,0),(129,0,0),(161,0,0),(193,0,0),(225,0,0)],
  [(93,0,0),(149,0,0),(201,185,0),(249,241,0),(293,297,293),(333,349,341),(369,401,397)],
  [(177,0,0),(253,0,0),(321,305,0),(381,373,353),(433,437,433),(477,493,505),(513,545,573)],
  [(281,0,0),(373,0,0),(453,437,0),(521,513,493),(577,581,577),(621,637,653),(653,685,745)],
  [(401,0,0),(505,0,0),(593,577,0),(665,657,637),(721,725,721),(761,777,801),(785,817,905)],
]
private theorem lev0 : validLevel 17 b 6 0 = true := by decide
private theorem lev1 : validLevel 17 b 6 1 = true := by decide
private theorem lev2 : validLevel 17 b 6 2 = true := by decide
private theorem lev3 : validLevel 17 b 6 3 = true := by decide
private theorem lev4 : validLevel 17 b 6 4 = true := by decide
private theorem chain (h : Nat) (hh : h<5) : validLevel 17 b 6 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases with e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
theorem verified : Certified 3 4 6 false :=
  contenders (h := 3) (j := 4) (r := 6) (b := b) (boundary := false) (H := 5) (good_of_levels (N := 17) (b := b) (R := 6) (H := 5) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 7 10).UniquelyMaximises :=
  unique_from_tagged 3 4 6 (by decide) (by decide) verified
end D10

namespace D11
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(35,0,0),(69,0,0),(103,0,0),(137,0,0),(171,0,0),(205,0,0),(239,0,0)],
  [(99,0,0),(159,0,0),(215,197,0),(267,257,0),(315,317,313),(359,373,365),(399,429,425)],
  [(189,0,0),(271,0,0),(345,327,0),(411,401,377),(469,471,467),(519,533,541),(561,591,615)],
  [(301,0,0),(401,0,0),(489,471,0),(565,555,531),(629,631,627),(681,695,703),(721,751,801)],
  [(431,0,0),(545,0,0),(643,625,0),(725,715,691),(791,793,789),(841,855,863),(875,905,975)],
]
private theorem lev0 : validLevel 18 b 6 0 = true := by decide
private theorem lev1 : validLevel 18 b 6 1 = true := by decide
private theorem lev2 : validLevel 18 b 6 2 = true := by decide
private theorem lev3 : validLevel 18 b 6 3 = true := by decide
private theorem lev4 : validLevel 18 b 6 4 = true := by decide
private theorem chain (h : Nat) (hh : h<5) : validLevel 18 b 6 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases with e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
theorem verified : Certified 4 4 6 false :=
  contenders (h := 4) (j := 4) (r := 6) (b := b) (boundary := false) (H := 5) (good_of_levels (N := 18) (b := b) (R := 6) (H := 5) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 7 11).UniquelyMaximises :=
  unique_from_tagged 4 4 6 (by decide) (by decide) verified
end D11

namespace D12
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(37,0,0),(73,0,0),(109,0,0),(145,0,0),(181,0,0),(217,0,0),(253,0,0)],
  [(105,0,0),(169,0,0),(229,209,0),(285,273,0),(337,337,333),(385,397,389),(429,457,453)],
  [(201,0,0),(289,0,0),(369,349,0),(441,429,401),(505,505,501),(561,573,577),(609,637,657)],
  [(321,0,0),(429,0,0),(525,505,0),(609,597,569),(681,681,677),(741,753,757),(789,817,857)],
  [(461,0,0),(585,0,0),(693,673,0),(785,773,745),(861,861,857),(921,933,937),(965,993,1045)],
  [(617,0,0),(753,0,0),(869,849,0),(965,953,925),(1041,1041,1037),(1097,1109,1113),(1133,1161,1233)],
]
private theorem lev0 : validLevel 19 b 6 0 = true := by decide
private theorem lev1 : validLevel 19 b 6 1 = true := by decide
private theorem lev2 : validLevel 19 b 6 2 = true := by decide
private theorem lev3 : validLevel 19 b 6 3 = true := by decide
private theorem lev4 : validLevel 19 b 6 4 = true := by decide
private theorem lev5 : validLevel 19 b 6 5 = true := by decide
private theorem chain (h : Nat) (hh : h<6) : validLevel 19 b 6 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases cases with e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
theorem verified : Certified 4 5 6 false :=
  contenders (h := 4) (j := 5) (r := 6) (b := b) (boundary := false) (H := 6) (good_of_levels (N := 19) (b := b) (R := 6) (H := 6) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 7 12).UniquelyMaximises :=
  unique_from_tagged 4 5 6 (by decide) (by decide) verified
end D12

namespace D13
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(39,0,0),(77,0,0),(115,0,0),(153,0,0),(191,0,0),(229,0,0),(267,0,0)],
  [(111,0,0),(179,0,0),(243,221,0),(303,289,0),(359,357,353),(411,421,413),(459,485,481)],
  [(213,0,0),(307,0,0),(393,371,0),(471,457,425),(541,539,535),(603,613,613),(657,683,699)],
  [(341,0,0),(457,0,0),(561,539,0),(653,639,607),(733,731,727),(801,811,811),(857,883,913)],
  [(491,0,0),(625,0,0),(743,721,0),(845,831,799),(931,929,925),(1001,1011,1011),(1055,1081,1115)],
  [(659,0,0),(807,0,0),(935,913,0),(1043,1029,997),(1131,1129,1125),(1199,1209,1209),(1247,1273,1317)],
]
private theorem lev0 : validLevel 20 b 6 0 = true := by decide
private theorem lev1 : validLevel 20 b 6 1 = true := by decide
private theorem lev2 : validLevel 20 b 6 2 = true := by decide
private theorem lev3 : validLevel 20 b 6 3 = true := by decide
private theorem lev4 : validLevel 20 b 6 4 = true := by decide
private theorem lev5 : validLevel 20 b 6 5 = true := by decide
private theorem chain (h : Nat) (hh : h<6) : validLevel 20 b 6 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases cases with e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
theorem verified : Certified 5 5 6 false :=
  contenders (h := 5) (j := 5) (r := 6) (b := b) (boundary := false) (H := 6) (good_of_levels (N := 20) (b := b) (R := 6) (H := 6) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 7 13).UniquelyMaximises :=
  unique_from_tagged 5 5 6 (by decide) (by decide) verified
end D13

end Wiener.EndBounds.K7
