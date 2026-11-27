import Wiener.EndBounds

namespace Wiener.EndBounds.K8

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D11
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(37,0,0),(73,0,0),(109,0,0),(145,0,0),(181,0,0),(217,0,0),(253,0,0),(289,0,0)],
  [(105,0,0),(169,0,0),(229,209,0),(285,273,0),(337,337,333),(385,397,389),(429,457,453),(469,513,505)],
  [(201,0,0),(289,0,0),(369,349,0),(441,429,401),(505,505,501),(561,573,577),(609,637,657),(649,693,737)],
  [(321,0,0),(429,0,0),(525,505,0),(609,597,569),(681,681,677),(741,753,757),(789,817,857),(825,869,953)],
  [(461,0,0),(585,0,0),(693,673,0),(785,773,745),(861,861,857),(921,933,937),(965,993,1045),(993,1037,1169)],
]
private theorem lev0 : validLevel 19 b 7 0 = true := by decide
private theorem lev1 : validLevel 19 b 7 1 = true := by decide
private theorem lev2 : validLevel 19 b 7 2 = true := by decide
private theorem lev3 : validLevel 19 b 7 3 = true := by decide
private theorem lev4 : validLevel 19 b 7 4 = true := by decide
private theorem chain (h : Nat) (hh : h<5) : validLevel 19 b 7 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases with e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
theorem verified : Certified 4 4 7 true :=
  contenders (h := 4) (j := 4) (r := 7) (b := b) (boundary := true) (H := 5) (good_of_levels (N := 19) (b := b) (R := 7) (H := 5) (by decide) chain) (by decide) (by decide) (by decide)
end D11

namespace D12
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(39,0,0),(77,0,0),(115,0,0),(153,0,0),(191,0,0),(229,0,0),(267,0,0),(305,0,0)],
  [(111,0,0),(179,0,0),(243,221,0),(303,289,0),(359,357,353),(411,421,413),(459,485,481),(503,545,537)],
  [(213,0,0),(307,0,0),(393,371,0),(471,457,425),(541,539,535),(603,613,613),(657,683,699),(703,745,785)],
  [(341,0,0),(457,0,0),(561,539,0),(653,639,607),(733,731,727),(801,811,811),(857,883,913),(901,943,1017)],
  [(491,0,0),(625,0,0),(743,721,0),(845,831,799),(931,929,925),(1001,1011,1011),(1055,1081,1115),(1093,1135,1249)],
  [(659,0,0),(807,0,0),(935,913,0),(1043,1029,997),(1131,1129,1125),(1199,1209,1209),(1247,1273,1317),(1275,1317,1465)],
]
private theorem lev0 : validLevel 20 b 7 0 = true := by decide
private theorem lev1 : validLevel 20 b 7 1 = true := by decide
private theorem lev2 : validLevel 20 b 7 2 = true := by decide
private theorem lev3 : validLevel 20 b 7 3 = true := by decide
private theorem lev4 : validLevel 20 b 7 4 = true := by decide
private theorem lev5 : validLevel 20 b 7 5 = true := by decide
private theorem chain (h : Nat) (hh : h<6) : validLevel 20 b 7 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases cases with e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
theorem verified : Certified 4 5 7 false :=
  contenders (h := 4) (j := 5) (r := 7) (b := b) (boundary := false) (H := 6) (good_of_levels (N := 20) (b := b) (R := 7) (H := 6) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 8 12).UniquelyMaximises :=
  unique_from_tagged 4 5 7 (by decide) (by decide) verified
end D12

namespace D13
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(41,0,0),(81,0,0),(121,0,0),(161,0,0),(201,0,0),(241,0,0),(281,0,0),(321,0,0)],
  [(117,0,0),(189,0,0),(257,233,0),(321,305,0),(381,377,373),(437,445,437),(489,513,509),(537,577,569)],
  [(225,0,0),(325,0,0),(417,393,0),(501,485,449),(577,573,569),(645,653,649),(705,729,741),(757,797,833)],
  [(361,0,0),(485,0,0),(597,573,0),(697,681,645),(785,781,777),(861,869,865),(925,949,969),(977,1017,1081)],
  [(521,0,0),(665,0,0),(793,769,0),(905,889,853),(1001,997,993),(1081,1089,1085),(1145,1169,1189),(1193,1233,1329)],
  [(701,0,0),(861,0,0),(1001,977,0),(1121,1105,1069),(1221,1217,1213),(1301,1309,1305),(1361,1385,1405),(1401,1441,1561)],
]
private theorem lev0 : validLevel 21 b 7 0 = true := by decide
private theorem lev1 : validLevel 21 b 7 1 = true := by decide
private theorem lev2 : validLevel 21 b 7 2 = true := by decide
private theorem lev3 : validLevel 21 b 7 3 = true := by decide
private theorem lev4 : validLevel 21 b 7 4 = true := by decide
private theorem lev5 : validLevel 21 b 7 5 = true := by decide
private theorem chain (h : Nat) (hh : h<6) : validLevel 21 b 7 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases cases with e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
theorem verified : Certified 5 5 7 false :=
  contenders (h := 5) (j := 5) (r := 7) (b := b) (boundary := false) (H := 6) (good_of_levels (N := 21) (b := b) (R := 7) (H := 6) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 8 13).UniquelyMaximises :=
  unique_from_tagged 5 5 7 (by decide) (by decide) verified
end D13

namespace D14
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(43,0,0),(85,0,0),(127,0,0),(169,0,0),(211,0,0),(253,0,0),(295,0,0),(337,0,0)],
  [(123,0,0),(199,0,0),(271,245,0),(339,321,0),(403,397,393),(463,469,461),(519,541,537),(571,609,601)],
  [(237,0,0),(343,0,0),(441,415,0),(531,513,473),(613,607,603),(687,693,685),(753,775,783),(811,849,881)],
  [(381,0,0),(513,0,0),(633,607,0),(741,723,683),(837,831,827),(921,927,919),(993,1015,1025),(1053,1091,1145)],
  [(551,0,0),(705,0,0),(843,817,0),(965,947,907),(1071,1065,1061),(1161,1167,1159),(1235,1257,1267),(1293,1331,1409)],
  [(743,0,0),(915,0,0),(1067,1041,0),(1199,1181,1141),(1311,1305,1301),(1403,1409,1401),(1475,1497,1507),(1527,1565,1657)],
  [(953,0,0),(1139,0,0),(1301,1275,0),(1439,1421,1381),(1553,1547,1543),(1643,1649,1641),(1709,1731,1741),(1751,1789,1905)],
]
private theorem lev0 : validLevel 22 b 7 0 = true := by decide
private theorem lev1 : validLevel 22 b 7 1 = true := by decide
private theorem lev2 : validLevel 22 b 7 2 = true := by decide
private theorem lev3 : validLevel 22 b 7 3 = true := by decide
private theorem lev4 : validLevel 22 b 7 4 = true := by decide
private theorem lev5 : validLevel 22 b 7 5 = true := by decide
private theorem lev6 : validLevel 22 b 7 6 = true := by decide
private theorem chain (h : Nat) (hh : h<7) : validLevel 22 b 7 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases cases with e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
theorem verified : Certified 5 6 7 false :=
  contenders (h := 5) (j := 6) (r := 7) (b := b) (boundary := false) (H := 7) (good_of_levels (N := 22) (b := b) (R := 7) (H := 7) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 8 14).UniquelyMaximises :=
  unique_from_tagged 5 6 7 (by decide) (by decide) verified
end D14

namespace D15
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(45,0,0),(89,0,0),(133,0,0),(177,0,0),(221,0,0),(265,0,0),(309,0,0),(353,0,0)],
  [(129,0,0),(209,0,0),(285,257,0),(357,337,0),(425,417,413),(489,493,485),(549,569,565),(605,641,633)],
  [(249,0,0),(361,0,0),(465,437,0),(561,541,497),(649,641,637),(729,733,725),(801,821,825),(865,901,929)],
  [(401,0,0),(541,0,0),(669,641,0),(785,765,721),(889,881,877),(981,985,977),(1061,1081,1085),(1129,1165,1209)],
  [(581,0,0),(745,0,0),(893,865,0),(1025,1005,961),(1141,1133,1129),(1241,1245,1237),(1325,1345,1349),(1393,1429,1489)],
  [(785,0,0),(969,0,0),(1133,1105,0),(1277,1257,1213),(1401,1393,1389),(1505,1509,1501),(1589,1609,1613),(1653,1689,1753)],
  [(1009,0,0),(1209,0,0),(1385,1357,0),(1537,1517,1473),(1665,1657,1653),(1769,1773,1765),(1849,1869,1873),(1905,1941,2017)],
]
private theorem lev0 : validLevel 23 b 7 0 = true := by decide
private theorem lev1 : validLevel 23 b 7 1 = true := by decide
private theorem lev2 : validLevel 23 b 7 2 = true := by decide
private theorem lev3 : validLevel 23 b 7 3 = true := by decide
private theorem lev4 : validLevel 23 b 7 4 = true := by decide
private theorem lev5 : validLevel 23 b 7 5 = true := by decide
private theorem lev6 : validLevel 23 b 7 6 = true := by decide
private theorem chain (h : Nat) (hh : h<7) : validLevel 23 b 7 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases cases with e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
theorem verified : Certified 6 6 7 false :=
  contenders (h := 6) (j := 6) (r := 7) (b := b) (boundary := false) (H := 7) (good_of_levels (N := 23) (b := b) (R := 7) (H := 7) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 8 15).UniquelyMaximises :=
  unique_from_tagged 6 6 7 (by decide) (by decide) verified
end D15

end Wiener.EndBounds.K8
