import Wiener.EndBounds

namespace Wiener.EndBounds.K9

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D11
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(39,0,0),(77,0,0),(115,0,0),(153,0,0),(191,0,0),(229,0,0),(267,0,0),(305,0,0),(343,0,0)],
  [(111,0,0),(179,0,0),(243,221,0),(303,289,0),(359,357,353),(411,421,413),(459,485,481),(503,545,537),(543,605,601)],
  [(213,0,0),(307,0,0),(393,371,0),(471,457,425),(541,539,535),(603,613,613),(657,683,699),(703,745,785),(741,803,863)],
  [(341,0,0),(457,0,0),(561,539,0),(653,639,607),(733,731,727),(801,811,811),(857,883,913),(901,943,1017),(933,995,1121)],
  [(491,0,0),(625,0,0),(743,721,0),(845,831,799),(931,929,925),(1001,1011,1011),(1055,1081,1115),(1093,1135,1249),(1115,1177,1367)],
]
private theorem lev0 : validLevel 20 b 8 0 = true := by decide
private theorem lev1 : validLevel 20 b 8 1 = true := by decide
private theorem lev2 : validLevel 20 b 8 2 = true := by decide
private theorem lev3 : validLevel 20 b 8 3 = true := by decide
private theorem lev4 : validLevel 20 b 8 4 = true := by decide
private theorem chain (h : Nat) (hh : h<5) : validLevel 20 b 8 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases with e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
theorem verified : Certified 4 4 8 false :=
  contenders (h := 4) (j := 4) (r := 8) (b := b) (boundary := false) (H := 5) (good_of_levels (N := 20) (b := b) (R := 8) (H := 5) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 9 11).UniquelyMaximises :=
  unique_from_tagged 4 4 8 (by decide) (by decide) verified
end D11

namespace D12
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(41,0,0),(81,0,0),(121,0,0),(161,0,0),(201,0,0),(241,0,0),(281,0,0),(321,0,0),(361,0,0)],
  [(117,0,0),(189,0,0),(257,233,0),(321,305,0),(381,377,373),(437,445,437),(489,513,509),(537,577,569),(581,641,637)],
  [(225,0,0),(325,0,0),(417,393,0),(501,485,449),(577,573,569),(645,653,649),(705,729,741),(757,797,833),(801,861,917)],
  [(361,0,0),(485,0,0),(597,573,0),(697,681,645),(785,781,777),(861,869,865),(925,949,969),(977,1017,1081),(1017,1077,1193)],
  [(521,0,0),(665,0,0),(793,769,0),(905,889,853),(1001,997,993),(1081,1089,1085),(1145,1169,1189),(1193,1233,1329),(1225,1285,1457)],
  [(701,0,0),(861,0,0),(1001,977,0),(1121,1105,1069),(1221,1217,1213),(1301,1309,1305),(1361,1385,1405),(1401,1441,1561),(1421,1481,1721)],
]
private theorem lev0 : validLevel 21 b 8 0 = true := by decide
private theorem lev1 : validLevel 21 b 8 1 = true := by decide
private theorem lev2 : validLevel 21 b 8 2 = true := by decide
private theorem lev3 : validLevel 21 b 8 3 = true := by decide
private theorem lev4 : validLevel 21 b 8 4 = true := by decide
private theorem lev5 : validLevel 21 b 8 5 = true := by decide
private theorem chain (h : Nat) (hh : h<6) : validLevel 21 b 8 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases cases with e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
theorem verified : Certified 4 5 8 false :=
  contenders (h := 4) (j := 5) (r := 8) (b := b) (boundary := false) (H := 6) (good_of_levels (N := 21) (b := b) (R := 8) (H := 6) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 9 12).UniquelyMaximises :=
  unique_from_tagged 4 5 8 (by decide) (by decide) verified
end D12

namespace D13
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(43,0,0),(85,0,0),(127,0,0),(169,0,0),(211,0,0),(253,0,0),(295,0,0),(337,0,0),(379,0,0)],
  [(123,0,0),(199,0,0),(271,245,0),(339,321,0),(403,397,393),(463,469,461),(519,541,537),(571,609,601),(619,677,673)],
  [(237,0,0),(343,0,0),(441,415,0),(531,513,473),(613,607,603),(687,693,685),(753,775,783),(811,849,881),(861,919,971)],
  [(381,0,0),(513,0,0),(633,607,0),(741,723,683),(837,831,827),(921,927,919),(993,1015,1025),(1053,1091,1145),(1101,1159,1265)],
  [(551,0,0),(705,0,0),(843,817,0),(965,947,907),(1071,1065,1061),(1161,1167,1159),(1235,1257,1267),(1293,1331,1409),(1335,1393,1547)],
  [(743,0,0),(915,0,0),(1067,1041,0),(1199,1181,1141),(1311,1305,1301),(1403,1409,1401),(1475,1497,1507),(1527,1565,1657),(1559,1617,1829)],
]
private theorem lev0 : validLevel 22 b 8 0 = true := by decide
private theorem lev1 : validLevel 22 b 8 1 = true := by decide
private theorem lev2 : validLevel 22 b 8 2 = true := by decide
private theorem lev3 : validLevel 22 b 8 3 = true := by decide
private theorem lev4 : validLevel 22 b 8 4 = true := by decide
private theorem lev5 : validLevel 22 b 8 5 = true := by decide
private theorem chain (h : Nat) (hh : h<6) : validLevel 22 b 8 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
  rcases cases with e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
theorem verified : Certified 5 5 8 false :=
  contenders (h := 5) (j := 5) (r := 8) (b := b) (boundary := false) (H := 6) (good_of_levels (N := 22) (b := b) (R := 8) (H := 6) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 9 13).UniquelyMaximises :=
  unique_from_tagged 5 5 8 (by decide) (by decide) verified
end D13

namespace D14
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(45,0,0),(89,0,0),(133,0,0),(177,0,0),(221,0,0),(265,0,0),(309,0,0),(353,0,0),(397,0,0)],
  [(129,0,0),(209,0,0),(285,257,0),(357,337,0),(425,417,413),(489,493,485),(549,569,565),(605,641,633),(657,713,709)],
  [(249,0,0),(361,0,0),(465,437,0),(561,541,497),(649,641,637),(729,733,725),(801,821,825),(865,901,929),(921,977,1025)],
  [(401,0,0),(541,0,0),(669,641,0),(785,765,721),(889,881,877),(981,985,977),(1061,1081,1085),(1129,1165,1209),(1185,1241,1337)],
  [(581,0,0),(745,0,0),(893,865,0),(1025,1005,961),(1141,1133,1129),(1241,1245,1237),(1325,1345,1349),(1393,1429,1489),(1445,1501,1637)],
  [(785,0,0),(969,0,0),(1133,1105,0),(1277,1257,1213),(1401,1393,1389),(1505,1509,1501),(1589,1609,1613),(1653,1689,1753),(1697,1753,1937)],
  [(1009,0,0),(1209,0,0),(1385,1357,0),(1537,1517,1473),(1665,1657,1653),(1769,1773,1765),(1849,1869,1873),(1905,1941,2017),(1937,1993,2217)],
]
private theorem lev0 : validLevel 23 b 8 0 = true := by decide
private theorem lev1 : validLevel 23 b 8 1 = true := by decide
private theorem lev2 : validLevel 23 b 8 2 = true := by decide
private theorem lev3 : validLevel 23 b 8 3 = true := by decide
private theorem lev4 : validLevel 23 b 8 4 = true := by decide
private theorem lev5 : validLevel 23 b 8 5 = true := by decide
private theorem lev6 : validLevel 23 b 8 6 = true := by decide
private theorem chain (h : Nat) (hh : h<7) : validLevel 23 b 8 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases cases with e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
theorem verified : Certified 5 6 8 false :=
  contenders (h := 5) (j := 6) (r := 8) (b := b) (boundary := false) (H := 7) (good_of_levels (N := 23) (b := b) (R := 8) (H := 7) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 9 14).UniquelyMaximises :=
  unique_from_tagged 5 6 8 (by decide) (by decide) verified
end D14

namespace D15
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(47,0,0),(93,0,0),(139,0,0),(185,0,0),(231,0,0),(277,0,0),(323,0,0),(369,0,0),(415,0,0)],
  [(135,0,0),(219,0,0),(299,269,0),(375,353,0),(447,437,433),(515,517,509),(579,597,593),(639,673,665),(695,749,745)],
  [(261,0,0),(379,0,0),(489,459,0),(591,569,521),(685,675,671),(771,773,765),(849,867,867),(919,953,977),(981,1035,1079)],
  [(421,0,0),(569,0,0),(705,675,0),(829,807,759),(941,931,927),(1041,1043,1035),(1129,1147,1147),(1205,1239,1273),(1269,1323,1409)],
  [(611,0,0),(785,0,0),(943,913,0),(1085,1063,1015),(1211,1201,1197),(1321,1323,1315),(1415,1433,1433),(1493,1527,1569),(1555,1609,1727)],
  [(827,0,0),(1023,0,0),(1199,1169,0),(1355,1333,1285),(1491,1481,1477),(1607,1609,1601),(1703,1721,1721),(1779,1813,1855),(1835,1889,2045)],
  [(1065,0,0),(1279,0,0),(1469,1439,0),(1635,1613,1565),(1777,1767,1763),(1895,1897,1889),(1989,2007,2007),(2059,2093,2135),(2105,2159,2343)],
]
private theorem lev0 : validLevel 24 b 8 0 = true := by decide
private theorem lev1 : validLevel 24 b 8 1 = true := by decide
private theorem lev2 : validLevel 24 b 8 2 = true := by decide
private theorem lev3 : validLevel 24 b 8 3 = true := by decide
private theorem lev4 : validLevel 24 b 8 4 = true := by decide
private theorem lev5 : validLevel 24 b 8 5 = true := by decide
private theorem lev6 : validLevel 24 b 8 6 = true := by decide
private theorem chain (h : Nat) (hh : h<7) : validLevel 24 b 8 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases cases with e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
theorem verified : Certified 6 6 8 false :=
  contenders (h := 6) (j := 6) (r := 8) (b := b) (boundary := false) (H := 7) (good_of_levels (N := 24) (b := b) (R := 8) (H := 7) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 9 15).UniquelyMaximises :=
  unique_from_tagged 6 6 8 (by decide) (by decide) verified
end D15

namespace D16
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(49,0,0),(97,0,0),(145,0,0),(193,0,0),(241,0,0),(289,0,0),(337,0,0),(385,0,0),(433,0,0)],
  [(141,0,0),(229,0,0),(313,281,0),(393,369,0),(469,457,453),(541,541,533),(609,625,621),(673,705,697),(733,785,781)],
  [(273,0,0),(397,0,0),(513,481,0),(621,597,545),(721,709,705),(813,813,805),(897,913,909),(973,1005,1025),(1041,1093,1133)],
  [(441,0,0),(597,0,0),(741,709,0),(873,849,797),(993,981,977),(1101,1101,1093),(1197,1213,1209),(1281,1313,1337),(1353,1405,1481)],
  [(641,0,0),(825,0,0),(993,961,0),(1145,1121,1069),(1281,1269,1265),(1401,1401,1393),(1505,1521,1517),(1593,1625,1649),(1665,1717,1817)],
  [(869,0,0),(1077,0,0),(1265,1233,0),(1433,1409,1357),(1581,1569,1565),(1709,1709,1701),(1817,1833,1829),(1905,1937,1961),(1973,2025,2153)],
  [(1121,0,0),(1349,0,0),(1553,1521,0),(1733,1709,1657),(1889,1877,1873),(2021,2021,2013),(2129,2145,2141),(2213,2245,2269),(2273,2325,2469)],
  [(1393,0,0),(1637,0,0),(1853,1821,0),(2041,2017,1965),(2201,2189,2185),(2333,2333,2325),(2437,2453,2449),(2513,2545,2569),(2561,2613,2785)],
]
private theorem lev0 : validLevel 25 b 8 0 = true := by decide
private theorem lev1 : validLevel 25 b 8 1 = true := by decide
private theorem lev2 : validLevel 25 b 8 2 = true := by decide
private theorem lev3 : validLevel 25 b 8 3 = true := by decide
private theorem lev4 : validLevel 25 b 8 4 = true := by decide
private theorem lev5 : validLevel 25 b 8 5 = true := by decide
private theorem lev6 : validLevel 25 b 8 6 = true := by decide
private theorem lev7 : validLevel 25 b 8 7 = true := by decide
private theorem chain (h : Nat) (hh : h<8) : validLevel 25 b 8 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 := by omega
  rcases cases with e | e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
  · subst h; exact lev7
theorem verified : Certified 6 7 8 false :=
  contenders (h := 6) (j := 7) (r := 8) (b := b) (boundary := false) (H := 8) (good_of_levels (N := 25) (b := b) (R := 8) (H := 8) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 9 16).UniquelyMaximises :=
  unique_from_tagged 6 7 8 (by decide) (by decide) verified
end D16

namespace D17
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(51,0,0),(101,0,0),(151,0,0),(201,0,0),(251,0,0),(301,0,0),(351,0,0),(401,0,0),(451,0,0)],
  [(147,0,0),(239,0,0),(327,293,0),(411,385,0),(491,477,473),(567,565,557),(639,653,649),(707,737,729),(771,821,817)],
  [(285,0,0),(415,0,0),(537,503,0),(651,625,569),(757,743,739),(855,853,845),(945,959,955),(1027,1057,1073),(1101,1151,1187)],
  [(461,0,0),(625,0,0),(777,743,0),(917,891,835),(1045,1031,1027),(1161,1159,1151),(1265,1279,1275),(1357,1387,1403),(1437,1487,1553)],
  [(671,0,0),(865,0,0),(1043,1009,0),(1205,1179,1123),(1351,1337,1333),(1481,1479,1471),(1595,1609,1605),(1693,1723,1739),(1775,1825,1907)],
  [(911,0,0),(1131,0,0),(1331,1297,0),(1511,1485,1429),(1671,1657,1653),(1811,1809,1801),(1931,1945,1941),(2031,2061,2077),(2111,2161,2261)],
  [(1177,0,0),(1419,0,0),(1637,1603,0),(1831,1805,1749),(2001,1987,1983),(2147,2145,2137),(2269,2283,2279),(2367,2397,2413),(2441,2491,2595)],
  [(1465,0,0),(1725,0,0),(1957,1923,0),(2161,2135,2079),(2337,2323,2319),(2485,2483,2475),(2605,2619,2615),(2697,2727,2743),(2761,2811,2929)],
]
private theorem lev0 : validLevel 26 b 8 0 = true := by decide
private theorem lev1 : validLevel 26 b 8 1 = true := by decide
private theorem lev2 : validLevel 26 b 8 2 = true := by decide
private theorem lev3 : validLevel 26 b 8 3 = true := by decide
private theorem lev4 : validLevel 26 b 8 4 = true := by decide
private theorem lev5 : validLevel 26 b 8 5 = true := by decide
private theorem lev6 : validLevel 26 b 8 6 = true := by decide
private theorem lev7 : validLevel 26 b 8 7 = true := by decide
private theorem chain (h : Nat) (hh : h<8) : validLevel 26 b 8 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 := by omega
  rcases cases with e | e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
  · subst h; exact lev7
theorem verified : Certified 7 7 8 false :=
  contenders (h := 7) (j := 7) (r := 8) (b := b) (boundary := false) (H := 8) (good_of_levels (N := 26) (b := b) (R := 8) (H := 8) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 9 17).UniquelyMaximises :=
  unique_from_tagged 7 7 8 (by decide) (by decide) verified
end D17

end Wiener.EndBounds.K9
