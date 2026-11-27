import Wiener.EndBounds

namespace Wiener.EndBounds.K10

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D15
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(49,0,0),(97,0,0),(145,0,0),(193,0,0),(241,0,0),(289,0,0),(337,0,0),(385,0,0),(433,0,0),(481,0,0)],
  [(141,0,0),(229,0,0),(313,281,0),(393,369,0),(469,457,453),(541,541,533),(609,625,621),(673,705,697),(733,785,781),(789,861,853)],
  [(273,0,0),(397,0,0),(513,481,0),(621,597,545),(721,709,705),(813,813,805),(897,913,909),(973,1005,1025),(1041,1093,1133),(1101,1173,1241)],
  [(441,0,0),(597,0,0),(741,709,0),(873,849,797),(993,981,977),(1101,1101,1093),(1197,1213,1209),(1281,1313,1337),(1353,1405,1481),(1413,1485,1613)],
  [(641,0,0),(825,0,0),(993,961,0),(1145,1121,1069),(1281,1269,1265),(1401,1401,1393),(1505,1521,1517),(1593,1625,1649),(1665,1717,1817),(1721,1793,1985)],
  [(869,0,0),(1077,0,0),(1265,1233,0),(1433,1409,1357),(1581,1569,1565),(1709,1709,1701),(1817,1833,1829),(1905,1937,1961),(1973,2025,2153),(2021,2093,2341)],
  [(1121,0,0),(1349,0,0),(1553,1521,0),(1733,1709,1657),(1889,1877,1873),(2021,2021,2013),(2129,2145,2141),(2213,2245,2269),(2273,2325,2469),(2309,2381,2697)],
]
private theorem lev0 : validLevel 25 b 9 0 = true := by decide
private theorem lev1 : validLevel 25 b 9 1 = true := by decide
private theorem lev2 : validLevel 25 b 9 2 = true := by decide
private theorem lev3 : validLevel 25 b 9 3 = true := by decide
private theorem lev4 : validLevel 25 b 9 4 = true := by decide
private theorem lev5 : validLevel 25 b 9 5 = true := by decide
private theorem lev6 : validLevel 25 b 9 6 = true := by decide
private theorem chain (h : Nat) (hh : h<7) : validLevel 25 b 9 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases cases with e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
theorem verified : Certified 6 6 9 true :=
  contenders (h := 6) (j := 6) (r := 9) (b := b) (boundary := true) (H := 7) (good_of_levels (N := 25) (b := b) (R := 9) (H := 7) (by decide) chain) (by decide) (by decide) (by decide)
end D15

namespace D16
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(51,0,0),(101,0,0),(151,0,0),(201,0,0),(251,0,0),(301,0,0),(351,0,0),(401,0,0),(451,0,0),(501,0,0)],
  [(147,0,0),(239,0,0),(327,293,0),(411,385,0),(491,477,473),(567,565,557),(639,653,649),(707,737,729),(771,821,817),(831,901,893)],
  [(285,0,0),(415,0,0),(537,503,0),(651,625,569),(757,743,739),(855,853,845),(945,959,955),(1027,1057,1073),(1101,1151,1187),(1167,1237,1301)],
  [(461,0,0),(625,0,0),(777,743,0),(917,891,835),(1045,1031,1027),(1161,1159,1151),(1265,1279,1275),(1357,1387,1403),(1437,1487,1553),(1505,1575,1693)],
  [(671,0,0),(865,0,0),(1043,1009,0),(1205,1179,1123),(1351,1337,1333),(1481,1479,1471),(1595,1609,1605),(1693,1723,1739),(1775,1825,1907),(1841,1911,2085)],
  [(911,0,0),(1131,0,0),(1331,1297,0),(1511,1485,1429),(1671,1657,1653),(1811,1809,1801),(1931,1945,1941),(2031,2061,2077),(2111,2161,2261),(2171,2241,2461)],
  [(1177,0,0),(1419,0,0),(1637,1603,0),(1831,1805,1749),(2001,1987,1983),(2147,2145,2137),(2269,2283,2279),(2367,2397,2413),(2441,2491,2595),(2491,2561,2837)],
  [(1465,0,0),(1725,0,0),(1957,1923,0),(2161,2135,2079),(2337,2323,2319),(2485,2483,2475),(2605,2619,2615),(2697,2727,2743),(2761,2811,2929),(2797,2867,3189)],
]
private theorem lev0 : validLevel 26 b 9 0 = true := by decide
private theorem lev1 : validLevel 26 b 9 1 = true := by decide
private theorem lev2 : validLevel 26 b 9 2 = true := by decide
private theorem lev3 : validLevel 26 b 9 3 = true := by decide
private theorem lev4 : validLevel 26 b 9 4 = true := by decide
private theorem lev5 : validLevel 26 b 9 5 = true := by decide
private theorem lev6 : validLevel 26 b 9 6 = true := by decide
private theorem lev7 : validLevel 26 b 9 7 = true := by decide
private theorem chain (h : Nat) (hh : h<8) : validLevel 26 b 9 h = true := by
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
theorem verified : Certified 6 7 9 false :=
  contenders (h := 6) (j := 7) (r := 9) (b := b) (boundary := false) (H := 8) (good_of_levels (N := 26) (b := b) (R := 9) (H := 8) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 10 16).UniquelyMaximises :=
  unique_from_tagged 6 7 9 (by decide) (by decide) verified
end D16

namespace D17
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(53,0,0),(105,0,0),(157,0,0),(209,0,0),(261,0,0),(313,0,0),(365,0,0),(417,0,0),(469,0,0),(521,0,0)],
  [(153,0,0),(249,0,0),(341,305,0),(429,401,0),(513,497,493),(593,589,581),(669,681,677),(741,769,761),(809,857,853),(873,941,933)],
  [(297,0,0),(433,0,0),(561,525,0),(681,653,593),(793,777,773),(897,893,885),(993,1005,1001),(1081,1109,1121),(1161,1209,1241),(1233,1301,1361)],
  [(481,0,0),(653,0,0),(813,777,0),(961,933,873),(1097,1081,1077),(1221,1217,1209),(1333,1345,1341),(1433,1461,1473),(1521,1569,1625),(1597,1665,1773)],
  [(701,0,0),(905,0,0),(1093,1057,0),(1265,1237,1177),(1421,1405,1401),(1561,1557,1549),(1685,1697,1693),(1793,1821,1833),(1885,1933,1997),(1961,2029,2185)],
  [(953,0,0),(1185,0,0),(1397,1361,0),(1589,1561,1501),(1761,1745,1741),(1913,1909,1901),(2045,2057,2053),(2157,2185,2197),(2249,2297,2369),(2321,2389,2581)],
  [(1233,0,0),(1489,0,0),(1721,1685,0),(1929,1901,1841),(2113,2097,2093),(2273,2269,2261),(2409,2421,2417),(2521,2549,2561),(2609,2657,2729),(2673,2741,2977)],
  [(1537,0,0),(1813,0,0),(2061,2025,0),(2281,2253,2193),(2473,2457,2453),(2637,2633,2625),(2773,2785,2781),(2881,2909,2921),(2961,3009,3081),(3013,3081,3349)],
]
private theorem lev0 : validLevel 27 b 9 0 = true := by decide
private theorem lev1 : validLevel 27 b 9 1 = true := by decide
private theorem lev2 : validLevel 27 b 9 2 = true := by decide
private theorem lev3 : validLevel 27 b 9 3 = true := by decide
private theorem lev4 : validLevel 27 b 9 4 = true := by decide
private theorem lev5 : validLevel 27 b 9 5 = true := by decide
private theorem lev6 : validLevel 27 b 9 6 = true := by decide
private theorem lev7 : validLevel 27 b 9 7 = true := by decide
private theorem chain (h : Nat) (hh : h<8) : validLevel 27 b 9 h = true := by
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
theorem verified : Certified 7 7 9 false :=
  contenders (h := 7) (j := 7) (r := 9) (b := b) (boundary := false) (H := 8) (good_of_levels (N := 27) (b := b) (R := 9) (H := 8) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 10 17).UniquelyMaximises :=
  unique_from_tagged 7 7 9 (by decide) (by decide) verified
end D17

namespace D18
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(55,0,0),(109,0,0),(163,0,0),(217,0,0),(271,0,0),(325,0,0),(379,0,0),(433,0,0),(487,0,0),(541,0,0)],
  [(159,0,0),(259,0,0),(355,317,0),(447,417,0),(535,517,513),(619,613,605),(699,709,705),(775,801,793),(847,893,889),(915,981,973)],
  [(309,0,0),(451,0,0),(585,547,0),(711,681,617),(829,811,807),(939,933,925),(1041,1051,1047),(1135,1161,1169),(1221,1267,1295),(1299,1365,1421)],
  [(501,0,0),(681,0,0),(849,811,0),(1005,975,911),(1149,1131,1127),(1281,1275,1267),(1401,1411,1407),(1509,1535,1543),(1605,1651,1697),(1689,1755,1853)],
  [(731,0,0),(945,0,0),(1143,1105,0),(1325,1295,1231),(1491,1473,1469),(1641,1635,1627),(1775,1785,1781),(1893,1919,1927),(1995,2041,2087),(2081,2147,2285)],
  [(995,0,0),(1239,0,0),(1463,1425,0),(1667,1637,1573),(1851,1833,1829),(2015,2009,2001),(2159,2169,2165),(2283,2309,2317),(2387,2433,2479),(2471,2537,2701)],
  [(1289,0,0),(1559,0,0),(1805,1767,0),(2027,1997,1933),(2225,2207,2203),(2399,2393,2385),(2549,2559,2555),(2675,2701,2709),(2777,2823,2869),(2855,2921,3117)],
  [(1609,0,0),(1901,0,0),(2165,2127,0),(2401,2371,2307),(2609,2591,2587),(2789,2783,2775),(2941,2951,2947),(3065,3091,3099),(3161,3207,3253),(3229,3295,3509)],
  [(1951,0,0),(2261,0,0),(2539,2501,0),(2785,2755,2691),(2999,2981,2977),(3181,3175,3167),(3331,3341,3337),(3449,3475,3483),(3535,3581,3627),(3589,3655,3901)],
]
private theorem lev0 : validLevel 28 b 9 0 = true := by decide
private theorem lev1 : validLevel 28 b 9 1 = true := by decide
private theorem lev2 : validLevel 28 b 9 2 = true := by decide
private theorem lev3 : validLevel 28 b 9 3 = true := by decide
private theorem lev4 : validLevel 28 b 9 4 = true := by decide
private theorem lev5 : validLevel 28 b 9 5 = true := by decide
private theorem lev6 : validLevel 28 b 9 6 = true := by decide
private theorem lev7 : validLevel 28 b 9 7 = true := by decide
private theorem lev8 : validLevel 28 b 9 8 = true := by decide
private theorem chain (h : Nat) (hh : h<9) : validLevel 28 b 9 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 := by omega
  rcases cases with e | e | e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
  · subst h; exact lev7
  · subst h; exact lev8
theorem verified : Certified 7 8 9 false :=
  contenders (h := 7) (j := 8) (r := 9) (b := b) (boundary := false) (H := 9) (good_of_levels (N := 28) (b := b) (R := 9) (H := 9) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 10 18).UniquelyMaximises :=
  unique_from_tagged 7 8 9 (by decide) (by decide) verified
end D18

namespace D19
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(57,0,0),(113,0,0),(169,0,0),(225,0,0),(281,0,0),(337,0,0),(393,0,0),(449,0,0),(505,0,0),(561,0,0)],
  [(165,0,0),(269,0,0),(369,329,0),(465,433,0),(557,537,533),(645,637,629),(729,737,733),(809,833,825),(885,929,925),(957,1021,1013)],
  [(321,0,0),(469,0,0),(609,569,0),(741,709,641),(865,845,841),(981,973,965),(1089,1097,1093),(1189,1213,1217),(1281,1325,1349),(1365,1429,1481)],
  [(521,0,0),(709,0,0),(885,845,0),(1049,1017,949),(1201,1181,1177),(1341,1333,1325),(1469,1477,1473),(1585,1609,1613),(1689,1733,1769),(1781,1845,1933)],
  [(761,0,0),(985,0,0),(1193,1153,0),(1385,1353,1285),(1561,1541,1537),(1721,1713,1705),(1865,1873,1869),(1993,2017,2021),(2105,2149,2185),(2201,2265,2385)],
  [(1037,0,0),(1293,0,0),(1529,1489,0),(1745,1713,1645),(1941,1921,1917),(2117,2109,2101),(2273,2281,2277),(2409,2433,2437),(2525,2569,2605),(2621,2685,2821)],
  [(1345,0,0),(1629,0,0),(1889,1849,0),(2125,2093,2025),(2337,2317,2313),(2525,2517,2509),(2689,2697,2693),(2829,2853,2857),(2945,2989,3025),(3037,3101,3257)],
  [(1681,0,0),(1989,0,0),(2269,2229,0),(2521,2489,2421),(2745,2725,2721),(2941,2933,2925),(3109,3117,3113),(3249,3273,3277),(3361,3405,3441),(3445,3509,3669)],
  [(2041,0,0),(2369,0,0),(2665,2625,0),(2929,2897,2829),(3161,3141,3137),(3361,3353,3345),(3529,3537,3533),(3665,3689,3693),(3769,3813,3849),(3841,3905,4081)],
]
private theorem lev0 : validLevel 29 b 9 0 = true := by decide
private theorem lev1 : validLevel 29 b 9 1 = true := by decide
private theorem lev2 : validLevel 29 b 9 2 = true := by decide
private theorem lev3 : validLevel 29 b 9 3 = true := by decide
private theorem lev4 : validLevel 29 b 9 4 = true := by decide
private theorem lev5 : validLevel 29 b 9 5 = true := by decide
private theorem lev6 : validLevel 29 b 9 6 = true := by decide
private theorem lev7 : validLevel 29 b 9 7 = true := by decide
private theorem lev8 : validLevel 29 b 9 8 = true := by decide
private theorem chain (h : Nat) (hh : h<9) : validLevel 29 b 9 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 := by omega
  rcases cases with e | e | e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
  · subst h; exact lev7
  · subst h; exact lev8
theorem verified : Certified 8 8 9 false :=
  contenders (h := 8) (j := 8) (r := 9) (b := b) (boundary := false) (H := 9) (good_of_levels (N := 29) (b := b) (R := 9) (H := 9) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 10 19).UniquelyMaximises :=
  unique_from_tagged 8 8 9 (by decide) (by decide) verified
end D19

end Wiener.EndBounds.K10
