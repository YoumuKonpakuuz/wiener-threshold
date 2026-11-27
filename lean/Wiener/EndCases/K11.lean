import Wiener.EndBounds

namespace Wiener.EndBounds.K11

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace D15
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(51,0,0),(101,0,0),(151,0,0),(201,0,0),(251,0,0),(301,0,0),(351,0,0),(401,0,0),(451,0,0),(501,0,0),(551,0,0)],
  [(147,0,0),(239,0,0),(327,293,0),(411,385,0),(491,477,473),(567,565,557),(639,653,649),(707,737,729),(771,821,817),(831,901,893),(887,981,979)],
  [(285,0,0),(415,0,0),(537,503,0),(651,625,569),(757,743,739),(855,853,845),(945,959,955),(1027,1057,1073),(1101,1151,1187),(1167,1237,1301),(1225,1319,1407)],
  [(461,0,0),(625,0,0),(777,743,0),(917,891,835),(1045,1031,1027),(1161,1159,1151),(1265,1279,1275),(1357,1387,1403),(1437,1487,1553),(1505,1575,1693),(1561,1655,1833)],
  [(671,0,0),(865,0,0),(1043,1009,0),(1205,1179,1123),(1351,1337,1333),(1481,1479,1471),(1595,1609,1605),(1693,1723,1739),(1775,1825,1907),(1841,1911,2085),(1891,1985,2247)],
  [(911,0,0),(1131,0,0),(1331,1297,0),(1511,1485,1429),(1671,1657,1653),(1811,1809,1801),(1931,1945,1941),(2031,2061,2077),(2111,2161,2261),(2171,2241,2461),(2211,2305,2661)],
  [(1177,0,0),(1419,0,0),(1637,1603,0),(1831,1805,1749),(2001,1987,1983),(2147,2145,2137),(2269,2283,2279),(2367,2397,2413),(2441,2491,2595),(2491,2561,2837),(2517,2611,3055)],
]
private theorem lev0 : validLevel 26 b 10 0 = true := by decide
private theorem lev1 : validLevel 26 b 10 1 = true := by decide
private theorem lev2 : validLevel 26 b 10 2 = true := by decide
private theorem lev3 : validLevel 26 b 10 3 = true := by decide
private theorem lev4 : validLevel 26 b 10 4 = true := by decide
private theorem lev5 : validLevel 26 b 10 5 = true := by decide
private theorem lev6 : validLevel 26 b 10 6 = true := by decide
private theorem chain (h : Nat) (hh : h<7) : validLevel 26 b 10 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases cases with e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
theorem verified : Certified 6 6 10 false :=
  contenders (h := 6) (j := 6) (r := 10) (b := b) (boundary := false) (H := 7) (good_of_levels (N := 26) (b := b) (R := 10) (H := 7) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 11 15).UniquelyMaximises :=
  unique_from_tagged 6 6 10 (by decide) (by decide) verified
end D15

namespace D16
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(53,0,0),(105,0,0),(157,0,0),(209,0,0),(261,0,0),(313,0,0),(365,0,0),(417,0,0),(469,0,0),(521,0,0),(573,0,0)],
  [(153,0,0),(249,0,0),(341,305,0),(429,401,0),(513,497,493),(593,589,581),(669,681,677),(741,769,761),(809,857,853),(873,941,933),(933,1025,1021)],
  [(297,0,0),(433,0,0),(561,525,0),(681,653,593),(793,777,773),(897,893,885),(993,1005,1001),(1081,1109,1121),(1161,1209,1241),(1233,1301,1361),(1297,1389,1473)],
  [(481,0,0),(653,0,0),(813,777,0),(961,933,873),(1097,1081,1077),(1221,1217,1209),(1333,1345,1341),(1433,1461,1473),(1521,1569,1625),(1597,1665,1773),(1661,1753,1921)],
  [(701,0,0),(905,0,0),(1093,1057,0),(1265,1237,1177),(1421,1405,1401),(1561,1557,1549),(1685,1697,1693),(1793,1821,1833),(1885,1933,1997),(1961,2029,2185),(2021,2113,2357)],
  [(953,0,0),(1185,0,0),(1397,1361,0),(1589,1561,1501),(1761,1745,1741),(1913,1909,1901),(2045,2057,2053),(2157,2185,2197),(2249,2297,2369),(2321,2389,2581),(2373,2465,2793)],
  [(1233,0,0),(1489,0,0),(1721,1685,0),(1929,1901,1841),(2113,2097,2093),(2273,2269,2261),(2409,2421,2417),(2521,2549,2561),(2609,2657,2729),(2673,2741,2977),(2713,2805,3209)],
  [(1537,0,0),(1813,0,0),(2061,2025,0),(2281,2253,2193),(2473,2457,2453),(2637,2633,2625),(2773,2785,2781),(2881,2909,2921),(2961,3009,3081),(3013,3081,3349),(3037,3129,3625)],
]
private theorem lev0 : validLevel 27 b 10 0 = true := by decide
private theorem lev1 : validLevel 27 b 10 1 = true := by decide
private theorem lev2 : validLevel 27 b 10 2 = true := by decide
private theorem lev3 : validLevel 27 b 10 3 = true := by decide
private theorem lev4 : validLevel 27 b 10 4 = true := by decide
private theorem lev5 : validLevel 27 b 10 5 = true := by decide
private theorem lev6 : validLevel 27 b 10 6 = true := by decide
private theorem lev7 : validLevel 27 b 10 7 = true := by decide
private theorem chain (h : Nat) (hh : h<8) : validLevel 27 b 10 h = true := by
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
theorem verified : Certified 6 7 10 false :=
  contenders (h := 6) (j := 7) (r := 10) (b := b) (boundary := false) (H := 8) (good_of_levels (N := 27) (b := b) (R := 10) (H := 8) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 11 16).UniquelyMaximises :=
  unique_from_tagged 6 7 10 (by decide) (by decide) verified
end D16

namespace D17
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(55,0,0),(109,0,0),(163,0,0),(217,0,0),(271,0,0),(325,0,0),(379,0,0),(433,0,0),(487,0,0),(541,0,0),(595,0,0)],
  [(159,0,0),(259,0,0),(355,317,0),(447,417,0),(535,517,513),(619,613,605),(699,709,705),(775,801,793),(847,893,889),(915,981,973),(979,1069,1065)],
  [(309,0,0),(451,0,0),(585,547,0),(711,681,617),(829,811,807),(939,933,925),(1041,1051,1047),(1135,1161,1169),(1221,1267,1295),(1299,1365,1421),(1369,1459,1539)],
  [(501,0,0),(681,0,0),(849,811,0),(1005,975,911),(1149,1131,1127),(1281,1275,1267),(1401,1411,1407),(1509,1535,1543),(1605,1651,1697),(1689,1755,1853),(1761,1851,2009)],
  [(731,0,0),(945,0,0),(1143,1105,0),(1325,1295,1231),(1491,1473,1469),(1641,1635,1627),(1775,1785,1781),(1893,1919,1927),(1995,2041,2087),(2081,2147,2285),(2151,2241,2467)],
  [(995,0,0),(1239,0,0),(1463,1425,0),(1667,1637,1573),(1851,1833,1829),(2015,2009,2001),(2159,2169,2165),(2283,2309,2317),(2387,2433,2479),(2471,2537,2701),(2535,2625,2925)],
  [(1289,0,0),(1559,0,0),(1805,1767,0),(2027,1997,1933),(2225,2207,2203),(2399,2393,2385),(2549,2559,2555),(2675,2701,2709),(2777,2823,2869),(2855,2921,3117),(2909,2999,3363)],
  [(1609,0,0),(1901,0,0),(2165,2127,0),(2401,2371,2307),(2609,2591,2587),(2789,2783,2775),(2941,2951,2947),(3065,3091,3099),(3161,3207,3253),(3229,3295,3509),(3269,3359,3801)],
]
private theorem lev0 : validLevel 28 b 10 0 = true := by decide
private theorem lev1 : validLevel 28 b 10 1 = true := by decide
private theorem lev2 : validLevel 28 b 10 2 = true := by decide
private theorem lev3 : validLevel 28 b 10 3 = true := by decide
private theorem lev4 : validLevel 28 b 10 4 = true := by decide
private theorem lev5 : validLevel 28 b 10 5 = true := by decide
private theorem lev6 : validLevel 28 b 10 6 = true := by decide
private theorem lev7 : validLevel 28 b 10 7 = true := by decide
private theorem chain (h : Nat) (hh : h<8) : validLevel 28 b 10 h = true := by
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
theorem verified : Certified 7 7 10 false :=
  contenders (h := 7) (j := 7) (r := 10) (b := b) (boundary := false) (H := 8) (good_of_levels (N := 28) (b := b) (R := 10) (H := 8) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 11 17).UniquelyMaximises :=
  unique_from_tagged 7 7 10 (by decide) (by decide) verified
end D17

namespace D18
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(57,0,0),(113,0,0),(169,0,0),(225,0,0),(281,0,0),(337,0,0),(393,0,0),(449,0,0),(505,0,0),(561,0,0),(617,0,0)],
  [(165,0,0),(269,0,0),(369,329,0),(465,433,0),(557,537,533),(645,637,629),(729,737,733),(809,833,825),(885,929,925),(957,1021,1013),(1025,1113,1109)],
  [(321,0,0),(469,0,0),(609,569,0),(741,709,641),(865,845,841),(981,973,965),(1089,1097,1093),(1189,1213,1217),(1281,1325,1349),(1365,1429,1481),(1441,1529,1605)],
  [(521,0,0),(709,0,0),(885,845,0),(1049,1017,949),(1201,1181,1177),(1341,1333,1325),(1469,1477,1473),(1585,1609,1613),(1689,1733,1769),(1781,1845,1933),(1861,1949,2097)],
  [(761,0,0),(985,0,0),(1193,1153,0),(1385,1353,1285),(1561,1541,1537),(1721,1713,1705),(1865,1873,1869),(1993,2017,2021),(2105,2149,2185),(2201,2265,2385),(2281,2369,2577)],
  [(1037,0,0),(1293,0,0),(1529,1489,0),(1745,1713,1645),(1941,1921,1917),(2117,2109,2101),(2273,2281,2277),(2409,2433,2437),(2525,2569,2605),(2621,2685,2821),(2697,2785,3057)],
  [(1345,0,0),(1629,0,0),(1889,1849,0),(2125,2093,2025),(2337,2317,2313),(2525,2517,2509),(2689,2697,2693),(2829,2853,2857),(2945,2989,3025),(3037,3101,3257),(3105,3193,3517)],
  [(1681,0,0),(1989,0,0),(2269,2229,0),(2521,2489,2421),(2745,2725,2721),(2941,2933,2925),(3109,3117,3113),(3249,3273,3277),(3361,3405,3441),(3445,3509,3669),(3501,3589,3977)],
  [(2041,0,0),(2369,0,0),(2665,2625,0),(2929,2897,2829),(3161,3141,3137),(3361,3353,3345),(3529,3537,3533),(3665,3689,3693),(3769,3813,3849),(3841,3905,4081),(3881,3969,4409)],
]
private theorem lev0 : validLevel 29 b 10 0 = true := by decide
private theorem lev1 : validLevel 29 b 10 1 = true := by decide
private theorem lev2 : validLevel 29 b 10 2 = true := by decide
private theorem lev3 : validLevel 29 b 10 3 = true := by decide
private theorem lev4 : validLevel 29 b 10 4 = true := by decide
private theorem lev5 : validLevel 29 b 10 5 = true := by decide
private theorem lev6 : validLevel 29 b 10 6 = true := by decide
private theorem lev7 : validLevel 29 b 10 7 = true := by decide
private theorem lev8 : validLevel 29 b 10 8 = true := by decide
private theorem chain (h : Nat) (hh : h<9) : validLevel 29 b 10 h = true := by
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
theorem verified : Certified 7 8 10 false :=
  contenders (h := 7) (j := 8) (r := 10) (b := b) (boundary := false) (H := 9) (good_of_levels (N := 29) (b := b) (R := 10) (H := 9) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 11 18).UniquelyMaximises :=
  unique_from_tagged 7 8 10 (by decide) (by decide) verified
end D18

namespace D19
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(59,0,0),(117,0,0),(175,0,0),(233,0,0),(291,0,0),(349,0,0),(407,0,0),(465,0,0),(523,0,0),(581,0,0),(639,0,0)],
  [(171,0,0),(279,0,0),(383,341,0),(483,449,0),(579,557,553),(671,661,653),(759,765,761),(843,865,857),(923,965,961),(999,1061,1053),(1071,1157,1153)],
  [(333,0,0),(487,0,0),(633,591,0),(771,737,665),(901,879,875),(1023,1013,1005),(1137,1143,1139),(1243,1265,1265),(1341,1383,1403),(1431,1493,1541),(1513,1599,1671)],
  [(541,0,0),(737,0,0),(921,879,0),(1093,1059,987),(1253,1231,1227),(1401,1391,1383),(1537,1543,1539),(1661,1683,1683),(1773,1815,1841),(1873,1935,2013),(1961,2047,2185)],
  [(791,0,0),(1025,0,0),(1243,1201,0),(1445,1411,1339),(1631,1609,1605),(1801,1791,1783),(1955,1961,1957),(2093,2115,2115),(2215,2257,2283),(2321,2383,2485),(2411,2497,2687)],
  [(1079,0,0),(1347,0,0),(1595,1553,0),(1823,1789,1717),(2031,2009,2005),(2219,2209,2201),(2387,2393,2389),(2535,2557,2557),(2663,2705,2731),(2771,2833,2941),(2859,2945,3189)],
  [(1401,0,0),(1699,0,0),(1973,1931,0),(2223,2189,2117),(2449,2427,2423),(2651,2641,2633),(2829,2835,2831),(2983,3005,3005),(3113,3155,3181),(3219,3281,3397),(3301,3387,3671)],
  [(1753,0,0),(2077,0,0),(2373,2331,0),(2641,2607,2535),(2881,2859,2855),(3093,3083,3075),(3277,3283,3279),(3433,3455,3455),(3561,3603,3629),(3661,3723,3839),(3733,3819,4153)],
  [(2131,0,0),(2477,0,0),(2791,2749,0),(3073,3039,2967),(3323,3301,3297),(3541,3531,3523),(3727,3733,3729),(3881,3903,3903),(4003,4045,4071),(4093,4155,4271),(4151,4237,4607)],
]
private theorem lev0 : validLevel 30 b 10 0 = true := by decide
private theorem lev1 : validLevel 30 b 10 1 = true := by decide
private theorem lev2 : validLevel 30 b 10 2 = true := by decide
private theorem lev3 : validLevel 30 b 10 3 = true := by decide
private theorem lev4 : validLevel 30 b 10 4 = true := by decide
private theorem lev5 : validLevel 30 b 10 5 = true := by decide
private theorem lev6 : validLevel 30 b 10 6 = true := by decide
private theorem lev7 : validLevel 30 b 10 7 = true := by decide
private theorem lev8 : validLevel 30 b 10 8 = true := by decide
private theorem chain (h : Nat) (hh : h<9) : validLevel 30 b 10 h = true := by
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
theorem verified : Certified 8 8 10 false :=
  contenders (h := 8) (j := 8) (r := 10) (b := b) (boundary := false) (H := 9) (good_of_levels (N := 30) (b := b) (R := 10) (H := 9) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 11 19).UniquelyMaximises :=
  unique_from_tagged 8 8 10 (by decide) (by decide) verified
end D19

namespace D20
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(61,0,0),(121,0,0),(181,0,0),(241,0,0),(301,0,0),(361,0,0),(421,0,0),(481,0,0),(541,0,0),(601,0,0),(661,0,0)],
  [(177,0,0),(289,0,0),(397,353,0),(501,465,0),(601,577,573),(697,685,677),(789,793,789),(877,897,889),(961,1001,997),(1041,1101,1093),(1117,1201,1197)],
  [(345,0,0),(505,0,0),(657,613,0),(801,765,689),(937,913,909),(1065,1053,1045),(1185,1189,1185),(1297,1317,1313),(1401,1441,1457),(1497,1557,1601),(1585,1669,1737)],
  [(561,0,0),(765,0,0),(957,913,0),(1137,1101,1025),(1305,1281,1277),(1461,1449,1441),(1605,1609,1605),(1737,1757,1753),(1857,1897,1913),(1965,2025,2093),(2061,2145,2273)],
  [(821,0,0),(1065,0,0),(1293,1249,0),(1505,1469,1393),(1701,1677,1673),(1881,1869,1861),(2045,2049,2045),(2193,2213,2209),(2325,2365,2381),(2441,2501,2585),(2541,2625,2797)],
  [(1121,0,0),(1401,0,0),(1661,1617,0),(1901,1865,1789),(2121,2097,2093),(2321,2309,2301),(2501,2505,2501),(2661,2681,2677),(2801,2841,2857),(2921,2981,3065),(3021,3105,3321)],
  [(1457,0,0),(1769,0,0),(2057,2013,0),(2321,2285,2209),(2561,2537,2533),(2777,2765,2757),(2969,2973,2969),(3137,3157,3153),(3281,3321,3337),(3401,3461,3545),(3497,3581,3825)],
  [(1825,0,0),(2165,0,0),(2477,2433,0),(2761,2725,2649),(3017,2993,2989),(3245,3233,3225),(3445,3449,3445),(3617,3637,3633),(3761,3801,3817),(3877,3937,4021),(3965,4049,4329)],
  [(2221,0,0),(2585,0,0),(2917,2873,0),(3217,3181,3105),(3485,3461,3457),(3721,3709,3701),(3925,3929,3925),(4097,4117,4113),(4237,4277,4293),(4345,4405,4489),(4421,4505,4805)],
  [(2641,0,0),(3025,0,0),(3373,3329,0),(3685,3649,3573),(3961,3937,3933),(4201,4189,4181),(4405,4409,4405),(4573,4593,4589),(4705,4745,4761),(4801,4861,4945),(4861,4945,5281)],
]
private theorem lev0 : validLevel 31 b 10 0 = true := by decide
private theorem lev1 : validLevel 31 b 10 1 = true := by decide
private theorem lev2 : validLevel 31 b 10 2 = true := by decide
private theorem lev3 : validLevel 31 b 10 3 = true := by decide
private theorem lev4 : validLevel 31 b 10 4 = true := by decide
private theorem lev5 : validLevel 31 b 10 5 = true := by decide
private theorem lev6 : validLevel 31 b 10 6 = true := by decide
private theorem lev7 : validLevel 31 b 10 7 = true := by decide
private theorem lev8 : validLevel 31 b 10 8 = true := by decide
private theorem lev9 : validLevel 31 b 10 9 = true := by decide
private theorem chain (h : Nat) (hh : h<10) : validLevel 31 b 10 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 := by omega
  rcases cases with e | e | e | e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
  · subst h; exact lev7
  · subst h; exact lev8
  · subst h; exact lev9
theorem verified : Certified 8 9 10 false :=
  contenders (h := 8) (j := 9) (r := 10) (b := b) (boundary := false) (H := 10) (good_of_levels (N := 31) (b := b) (R := 10) (H := 10) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 11 20).UniquelyMaximises :=
  unique_from_tagged 8 9 10 (by decide) (by decide) verified
end D20

namespace D21
private def b : Bounds := lookup [
  [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],
  [(63,0,0),(125,0,0),(187,0,0),(249,0,0),(311,0,0),(373,0,0),(435,0,0),(497,0,0),(559,0,0),(621,0,0),(683,0,0)],
  [(183,0,0),(299,0,0),(411,365,0),(519,481,0),(623,597,593),(723,709,701),(819,821,817),(911,929,921),(999,1037,1033),(1083,1141,1133),(1163,1245,1241)],
  [(357,0,0),(523,0,0),(681,635,0),(831,793,713),(973,947,943),(1107,1093,1085),(1233,1235,1231),(1351,1369,1361),(1461,1499,1511),(1563,1621,1661),(1657,1739,1803)],
  [(581,0,0),(793,0,0),(993,947,0),(1181,1143,1063),(1357,1331,1327),(1521,1507,1499),(1673,1675,1671),(1813,1831,1823),(1941,1979,1991),(2057,2115,2173),(2161,2243,2361)],
  [(851,0,0),(1105,0,0),(1343,1297,0),(1565,1527,1447),(1771,1745,1741),(1961,1947,1939),(2135,2137,2133),(2293,2311,2303),(2435,2473,2485),(2561,2619,2685),(2671,2753,2907)],
  [(1163,0,0),(1455,0,0),(1727,1681,0),(1979,1941,1861),(2211,2185,2181),(2423,2409,2401),(2615,2617,2613),(2787,2805,2797),(2939,2977,2989),(3071,3129,3195),(3183,3265,3453)],
  [(1513,0,0),(1839,0,0),(2141,2095,0),(2419,2381,2301),(2673,2647,2643),(2903,2889,2881),(3109,3111,3107),(3291,3309,3301),(3449,3487,3499),(3583,3641,3707),(3693,3775,3979)],
  [(1897,0,0),(2253,0,0),(2581,2535,0),(2881,2843,2763),(3153,3127,3123),(3397,3383,3375),(3613,3615,3611),(3801,3819,3811),(3961,3999,4011),(4093,4151,4217),(4197,4279,4505)],
  [(2311,0,0),(2693,0,0),(3043,2997,0),(3361,3323,3243),(3647,3621,3617),(3901,3887,3879),(4123,4125,4121),(4313,4331,4323),(4471,4509,4521),(4597,4655,4721),(4691,4773,5003)],
  [(2751,0,0),(3155,0,0),(3523,3477,0),(3855,3817,3737),(4151,4125,4121),(4411,4397,4389),(4635,4637,4633),(4823,4841,4833),(4975,5013,5025),(5091,5149,5215),(5171,5253,5501)],
]
private theorem lev0 : validLevel 32 b 10 0 = true := by decide
private theorem lev1 : validLevel 32 b 10 1 = true := by decide
private theorem lev2 : validLevel 32 b 10 2 = true := by decide
private theorem lev3 : validLevel 32 b 10 3 = true := by decide
private theorem lev4 : validLevel 32 b 10 4 = true := by decide
private theorem lev5 : validLevel 32 b 10 5 = true := by decide
private theorem lev6 : validLevel 32 b 10 6 = true := by decide
private theorem lev7 : validLevel 32 b 10 7 = true := by decide
private theorem lev8 : validLevel 32 b 10 8 = true := by decide
private theorem lev9 : validLevel 32 b 10 9 = true := by decide
private theorem chain (h : Nat) (hh : h<10) : validLevel 32 b 10 h = true := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 := by omega
  rcases cases with e | e | e | e | e | e | e | e | e | e
  · subst h; exact lev0
  · subst h; exact lev1
  · subst h; exact lev2
  · subst h; exact lev3
  · subst h; exact lev4
  · subst h; exact lev5
  · subst h; exact lev6
  · subst h; exact lev7
  · subst h; exact lev8
  · subst h; exact lev9
theorem verified : Certified 9 9 10 false :=
  contenders (h := 9) (j := 9) (r := 10) (b := b) (boundary := false) (H := 10) (good_of_levels (N := 32) (b := b) (R := 10) (H := 10) (by decide) chain) (by decide) (by decide) (by decide)
theorem unique : (Wiener.Paper.balancedTree 11 21).UniquelyMaximises :=
  unique_from_tagged 9 9 10 (by decide) (by decide) verified
end D21

end Wiener.EndBounds.K11
