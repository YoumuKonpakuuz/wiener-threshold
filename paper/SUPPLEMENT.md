# Computational supplement to *The sharp Wiener threshold for balanced double brooms*

V6.1 formal-verification release, December 2026. The mathematical statements and paper proofs from the V6.1 review manuscript are retained. This supplement is part of the mathematical note. All original theorem statements are retained; the pre-transition interval corollary adds a complete classification, and the re-entry corollary now holds for all `j>=4`. All numerical claims below can be checked using the accompanying Python source. No access to any other project is needed.

## 1. Reproduce the results

Use Python 3.10 or newer, with assertions enabled (do not use `-O`):

```sh
python verify.py --mode certificate
python verify.py --mode regression
# or run both tracks:
python verify.py
```

The driver first checks the SHA-256 manifest and then compares each program's output with its archived run, ignoring only elapsed-time suffixes and line-end whitespace. All Python code uses the standard library.

- **Finite certificate replay:** `check_certificates.py` checks the nineteen quadratic minima, twelve nonpositive rows, 195 level profiles, all fourteen early classifications, the explicit boundary representatives and the illustrative cut sums. It disables the known unrestricted-optimisation and exhaustive-tree entry points. The finite tables and their mathematical completeness/equality arguments are in Section 2; the program is a numerical reproduction of those finite calculations, not a formal proof of the unbounded lemmas.
- **Independent regression checks:** `check_compact.py`, `check_interval.py` and `check_review.py` retain the earlier numerical diagnostics, including the unrestricted DP, the 345-triple comparison, small-order exhaustive enumeration, large-parameter sampling and explicit tree/BFS comparisons. The default entry of `check_compact.py` retains its original behavior. None of these regressions is a premise of the compact proof.

`certificate_checks.log`, `compact_checks.log`, `interval_checks.log` and `review_checks.log` record the corresponding outputs. Elapsed time is machine-dependent. The driver deliberately keeps replayed output separate from the archived logs. See Section 7 for the Lean proofs and audit records.

To compile in a separate directory without overwriting the archived PDF, use `python build_paper.py`. Equivalently, copy `manuscript.tex` to a build directory and run `lualatex -interaction=nonstopmode -halt-on-error manuscript.tex` twice. The source uses `amsart` (12pt), `amsmath`, `fontspec`, `unicode-math`, Latin Modern text and math fonts, `microtype`, `booktabs`, `caption`, `geometry` and `hyperref`. The supplied PDF has six pages with one-inch margins. Its Unicode mathematical symbols improve text extraction; the TeX source remains the authoritative representation of the formulas.

## 2. Threshold proof: remainder reduction and nineteen quadratic minima

Use the notation of the main text. The proposed last failure orders are `n_k=2k+1` for `3<=k<=7` and `n_k=H(m)` for `k>=8`; let `d_k=n_k-k`. Put `D=d-2`, `eps=2m+1-k`, `v=c-m`, `R=a-c` and `e=v+R`. The local budget gives `v>=0`, and the proposed orders give `D>=2e`. In the merge-and-balance bound, `a-b-e=e+eps`. For `A=p(p-1)/2`, set

$$F(v,p)=A(n-C(m+v-p+2,p))+v(v+\varepsilon)D.$$

Direct subtraction yields

$$G-F=R\{(e+v+\varepsilon)D-2e(R-1)\}\ge R(2v+1+\varepsilon)D.$$

For `R=0` the difference vanishes. For `R>=1`, use `2e<=D`. If `v=0`, use the upper bound `C(m-p+2,p)<=H(m)<=n` from the local-budget lemma, rather than its necessary lower bound on `C`, to obtain `F>=0`. If `v>=1`, the main text proves `F>=-2D`, so `R>=1` gives `G>=D>0`. Thus the unused vertices are eliminated by an inequality, not a search. The surviving case is `R=0`; its exact Wiener gap is

$$W(B)-W(T)=F(v,p)+2(p-1)(\lfloor s^2/4\rfloor-t_1t_2).$$

### A paper-and-pencil certificate

For `m>=6`, the discriminant proof in the manuscript is valid for unbounded parameters. For `3<=k<=11`, `F` is strictly increasing in `d`. If `2p>d_k`, evaluating at `d=2p` gives

$$\frac{6F}{p-1}=(3v-p-m+2\varepsilon)^2+3\eta+4p^2-(2m+4-\varepsilon)p-4m^2+4\varepsilon m-4\varepsilon^2,$$

where `eta=(m+v-p) mod 2`. The polynomial on the right after the first two terms is strictly increasing for `p>=floor(d_k/2)+1`. Its first values at `k=4,...,11` are `3,16,0,14,26,8,68,44`. The zero at `k=6,p=4` is made strict by `(3v-5)^2>0`. At `k=3` no `p>2` is feasible. Thus only `p<=floor(d_k/2)` at `d=d_k` remains.

Write `6F=P(v)+3(p-1)eta`, with

$$\begin{aligned}P(v)&=\alpha v^2+\beta v+\gamma,\\
\alpha&=6D-3(p-1),\\
\beta&=6\varepsilon D-6(p-1)(m+p),\\
\gamma&=(p-1)\{3p(n_k-2m)-p(p+7)-3m^2\}.\end{aligned}$$

The integer interval is `max(1,p-m)<=v<=m-eps`. Since `alpha>0`, the minimum is at the integer nearest `-beta/(2 alpha)`, clipped to the interval. A tie between adjacent nearest integers is harmless. The following table lists all nineteen minima, in ascending `p`, and the nonpositive rows after restoring the parity term. If a minimum is positive there are no candidates; otherwise the integers with `P<=0` form an interval, found by the monotonic first difference `P(v+1)-P(v)=alpha(2v+1)+beta`.

| k | Minimum P for p=2,3,...,floor(d_k/2) | All (p,v,F) with F<=0 |
|---:|:---|:---|
| 3 | 0 | (2,1,0) |
| 4 | 9 | none |
| 5 | 9,-6 | (3,1,0), (3,2,0) |
| 6 | 24,-6 | (3,1,0) |
| 7 | 12,6,-33 | (4,2,-4), (4,3,-4) |
| 9 | 9,0,-12,-96 | (3,1,0), (4,2,-2), (5,2,-8), (5,3,-16), (5,4,-8) |
| 11 | 24,30,84,120,108,-12 | (7,4,-2) |

For `k=8,10`, compare with `k+1` at the same last failure order `n_k`. The even deficit has diameter larger by one and its reduced gap is increased by `v(d_(k+1)-2+v+1)`. All negative rows in the corresponding odd deficit have `v>=2` and `F>=-2(d_(k+1)-2)`, so the increase makes them strictly positive. No additional nonpositive row exists. All twelve surviving rows have `F>=-2D`; adding one to the diameter adds `A+v(v+eps)` and produces the respective strictly positive values `2; 4,7; 5; 6,11; 4,8,6,3,18; 35`. Thus the reduced inequality is strict beyond the boundary. The exact remainder inequality eliminates every `R>0`. This proves completeness of the candidate table without the third revision's 345 multivariate tests. These nineteen explicit quadratic minima and the short arithmetic in the text are finite paper-and-pencil checks, not a claim of a single uniform formula for all small parameters.

Because all retained rows have `R=0`, the merged and balanced tree is exactly the balanced broom. The exact gap for a partition of the `s` leaves into positive `t1,t2` is

$$W(B)-W(T)=G+2(p-1)(\lfloor s^2/4\rfloor-t_1t_2).$$

Each row therefore contributes at most its balanced leaf partition to the maximisers, and its maximum score is `W(B)-G`. To reconstruct a candidate, take a path of length `d`, attach `t1-1` extra leaves at `v1`, attach at `vp` a chain of `p-1` new vertices ending in a support with `t2` new leaves, and attach `b` extra leaves at `v_(d-1)`. The resulting order is `k+d` and the diameter is `d` because `2p<=d`. For `k=5,7` the repeated rows describe the same unrooted tree after interchanging arms. For `k=9,11` the unique minimum gaps are respectively -16 and -2, each realised by three equally long arms with two leaves at each terminal support. The ordinary splits have gap zero at `n=H(m)`; they cannot win against a negative gap. For `k=3,4,5,6,8,10` the boundary broom is optimal but tied; for `k=7,9,11` it loses. The script constructs every possible leaf partition of each retained row and checks the score identity by BFS and edge cuts, as well as the complete winning isomorphism-class count.

| k | Boundary d | Maximum W | Number of maximisers | Broom W |
|---:|---:|---:|---:|---:|
| 3 | 4 | 48 | 2 | 48 |
| 4 | 5 | 98 | 2 | 98 |
| 5 | 6 | 176 | 2 | 176 |
| 6 | 7 | 284 | 3 | 284 |
| 7 | 8 | 436 | 1 | 432 |
| 8 | 11 | 912 | 2 | 912 |
| 9 | 10 | 876 | 1 | 860 |
| 10 | 15 | 2110 | 2 | 2110 |
| 11 | 14 | 2022 | 1 | 2020 |

The old 345-triple test is retained in the Python program solely as an independent arithmetic diagnostic, together with the independent unrestricted DP at each of the nine boundary orders and the next order. Its results agree with the new reduction. The split comparison settles earlier broom losses for `k>=8,d>=4`; `d=3` consists only of double brooms. No claim of full earlier-diameter classification at `k=3,4,5` is made.

### Level-profile proof of the fourteen remaining classifications

We replace the unrestricted optimisation premises for the extra early-diameter classifications with an elementary square-sum bound. Root a peripheral-leaf extremal tree at its centre when `d=2h`, or separately at the endpoints of its central edge when `d=2h+1`. Every leaf of such a rooted side is at level `h`. Let `L=(l_1,...,l_h)` be its level counts, excluding the root. Every nonterminal vertex has at least one child, so the counts are nondecreasing. For a level `j`, the subtree orders of its `l_j` vertices partition the total mass `t_j=l_j+...+l_h`. If `t_j=q u+w` with `q=l_j` and `0<=w<q`, the minimum possible sum of their squares is

$$S(t_j,q)=(q-w)u^2+w(u+1)^2=qu^2+w(2u+1).$$

This follows by moving one unit from any two sizes differing by at least two. Equality requires all sizes to differ by at most one. The cut identity therefore bounds the internal score by

$$U_n(L)=\sum_{j=1}^h\{nt_j-S(t_j,l_j)\}.$$

Each deficit from this upper bound is a nonnegative **even** integer, since the squares and the sizes have the same parity. At even diameter every profile has `l_j=2+x_j`, with `0<=x_1<=...<=x_h` and `sum x_j=r=k-1`. At odd diameter write the two profiles as `l_j=1+x_j` and `l'_j=1+y_j`, with nondecreasing nonnegative increments summing to `a,b` where `a+b=r`. If `U^*(a)` is the maximum of `U_n(1+x_1,...,1+x_h)` over the partitions of `a`, the full upper bound at side totals `a,b` is

$$U^*(a)+U^*(b)+(h+1+a)(h+1+b).$$

The last term is precisely the central-edge cut. This is an optimisation over tiny integer partitions, not rooted tree shapes; no assumption that every level bound is simultaneously attainable is made. For any winning profile whose counts are constant through level `h-1`, every vertex at the intervening levels has exactly one child, and the final leaf counts must balance across the supports to attain equality. These shapes exist, achieve the bound at every level, and are unique per profile up to permuting equal arms (and exchanging the two roots for odd diameter).

The tables below give the exact arithmetic certificate. All even profiles are ordered lexicographically by their increment partitions; the displayed lists include every raw bound. For odd diameters, the first list contains the side upper maxima `U^*(a)` for `a=0,...,r`; the second lists the paired upper bounds for `a=0,...,floor(r/2)`. The code prints these lists and the winning profiles. There are 55 even profiles and 140 one-side odd profiles (195 in total, counting a side profile once per cell and side total).

| k | d (even) | All raw level upper bounds in profile order |
|---:|---:|:---|
| 6 | 4 | 112,117,114 |
| 6 | 6 | 215,218,213,220,215 |
| 7 | 4 | 140,146,144,140 |
| 7 | 6 | 260,264,260,254,270,264,256 |
| 8 | 4 | 170,179,178,173 |
| 8 | 6 | 307,314,311,304,322,317,310,309 |
| 8 | 8 | 500,505,500,491,509,502,493,490,516,507,493 |
| 8 | 10 | 757,760,753,742,760,751,740,735,761,750,732,759,748 |

| k | d (odd) | One-side maxima by a | Paired upper bounds |
|---:|---:|:---|:---|
| 6 | 5 | 28,44,58,72,88,102 | 154,160,160 |
| 7 | 5 | 31,49,65,80,98,114,130 | 188,195,198,196 |
| 7 | 7 | 70,99,124,145,169,198,223 | 333,342,341,339 |
| 8 | 5 | 34,54,72,88,108,126,144,162 | 226,234,238,238 |
| 8 | 7 | 76,108,136,160,184,216,244,272 | 392,402,406,400 |
| 8 | 9 | 140,186,226,260,290,326,372,412 | 612,624,622,622 |

Only `(k,d)=(8,10)` needs compatibility between consecutive levels. Here `n=18`, `r=7`, and the thirteen profiles above give three raw bounds larger than the attainable value 759:

- `L=(2,3,3,3,6)`, raw upper bound 761. The three level-2 subtree sizes sum to 15. If the total square loss is at most 2, they must be `(5,5,5)` or `(4,5,6)`. One of the two level-1 parents has exactly one of these children, hence size at most 7. The two level-1 sizes sum to 17, so their square loss relative to `(8,9)` is at least `7^2+10^2-8^2-9^2=4`, a contradiction. The raw bound cannot be approached within 2, and parity gives `W<=757`.
- `L=(2,2,2,3,8)`, raw bound 760. Attaining 760 requires every level balanced. Level 4 has sizes `(3,4,4)`, so a single-child parent at level 3 has size at most 5; the balanced level-3 sizes would be `(6,7)`. Incompatible, so parity gives `W<=758`.
- `L=(2,2,3,3,7)`, raw bound 760. Balanced level-3 sizes are `(4,4,5)`, so a single-child parent at level 2 has size at most 6, whereas the balanced level-2 sizes would be `(7,8)`. Again `W<=758`.

The remaining winning profile `(3,3,3,3,5)` attains 759 with three chains ending in respectively 1,2,2 leaves. It is unique by the equality condition. All other thirteen cells attain their raw upper maxima. The following list includes every winning profile or unordered profile pair; all have constant interior level counts. It proves the exact shapes in Section 4, not merely their scores.

| k | d | Winning profile(s) or pairs | Maximum |
|---:|---:|:---|---:|
| 6 | 4 | (3,6) | 117 |
| 6 | 5 | (1,2) / (2,4); (1,3) / (2,3) | 160 |
| 6 | 6 | (3,3,5) | 220 |
| 7 | 4 | (3,7) | 146 |
| 7 | 5 | (1,3) / (2,4) | 198 |
| 7 | 6 | (3,3,6) | 270 |
| 7 | 7 | (1,1,2) / (2,2,4) | 342 |
| 8 | 4 | (3,8) | 179 |
| 8 | 5 | (1,3) / (2,5); (1,4) / (2,4); (2,3) / (2,4) | 238 |
| 8 | 6 | (3,3,7) | 322 |
| 8 | 7 | (1,1,3) / (2,2,4) | 406 |
| 8 | 8 | (3,3,3,6) | 516 |
| 8 | 9 | (1,1,1,2) / (2,2,2,4) | 624 |
| 8 | 10 | (3,3,3,3,5) | 759 |

For the odd profiles, the side maxima for each winning side total must both be attained; the listed profiles exhaust the maxima of their small partition sets. To reproduce all entries, enumerate the nondecreasing partitions of `a<=7` into `h` parts (zeros allowed) and substitute in the displayed `U_n` formula. The recurrence is simply: choose the first part `x` between the previous part and `floor(a/h)`, then partition `a-x` into `h-1` parts each at least `x`. Thus every admissible profile occurs once. The 14 unrestricted DP calls below are now cross-checks rather than premises. The three illustrative diameter-75 exact maxima now follow from the main theorem, the pre-transition interval corollary and the edge-cut formula. DP remains only a cross-check.

### Unrestricted dynamic programme

Fix ambient order `n`. A rooted tree of size `q` contributes its internal edge-cut sum plus `q(n-q)` when attached as a child. At exact height `h`, the children are a forest of height at most `h-1` with at least one child at exact height `h-1`. For each child size, form two disjoint groups, tallest and shorter. In each group retain the optimal internal score and count of optimal shapes; shorter heights with equal optimum are added. Replacing a nonoptimal child by an optimal one in the same group preserves the size and height requirements. If a group has `c` tied optimal shapes, `t` copies can be chosen in `binom(c+t-1,t)` unordered ways. A knapsack over groups keeps total size and the number of tallest children capped at two. Counts multiply across groups and add at a score tie. This counts rooted isomorphism classes, not labelled trees.

At even diameter `2h`, the centre must have at least two children of height `h-1`. At odd diameter `2h+1`, join two height-`h` rooted trees by their root edge, adding its cut score. For unequal sizes the counts multiply; for equal sizes `c` optimal shapes yield `binom(c+1,2)` unordered pairs. These centre constructions exhaust all trees and identify exactly the unrooted isomorphism classes. No peripheral-leaf hypothesis is used in this programme.

As a separate check of the recurrence, `small_exhaustive` generates all unlabelled trees through order 12 by adding a leaf at each vertex of every preceding tree and deduplicating via canonical unrooted codes. It checks all 987 generated trees (orders 1–12) and compares the maximum and its multiplicity in the 45 feasible cells of diameter at least 3 with the dynamic programme. BFS and edge cuts also agree.

## 3. Uniform polynomial comparison and the pre-transition interval

The new scalar lemma is valid under the weaker hypotheses

$$m\ge6,\quad Q=n-2m-3\ge3m-1,\quad m^2-2Q\le2m+3,$$

where `D=Q+eps`, `2p<=d`, `1<=v<=m-eps` and `2<=p<=m+v`. The parity-sensitive exact gap satisfies

$$F\ge a_0v^2+b_0v+c_0,\qquad a_0=Q-(p-1)/2,\quad b_0=-(p-1)(m+p),\quad c_0=(p-1)K/2,$$

with `K=(p-2)(Q-p/3)+2Q-m^2`. This follows by substituting `z=m+v` into the local upper bound `C<=g_z(p)` and using `v(v+eps)D>=Qv^2`. At `p=2`, the lower bound is at least `m-5>0` since `v^2>=v>=1`. At `p=3`, the quadratic is strictly increasing on the positive integers: the increment at `v>=1` is `(Q-1)(2v+1)-2(m+3)>=7m-12`. Its value at 1 is `4Q-m^2-2m-8`, which is at least `2m-13` for `m>=7`; for `m=6`, use `Q>=17` to obtain 12.

For `p>=4`, the coefficient `a_0` is positive because `p<=2m`. Define

$$L(m,p,Q)=(2Q-p+1)((p-2)(3Q-p)-6m-9)-3(p-1)(m+p)^2.$$

Both factors of the first product are positive and increasing in `Q` for `Q>=3m-1`, `4<=p<=2m` (the second is at least `8m-15>0`). Since `d=Q+eps+2`, we have `Q>=2p-3`. If `L>0`, then `4a_0c_0-b_0^2>0`: indeed `K>=(p-2)(Q-p/3)-2m-3` and `4a_0c_0-b_0^2=(p-1)((2Q-p+1)K-(p-1)(m+p)^2)`. The identity `4a_0(a_0v^2+b_0v+c_0)=(2a_0v+b_0)^2+4a_0c_0-b_0^2` proves strict positivity without calculus.

Set `b=(3m+2)/2`, `L1(p)=L(m,p,3m-1)` and `L2(p)=L(m,p,2p-3)`. The exact endpoint polynomials are

$$L_1(4)=63m^2-270m-29>0,\qquad L_1(b)=L_2(b)=(90m^3-531m^2+48m+40)/4>0.$$

For the first value, write `m(63m-270)-29`; for the second use `90m-531>=9` when `m>=6`. The following two identities prove positivity on the entire required range:

$$\begin{aligned}
L_1(p)&=\frac{(b-p)L_1(4)+(p-4)L_1(b)}{b-4}+(p-4)(b-p)(2p+24m+5),\qquad 4\le p\le b;\\
L_2(b+x)&=L_1(b)+x\{3m(20m-51)+(48m-43)x+12x^2\},\qquad x\ge0.
\end{aligned}$$

Here `b>4` and all displayed excess terms are nonnegative. These are polynomial identities (clear denominators by multiplying by 2 or 4 where necessary), not assertions about real derivatives. The full scalar proof therefore uses only elementary ordered arithmetic and square positivity. For the original threshold theorem, `n>=H(m)` implies `Q>=2 floor(m^2/4)`, which satisfies the weaker hypotheses for all `m>=6`.

### Exact maxima before the threshold

The new corollary applies to every `m>=8` and `H(m-1)<n<H(m)`. The difference `H(m)-H(m-1)` is `m+2` for even `m` and `m+1` for odd `m`. Thus `H(m)-n<=m+1`, `Q>=2 floor(m^2/4)-m-1>=3m-1`, and `m^2-2Q<=2m+3`. Every nonsimple side has `c>=m` by the local budget, and `D>=Q>=2m>=2e` for the merge-and-balance comparison. If `c=m` and `3<=p<=m`, then

$$g_m(p)\le g_m(3),\qquad H(m)-g_m(3)=m^2/6-(m\bmod2)/2-1/3>m+1.$$

The first inequality follows by subtracting `g_m(3)` from `g_m(p)` to get `(p-3)(1/3-m^2/(3p))<=0`. This contradicts `n<=C<=g_m(p)`, so `p=2` when `c=m`. If an extremal nonsimple side has `a>m`, then `v>=1` implies `F>0` by the new scalar lemma, while `v=0` implies `R=e>=1` and `F=n-H(m)>=-m-1`. In both cases the remainder inequality gives `G>0` (in the second case its positive penalty is at least `D>=3m-1>m+1`). This contradicts extremality. Every nonsimple side therefore has `a=c=m`, `p=2`. Balancing the two supports' leaf counts strictly improves the local score unless balanced already. If both sides are simple, optimality likewise requires balance. Consequently every extremal candidate is a balanced broom or one of its eligible split-end variants. The individual split gains `H(m)-n>0` add, because these edge cuts are disjoint. Splitting all eligible ends is uniquely optimal up to unrooted isomorphism, and the maximum is

$$M_k(n)=W(B_{d,r})+(2-\varepsilon)(H(m)-n).$$

The interval contains `m+1` orders for even `m` and `m` orders for odd `m`, for either parity of `k`. No tree enumeration or finite scalar table is needed for this corollary. The code checks 19,475 half-integer samples of the polynomial identities for `6<=m<=100`, and 215,875 feasible scalar tuples at the minimal admissible order for `6<=m<=60`. Independent full-tree DP agrees in 76 cells from `m=8,...,13` (all orders for `m=8,9,10`, first/middle/last for `m=11,12,13`, both parities of `k`); it also checks 190 distinct explicit candidate constructions. These are diagnostics, not premises for the unbounded proof.

### Earlier independent diagnostic tests

The attached script also runs the following optional-in-principle diagnostics as part of its default verification:

- 168,960 positive integer-scaled endpoint signs for `6<=m<=50`, all `1<=e<=m` and `2<=p<=2m`. This includes parameter tuples beyond those geometrically feasible; it is a check of the analytic lower bound, not a replacement for its proof for unbounded `m`.
- 324 explicitly constructed before/after merge-and-transfer examples, including forks at even centres, with extra branches left unmerged. Each order, diameter and Wiener sum is checked by BFS and edge cuts. The two measured gains agree with the exact formulas.
- 141 explicit central-edge contractions on peripheral trees from the same small unlabelled-tree cross-check described above. Each resulting order, diameter and strictly positive non-broom gap increment (zero for the balanced broom) is checked directly.

All three sets passed in the archived run. In addition, ten explicitly constructed three-arm trees at odd arm lengths 3 through 21 verify the exact polynomial in Section 5. The main threshold proof uses nineteen elementary quadratic minima and short exact arithmetic; the additional classification uses 195 scalar profiles and the compatibility proof above. Both use **zero** finite tree-optimisation premises. The original 345 arithmetic triples, 14 early DP cells, 18 independent small-boundary cross-checks, three illustrative diameter-75 cells and 45 small-order exhaustive cross-check cells are diagnostics or examples, not premises of the theorems. The new code also checks the reduced polynomial and remainder identity in 26 high-fork and 690 small-parameter remainder diagnostics.

## 4. Complete exceptional classifications for k=6,7,8

These results retain the literature attribution in the manuscript. In particular, the diameter-five maxima at orders 11, 12 and 13 were already reported as 160, 198 and 238 in the anonymous candidate preprint cited there; the order-11 two-maximiser result also occurs in Wang and Guo (2008). The classifications for deficits 4 and 5 are treated by Pandey and Ravi (2026 preprint). The earlier unlabelled-tree computations overlap with Ilić et al. (2010). No claim of priority is made for these overlaps.

The following background references, formerly in the main bibliography, are retained here to document the attribution and keep the core paper focused:

- S. G. Wagner, *A class of trees and its Wiener index*, Acta Appl. Math. 91 (2006), 119–132.
- S. Wang and X. Guo, *Trees with extremal Wiener indices*, MATCH 60 (2008), 609–622.
- A. Ilić, A. Ilić and D. Stevanović, *On the Wiener index and Laplacian coefficients of graphs with given diameter or radius*, MATCH 63 (2010), 91–100.
- S. Mukwembi and V. Vetrík, *Wiener index of trees of given order and diameter at most 6*, Bull. Aust. Math. Soc. 89 (2014), 379–396.
- Anonymous, *The maximum Wiener index of trees with prescribed diameter: the sharp second-order constant*, unrefereed candidate preprint (25 November 2026), [doi:10.5281/zenodo.24520149](https://doi.org/10.5281/zenodo.24520149), as cited in the earlier public paper. This is not a verified publication or a claim of priority.

The notation agrees with the original full paper. `S_j` is a root with `j` leaf children. `[A,B,...]` is a root with the indicated unordered child subtrees. `U^t A` adds `t` unary roots above `A`; `U A` means `U^1 A`. For even diameter the displayed root is the centre, and for odd diameter `A \| B` joins the roots by the central edge. Separate structures in a cell represent nonisomorphic maximisers. The `check_compact.py` dictionary `EX` explicitly constructs all of them.

| k | d | Maximum W | Broom W | All maximisers |
|---:|---:|---:|---:|:---|
| 6 | 4 | 117 | 112 | `[S_2,S_2,S_2]` |
| 6 | 5 | 160 | 158 | `US_2 \| [S_2,S_2]`; `US_3 \| [S_1,S_2]` |
| 6 | 6 | 220 | 215 | `[US_1,US_2,US_2]` |
| 6 | 7 | 284 | 284 | `U^2 S_2 \| [US_1,US_2]`; `U^2 S_3 \| U[S_1,S_2]`; `U^2 S_3 \| U^2 S_4` |
| 7 | 4 | 146 | 140 | `[S_2,S_2,S_3]` |
| 7 | 5 | 198 | 194 | `US_3 \| [S_2,S_2]` |
| 7 | 6 | 270 | 260 | `[US_2,US_2,US_2]` |
| 7 | 7 | 342 | 339 | `U^2 S_2 \| [US_2,US_2]` |
| 7 | 8 | 436 | 432 | `[U^2 S_1,U^2 S_2,U^2 S_2]` |
| 8 | 4 | 179 | 170 | `[S_2,S_3,S_3]` |
| 8 | 5 | 238 | 232 | `US_3 \| [S_2,S_3]`; `[S_1,S_2] \| [S_2,S_2]`; `US_4 \| [S_2,S_2]` |
| 8 | 6 | 322 | 307 | `[US_2,US_2,US_3]` |
| 8 | 7 | 406 | 396 | `U^2 S_3 \| [US_2,US_2]` |
| 8 | 8 | 516 | 500 | `[U^2 S_2,U^2 S_2,U^2 S_2]` |
| 8 | 9 | 624 | 620 | `U^3 S_2 \| [U^2 S_2,U^2 S_2]` |
| 8 | 10 | 759 | 757 | `[U^3 S_1,U^3 S_2,U^3 S_2]` |
| 8 | 11 | 912 | 912 | `U^4 S_4 \| U^3[S_2,S_2]`; `U^4 S_4 \| U^4 S_5` |

In all other diameters `d>=3` for these deficits the balanced double broom is the unique maximiser. The table contains 23 distinct exceptional representatives across 17 cells. For each of the 14 earlier cells, the level-profile inequality and its equality conditions prove completeness; the unrestricted optimal counts independently agree. For the three boundary cells, the exact gap comparison proves completeness, and independent unrestricted optimisation confirms it.

### Explicit proof of the early failure at `(k,d)=(7,7)`

The theorem on deficits 6, 7 and 8 uses the split identity for all earlier diameters except `(7,7)`. At `(7,7)` the order is 14, whereas `H(3)=13`, so the ordinary split is not a winning witness. Take a fork with three paths of lengths 2, 2 and 3 to three supports, each carrying two leaves. This tree has order `1+2+2+3+6=14` and diameter `3+4=7`. With `f(q)=q(14-q)` its edge-cut sum is

$$W=6f(1)+3f(3)+3f(4)+f(5)=342>339=W(B_{7,6}).$$

This proves failure in the main theorem's remaining earlier cell without calling a tree optimiser. The complete maximum and uniqueness at that cell follow from the level-profile certificate, not merely from this witness.

### Explicit scope of the even-diameter side argument

For `d=2 ell`, partition the nonempty branches of the centre into two nonempty sides; every leaf in a side is at distance `ell` from that centre. If at least three central branches exist, one side includes at least two. In the threshold/interval argument a nonsimple side with `a<=m` is reduced to `a=c=m,p=2`, hence `R=0`. If its selected fork is the centre, then `p=ell`; for `ell>=3` this contradicts `p=2`. If the fork is not the centre, the selected branches lie in one central branch and a second central branch is wholly off the chosen path, contributing at least `ell` to `R`, again a contradiction. A nonsimple side with `a>m` is ruled out by the reduced gap except for the small exceptional rows, which explicitly allow a central fork. In the threshold range at `d=4`, the only case with `k>=3` is `k=3,n=7`, already covered by that table. The interval corollary has `d>=6`. This is why the eligible-end classification is exhaustive; it does not globally exclude all multiple-centre-branch trees in the small exceptional cases.

## 5. Two exceptional boundary winners and the re-entry example

At `k=9, n=19, d=10`, the unique maximiser consists of three arms, each a path of length 4 from the centre to a support carrying two leaves. Its index is 876; the broom has index 860. For `k=11, n=25, d=14`, replace arm lengths by 6; the corresponding indices are 2022 and 2020. Both structures and their uniqueness follow from the arithmetic table and are checked independently by the programme.

There is a direct explanation for the exceptional gains. Let `p>=3` be odd, and form a tree with three arms from one fork, each arm of length `p-1` ending in a support with two leaves. Its order is `3p+4`, diameter `2p` and deficit `p+4`. For this tree, `m=(p+3)/2`, `a=c=p+2`, `b=1`, `s=4`, `R=0`, `e=(p+1)/2` and `t1=t2=2`. The exact merge-and-balance identity (which does not itself require extremality or the threshold inequality) gives

$$
\begin{aligned}
W(B)-W(T)&=\tfrac{p(p-1)}2\left(3p+4-\frac4p-8-\frac{10p+7}3\right)
+\frac{(p+1)^2(p-1)}2\\
&=\frac{(p-1)(2p^2-13p-9)}6.
\end{aligned}
$$

At `p=5,7` the gaps are precisely -16 and -2. Both coincide with the proposed last failure order for their respective deficits. At `p=3` the gap is -10, but this occurs before the final failure for `k=7`; at every odd `p>=9` the gap is positive. This formula explains the change of sign for this three-arm family; the full necessary-condition table, not the polynomial alone, establishes the exceptional winners' uniqueness.

### Sharp lower range for re-entry

Let `j>=4` and `d=2 floor(j^2/4)+3`. The identity `H(j)=2 floor(j^2/4)+2j+3=d+2j` shows that the three orders correspond to `(k,n)=(2j,H(j)),(2j+1,H(j)+1),(2j+2,H(j)+2)`. At the first, the boundary theorem for even `k>=8` gives a tie (including `k=8,10`). At the second, the threshold theorem gives unique optimality, including `k=9,11`. At the third, `H(j+1)-H(j)-2=j+(j mod 2)>0`, so the split identity gives a strict loss. This is uniform for `j>=4`. It cannot hold for every `j>=3`: the middle order at `j=3` is precisely `(k,d)=(7,7)`, where the explicit witness above beats the broom. The V6 diagnostic `check_review.py` independently checks the witness by both BFS and edge cuts and all nine cells at `j=3,4,5` by unrestricted optimisation. The latter is not a proof premise.

For the fixed diameter 75 illustration, the main theorem gives the first two rows, and the new corollary gives the third (`k=26,m=13,H(12)=99,H(13)=113,n=101`). Thus `M_26(101)=W(B)+113-101=156450`. The three displayed broom scores come directly from the edge-cut formula `(r+2)(n-1)+sum_{j=1}^{d-2} f_n(j+1+floor(r/2))`. Unrestricted DP independently checks all three cells:

| n | Maximum W | Number of maximisers | Broom W |
|---:|---:|---:|---:|
| 99 | 148888 | 2 | 148888 |
| 100 | 152662 | 1 | 152662 |
| 101 | 156450 | 1 | 156438 |

## 6. Affine gaps and the fixed-deficit algorithm

This retains the proof of the auxiliary affine-gap lemma from the preceding compact revision. Fix a two-sided pattern of attachments to a diametral path, measured from its terminal ends. For an off-path vertex of near-end index `i` and height `h`, put `q=i-h>=0`. Its distance sum to the path is

$$\tfrac12d(d+1)-dq+h+i^2.$$

Indeed, summing `h+|i-j|` over `0<=j<=d` gives this expression. Opposite-side off-path pairs have distance `d-q_x-q_y`, and same-side pair distances are independent of `d`. On subtracting the common path-pair and off-path quadratic terms, the slope of a fixed pattern is `ab-sum(q_x)`, with `a+b=r`. The maximum possible slope is `floor(r^2/4)`, requiring both balanced `a,b` and all `q_x=0`. If an off-path branch is attached at index `i`, its first vertex has height one, so the latter condition forces `i=1`; the diameter constraint forces that branch to consist of a single leaf. Thus equality of slopes forces the balanced broom, and the gap from it for every other pattern has positive integer slope.

For `d>=2r+1`, every off-path branch of a peripheral-leaf tree uses at least `min(i,d-i)` extra vertices, so it attaches within `r` steps of a terminal end. The ends rooted at `v_r,v_(d-r)` have leaf depth `r`, total order `3r+2`, and a connecting path of length `d-2r>=1`. The roots are the two vertices of eccentricity `d-r`; they can be recovered from the unrooted tree, up to exchange. Enumerating such rooted pairs gives a finite pattern family independent of `d`. For each non-broom candidate, compute its gap `g` and positive slope `s` at `d0=2r+1`. Its last failure in the affine tail is `d0+floor(-g/s)` if this is at least `d0`. Take the maximum over candidates and check earlier diameters separately. This gives the original exact fixed-deficit algorithm, now unnecessary for the main threshold theorem.

The earlier centre-contraction lemma also remains valid: if the broom is optimal (including ties) at `d-1`, it is uniquely optimal at `d` when `d` is odd or `d>2r`. For an extremal candidate with peripheral leaves, contract the central edge in odd diameter or one incident edge at a degree-two centre in even diameter. The new tree has order and diameter both reduced by one, preserving the two-sided attachment indices and heights and hence the affine-gap increment. A non-broom candidate would then have a strictly positive gap at `d`. A third branch at an even centre of diameter `d>2r` would use more than `r` extras and is impossible. The diagnostic contractions in the code independently test this observation, but the present threshold proof does not need centre-contraction propagation.

## 7. Lean verification and provenance

Lean 4.28.0 verifies the revised threshold proof, the boundary and pre-transition classifications, the fourteen early classifications and the strengthened re-entry result. The latter holds for `j >= 4`, with a verified counterexample at `j = 3`. The proof includes the local-budget argument, merging and leaf transfer, remainder reduction, the nineteen quadratic minima and twelve nonpositive cases, and all 195 level profiles with their equality conditions.

The fixed-deficit algorithm is verified in Lean. Its initial range uses the proved status criterion for the balanced broom, and its tail uses the affine comparisons over finitely many end patterns. The centre-contraction propagation statement is proved from the analytic classification and explicit predecessors. The individual edge contractions described in Section 6 are exercised by the Python diagnostics.

The clean Lean build, axiom audit, kernel replay and dependency audit passed. The analytic route has 86 audited entry points, with six additional regression entry points for the earlier formalization. The main revised proof, interval classification and re-entry have no transitive dependency on the earlier unrestricted tree-optimisation certificates. The Python certificate and numerical regression tracks remain independently reproducible.

- [V6.1 Lean source and replay instructions](../lean/README.md)
- [Theorem-to-declaration correspondence](../lean/evidence/THEOREM_MAP.zh-CN.md) and [elaborated statement types](../lean/evidence/statement-types.log)
- [Axiom audit](../lean/evidence/Audit.log), [kernel replay](../lean/evidence/leanchecker.log) and [dependency audit](../lean/evidence/dependency-report.json)

The earlier public proof and reproducibility materials are available at:

- [Public preprint v1](https://www.alphaxiv.org/abs/2611.balanced-double-brooms-wiener-index).
- [Versioned original proof sources](https://github.com/YoumuKonpakuuz/wiener-threshold/tree/64cd2ec04a655cdb59813b5202a4750465ad6566).
- [Lean instructions](https://github.com/YoumuKonpakuuz/wiener-threshold/blob/64cd2ec04a655cdb59813b5202a4750465ad6566/lean/README.md).
- [Public verification run](https://github.com/YoumuKonpakuuz/wiener-threshold/actions/runs/45981185505).
- [Research contribution record](https://github.com/YoumuKonpakuuz/wiener-threshold/blob/main/EXPERIMENT.md).
