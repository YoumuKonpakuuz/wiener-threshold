# Wiener 阈值 V6.1 的 Lean 4.28.0 形式化

本地工程固定在 Lean 4.28.0，包含 V6.1 解析证明和原有形式化的回归目标。

- [验收报告](evidence/ACCEPTANCE.zh-CN.md)列出实际重放结果和证明路线。
- [定理对应表](evidence/THEOREM_MAP.zh-CN.md)链接原稿结论、Lean 声明和实际 elaborated 类型。
- `Wiener.lean` 导入完整库，`Audit.lean` 检查传递公理，`RouteRoots.txt` 列出解析和回归入口，`RouteAllowlist.txt` 列出审核过的基础依赖。
- 在已安装 Lean 4.28.0 和 Python 3 的 Windows 环境中，可运行 `pwsh -File tools/verify_compact.ps1` 重新执行全部 Lean 检查。指定工具链时传入 `-LeanBin`，指定 Python 时传入 `-PythonExe`。

下文记录最初的工程和它的回归声明。

# Lean supplement for the sharp Wiener threshold

This project uses Lean 4.28.0 and its standard libraries. Distances count edges. The optimisation domain consists of finite trees of order $n$ and diameter $d=n-k$, with $k\ge1$ and $d\ge3$. The order threshold is the least integer $N\ge k+3$ such that the balanced double broom uniquely maximises the Wiener index at every order $n\ge N$. Uniqueness is up to unrooted graph isomorphism.

## Reproducing the checks

With the pinned Lean toolchain and Python 3 available, run the following command from this directory.

```sh
python verify.py
```

The script checks the version, builds the proof from the sources, runs the axiom audit in `Audit.lean`, and replays the project's compiled declarations with Lean's `leanchecker`. The finite cases are scheduled by module to limit memory use. A first build takes several minutes. No mathlib checkout or Python libraries are required. The proof can also be checked with the following three commands.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v Wiener
```

The optional generator in `tools/generate_end_certificates.py` regenerates the tables used to certify inequalities between rooted ends. The proof checks the entries against a recurrence proved sound for all admissible trees. Rebuilding uses the tables already present in the Lean sources.

## Main declarations

| Claim | Declaration |
| --- | --- |
| Least eventual threshold for every positive integer $k$ | `Wiener.Paper.exact_threshold` |
| Explicit boundary representatives, their order and diameter, maximality, pairwise nonisomorphism and exhaustiveness | `Wiener.PublishedBoundary.complete_boundary` |
| Balanced broom status at each diameter for $k\ge8$ | `Wiener.Paper.all_diameters_status` |
| Re-entry at a fixed diameter as the order increases | `Wiener.Paper.fixed_diameter_reentry` |
| Exceptional maximisers for $k=6,7,8$, their values and pairwise nonisomorphism | `Wiener.Exceptions.exceptional_winners`, `optimal_score`, `distinct_winners` |
| Uniqueness on the remaining diameters for $k=6,7,8$ and the three broom polynomials | `Wiener.Exceptions.all_other_diameters`, `broom_polynomial` |
| Exact global maxima at diameter 75 and orders 99, 100 and 101 | `Wiener.Example75.order99`, `order100`, `order101` |

In the boundary theorem the hypotheses are $k=8$, $k=10$, or $k\ge12$. Its conclusion `CompleteBoundary k` includes the cardinality of the explicit list. The list has two members for even $k$ and three for odd $k$. For $k=9,11$, `Wiener.Paper.exceptional_comparisons` gives an explicit strict competitor at the proposed boundary.

## Relating the model to the manuscript

The main tree type starts with a single vertex. Its second constructor joins two disjoint rooted trees by one edge between their roots. A child ordering and root permit recursive proofs. `Tree.Iso` allows any bijection of vertices preserving distances. The proof `Wiener.Trees.Tree.iso_iff_graph_iso` identifies this relation with an unrooted adjacency-preserving isomorphism. `graph_distance` identifies the recursive distances with shortest walk lengths in the graph. `maximises_wiener_iff` relates the doubled, ordered-pair objective to the usual Wiener index, which counts each unordered pair once. `Wiener.Finite.realise` explicitly embeds every leaf-attachment history in this model with a bijective distance-preserving map.

The audit reads transitive logical dependencies. It fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. These are standard Lean principles for propositional extensionality, classical choice, and quotients. The public release includes the [local Lean verification log](../verification/lean.log) and the [instructions for the numerical cross-checks](../supplement/README.md).
