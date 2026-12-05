# Wiener V6.1 论文与 Lean 声明对应表

冻结输入为桌面审阅包中的 `manuscript.tex`、`manuscript.pdf`、`SUPPLEMENT.md` 和 `FORMALIZATION_ACCEPTANCE.md`。`CompactV6` 在 `Wiener` 命名空间下。逐项展开后的 Lean 类型见 [statement-types.log](statement-types.log)。完整的类型和证明体依赖可从 [dependency-graph.jsonl](dependency-graph.jsonl) 追溯。

| 冻结稿数学内容 | Lean 声明及结论 |
|---|---|
| 有限树模型、最短路、无根同构、普通 Wiener 指数、最大值存在 | `Wiener.Finite.realise`、`Wiener.Trees.Tree.graph_distance`、`iso_iff_graph_iso`、`maximises_wiener_iff`、`twiceW_eq`、`maximiser_exists`。证明适用域是所有符合阶数与直径的有限树。 |
| Eq. (1)，双扫帚与拆端 | `Wiener.Trees.Tree.wienerIndex_eq_edgeCutSum`、`balanced_among_brooms`、`split_data` 和 `Wiener.Ties.toggle_left`、`toggle_right`。给出边切割公式、双扫帚配平、保持阶数和直径的拆端及精确分差。 |
| Lemma 1，周边叶与直径路径两侧 | `Wiener.Reroot.every_leaf_is_peripheral`、`Wiener.Centre.ecc_via_root`、`central_ends`、`maximal_canonical`。中心切割允许端高相差一，覆盖奇偶直径。 |
| Lemma 2 与 Eq. (2)，局部预算 | `CompactV6.local_budget_of_fork`、`local_budget`、`budget_upper`、`Wiener.Ends.arm_or_fork`。对应深叉选择、保持阶数与直径的合并、乘以正因子后的预算上下界及取等的分支长度和叶数限制。 |
| Eq. (3)–(4)，合法的合并、批量迁叶与分差 | `CompactV6.merged_arm_of_fork`、`transfer_many`、`merge_balance_comparison`、`excess_merge_bound`。精确分差声明保留叶数不平衡项和余下顶点的距离矩。余量为零时该距离矩为零，`threshold_side_cases` 用叉的穷尽引理恢复全部分支。 |
| Eq. (5)–(6)，简化式与余项消去 | `CompactV6.reduced_gap_budget_form`、`remainder_identity`、`remainder_bound`、`remainder_elimination`。 |
| Lemma 3，统一二次式不等式 | `CompactV6.reduced_gap_positive`，其证明含 `quadratic_two`、`quadratic_three`、`discriminant_positive`、`left_endpoint`、`chord_identity`、`right_identity`。分母以正整数尺度消去。 |
| Eq. (7) 与 Table 1，19 项最小值与 12 项非正情形 | `CompactV6.table_minima`、`table_nonpositive`、`high_fork_positive`、`small_gap_classification`、`threshold_excess_rows`。包含奇偶修正、高叉的完整排除及下一直径的严格正性。 |
| Theorem 1，所有正亏量的最小最终阈值 | `CompactV6.exact_threshold_analytic`。小亏量的临界结构见 `small_boundary_iff` 与 `small_boundary_distinct`，常规临界族见 `regular_boundary_iff` 与 `regular_boundary_complete`。 |
| Theorem 1 与补充材料 §5，例外临界结构及各直径状态 | `CompactV6.exceptional_nine_analytic`、`exceptional_eleven_analytic`、`all_diameters_analytic`、`failure_diameter_iff`。两个例外的唯一最大值分别为 876 和 2022。 |
| Corollary 1，阈值前区间 | `CompactV6.interval_iff`、`interval_unique`、`interval_value`。对每个 `m ≥ 8`、`H(m-1) < n < H(m)` 及两种奇偶，证明极大类的充要条件、存在、唯一性和精确最大值。 |
| Theorem 2，扫帚失效区间与指数多项式 | `CompactV6.small_failure_analytic`、`broom_polynomial_analytic`。`reentryThree_data`、`reentryThree_failure` 证明 `(k,d)=(7,7)` 的显式严格反例。 |
| 补充材料 §2、§4，195 项层分布与 14 个早期最大值 | `CompactV6.Levels.mem_partitions`、`profile_table`、`level_square_bound`、`square_mass_parity`、`side_layer_cut_score`、`side_profile`、`side_layer_scalar_bound`、`winning_profile_table`、`early_exact_scores`。`compatibility_23336`、`compatibility_22238`、`compatibility_22337` 与 `corrected_profile_bound_810` 给出 `(8,10)` 的三项修正，`early_810_score` 给出该单元的准确最大值 759。 |
| 补充材料 §2、§4，全部 17 个单元的取等和同构分类 | `CompactV6.Levels.side_eq_chainSupports_aux`、`early_even_necessity`、`early_odd_necessity` 从获胜层分布推出链臂及末端叶数。三个边界单元由 `small_boundary_iff` 覆盖。`CompactV6.appendix_winners_analytic`、`appendix_optimum_analytic`、`appendix_representative_count` 与 `Levels.appendix_distinct` 给出双向分类、准确分数和同一单元内的两两非同构，共 23 个代表。 |
| Corollary 2，重入与直径 75 | `CompactV6.fixed_diameter_reentry_analytic` 覆盖 `j ≥ 4`，`reentryThree_failure` 对应 `j=3`。`order99_analytic`、`order100_analytic`、`order101_analytic` 给出最大值 148888、152662、156450。 |
| 补充材料 §6，仿射间隙、有限模式与固定亏量算法 | `Wiener.Trees.Tree.affine_gap`、`Wiener.Ends.maximum_slope`、`CompactV6.finite_patterns_cover`、`separated_roots_by_eccentricity`、`tail_gap`、`tail_slope_zero_iso`、`tail_iso_slope_zero`、`affine_failure_iff`、`tail_cutoff_iff`、`fixed_deficit_with_correct`、`fixed_deficit_algorithm_correct`。算法对早期直径使用已证明的状态条件，尾段使用固定高度端模式和仿射截断，返回所有正亏量的最小阶数阈值。 |
| 补充材料 §6，中心收缩所得的传播结论 | `CompactV6.centre_contraction_consequence`。在原假设下由已证解析分类与严格前驱反例推出传播命题。实际 Lean 证明采用此推导，稿件给出的逐边收缩构造另有 Python 诊断。 |
