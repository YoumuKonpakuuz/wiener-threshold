# Experiment record · 实验记录

**Question.** Given an existing mathematics draft, how far could an AI carry the argument and supply evidence that another reader could check? The human participant selected the draft, requested a critique and revision, asked for a Lean proof, and chose to share the outcome. The starting draft's own authorship is undocumented here.

| Stage | Evidence |
| --- | --- |
| Starting material | The supplied Chinese draft defined the least eventual threshold and gave a method for every fixed $k$. It classified the extremisers for $k=6,7,8$ and reported the thresholds $14,16,20,20,26,26,34$ for $k=6,\ldots,12$. It included two Python listings for enumeration and cross-checking. |
| Subsequent work | OpenAI Codex developed the branch comparison and the all-parameter threshold argument, extended the computations and added independent checks, revised the paper in English and Chinese, and wrote the Lean formalisation. The paper states where earlier literature supplies an ingredient or covers the same cases. |
| What a reader can check | Inspect the [threshold statement](lean/Wiener/AllThresholds.lean), compare its definitions with the paper, rebuild the [proof and axiom audit](lean/README.md), and replay the [numerical checks](supplement/README.md). The Lean audit covers the selected formal statements and their logical dependencies. The Python run separately checks the archived numerical outputs. |

The starting artifact was titled *近最大直径树的 Wiener 指数：精确极值分类与最小连续阈值*. Its SHA-256 was `03192c6dd0e9827c79264c0ed6549617cc6cb71fb4ac7be622707eb016c816c1`. Readers with a copy can use this digest to identify the input. The table records its contents for readers who do not have it.

This release documents one prompted trajectory. It gives no estimate of performance across other problems, models or repeated trials. The formal proof can be checked independently of this account. Questions of historical priority and agreement between the mathematical definitions and the intended problem require reading the paper and the cited literature.

## 中文说明

发起者想检验的是：给 AI 一篇已有实质性内容的数学初稿，它能独立把论证推进多远，又能留下哪些供他人检查的证据？

| 环节 | 已知情况 |
| --- | --- |
| 起点 | 初稿已定义“此后每一阶都唯一最优”的最小阈值，给出适用于任意固定 $k$ 的阈值算法、$k=6,7,8$ 的极值树分类、$k=6$ 至 $12$ 的七个阈值，并附有两份 Python 程序。上面的标题与 SHA-256 标识了收到的原稿。 |
| 人的参与 | 提供初稿，提出审读、改进与 Lean 验证的要求，并决定公开分享。现有记录无法确定初稿本身的作者。 |
| AI 的后续工作 | Codex 推导分枝比较，补上统一闭式及临界分类的论证，扩展数值核验，修订中英文论文，并编写 Lean 工程。 |
| 可独立复核的部分 | 读者可以逐项比对纸面命题和 [Lean 声明](lean/Wiener/AllThresholds.lean)，重跑证明，再用 [数值补充材料](supplement/README.md) 复核表格与实例。检查算法和证明源码时都可以从具体定义追溯到结论。 |

本记录只涉及一次有明确起点和人工指定目标的实验。材料足以让读者复核这次交付的数学结果；推断 AI 在其他研究问题上的成功率还需要独立样本和对照。已有文献与本工作的交集可从下列文献和论文引言查起。

## Closely related work · 相关文献

- Sun et al. proved eventual uniqueness at fixed order–diameter difference. [Journal article](https://doi.org/10.1016/j.amc.2019.03.025)
- Borovićanin et al. give sufficient bounds on the two sides of the transition, including the triple-broom comparison. [Theorem 2.13 and Proposition 2.15](https://arxiv.org/html/2507.17885v2)
- Pandey and Ravi classify the extremisers at diameters $n-4$ and $n-5$. [Authors' preprint](https://arxiv.org/abs/2605.24855)
- An anonymous candidate preprint gives a diameter-five characterisation that also accounts for three finite examples in this paper. [Public manuscript and stated review status](https://evidencepress.org/releases/wiener-index-trees-diameter-second-order/)
