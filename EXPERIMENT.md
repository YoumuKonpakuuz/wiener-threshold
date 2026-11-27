# Experiment record · 实验记录

[alphaXiv AI Track preprint · 公开预印本](https://www.alphaxiv.org/abs/2611.balanced-double-brooms-wiener-index)

**Question.** How far could AI systems take an open-ended mathematical research request, from choosing a problem to producing a proof that another reader could check? The early chronology below is the human coordinator's account. The draft identifies which results were present at the handoff to Codex. The proof files and verification logs document the final output.

| Stage | Evidence |
| --- | --- |
| Human coordination | The coordinator asked ChatGPT to conduct mathematical research autonomously, organised the handoffs and reviews, requested a Lean proof and chose to publish the result. |
| ChatGPT and Gemini | ChatGPT searched the literature, selected the extremal-tree problem and obtained an initial classification. Gemini reviewed the draft. ChatGPT then revised the proofs, the account of prior work and the algorithm for every fixed $k$. |
| Handoff to Codex | The revised Chinese draft defined the least eventual threshold and gave a method for each fixed $k$. It classified the extremisers for $k=6,7,8$, reported the thresholds $14,16,20,20,26,26,34$ for $k=6,\ldots,12$, and included two Python listings for enumeration and cross-checking. |
| Codex | Building on that material, OpenAI Codex derived the closed form for all $k\ge8$ and the boundary classification for $k\ge12$ using branch comparisons and finite checks. It extended the numerical cross-checks, revised the English and Chinese manuscripts and wrote the Lean formalisation. The paper credits prior work where it supplies an ingredient or covers the same cases. |
| What a reader can check | Inspect the [threshold statement](lean/Wiener/AllThresholds.lean), compare its definitions with the paper, rebuild the [proof and axiom audit](lean/README.md), and replay the [numerical checks](supplement/README.md). The Lean audit covers the selected formal statements and their logical dependencies. The Python run separately checks the archived numerical outputs. |

The starting artifact was titled *近最大直径树的 Wiener 指数：精确极值分类与最小连续阈值*. Its SHA-256 was `03192c6dd0e9827c79264c0ed6549617cc6cb71fb4ac7be622707eb016c816c1`. Readers with a copy can use this digest to identify the input. The table records its contents for readers who do not have it.

This release documents one prompted trajectory. It gives no estimate of performance across other problems, models or repeated trials. The formal proof can be checked independently of this account. Questions of historical priority and agreement between the mathematical definitions and the intended problem require reading the paper and the cited literature.

## 中文说明

实验始于一个开放的问题：AI 能否从自主选题一路推进到他人可检验的数学证明？前期经过据发起者回顾整理，交接稿可用于核对 Codex 接手时已有的内容，最终的数学结果可通过源码和运行记录复核。

| 环节 | 已知情况 |
| --- | --- |
| 人的参与 | 向 ChatGPT 提出宽泛的自主数学研究要求，组织各阶段的工作和审查，提出 Lean 验证要求，并决定公开分享。 |
| ChatGPT 和 Gemini | ChatGPT 检索文献、自主选题并完成初步极值分类。Gemini 审查初稿，随后 ChatGPT 修订证明、文献定位和适用于任意固定 $k$ 的阈值算法。 |
| 向 Codex 交接 | 修订稿已定义“此后每一阶都唯一最优”的最小阈值，给出一般算法、$k=6,7,8$ 的极值树分类及 $k=6$ 至 $12$ 的七个阈值，并附有两份 Python 程序。上面的标题和 SHA-256 标识该稿。 |
| Codex 的后续工作 | 在这一起点上推导所有 $k\ge8$ 的统一闭式，并以分枝比较和有限核查证明 $k\ge12$ 的临界阶极值结构分类。扩展数值交叉核验，修订中英文论文，并编写 Lean 形式化工程。 |
| 可独立复核的部分 | 读者可以逐项比对纸面命题和 [Lean 声明](lean/Wiener/AllThresholds.lean)，重跑证明，再用 [数值补充材料](supplement/README.md) 复核表格与实例。检查算法和证明源码时都可以从具体定义追溯到结论。 |

本记录只涉及一次有明确起点和人工指定目标的实验。材料足以让读者复核这次交付的数学结果；推断 AI 在其他研究问题上的成功率还需要独立样本和对照。已有文献与本工作的交集可从下列文献和论文引言查起。

## Closely related work · 相关文献

- Sun et al. proved eventual uniqueness at fixed order–diameter difference. [Journal article](https://doi.org/10.1016/j.amc.2019.03.025)
- Borovićanin et al. give sufficient bounds on the two sides of the transition, including the triple-broom comparison. [Theorem 2.13 and Proposition 2.15](https://arxiv.org/html/2507.17885v2)
- Pandey and Ravi classify the extremisers at diameters $n-4$ and $n-5$. [Authors' preprint](https://arxiv.org/abs/2605.24855)
- An anonymous candidate preprint gives a diameter-five characterisation that also accounts for three finite examples in this paper. [Public manuscript and stated review status](https://evidencepress.org/releases/wiener-index-trees-diameter-second-order/)
