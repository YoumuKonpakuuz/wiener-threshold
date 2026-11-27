# 平衡双扫帚树的 Wiener 指数精确阈值

[English](README.md) · [alphaXiv 预印本（AI Track）](https://www.alphaxiv.org/abs/2611.balanced-double-brooms-wiener-index) · [中文论文](paper/manuscript.zh-CN.md) · [英文 PDF](paper/manuscript.pdf)

固定一棵树的顶点数和直径，怎样让所有顶点对之间的距离之和最大？本项目给出了平衡双扫帚从哪一阶开始持续成为唯一最优解的精确答案，也公开了论文、Lean 证明和可复算的枚举程序。

据发起者回顾，最初的要求是请 ChatGPT 自主开展数学研究，没有指定题目。ChatGPT 检索文献，选定树的 Wiener 指数极值问题，并完成初步分类。Gemini 审查初稿后，ChatGPT 修订了证明，梳理了与前人工作的关系，并完善了适用于任意固定 $k$ 的阈值算法。

交给 Codex 的稿件已经包含 $k=6,7,8$ 的极值树分类、从 $k=6$ 到 $12$ 的七个阈值，以及两份 Python 程序。Codex 在此基础上推导了适用于所有 $k\ge8$ 的统一闭式，证明了 $k\ge12$ 时阈值前一阶的极值树分类，扩展了数值核验，并编写了 Lean 形式化证明。发起者组织各阶段的工作，提出形式化验证要求，并决定公开发布。[实验记录](EXPERIMENT.md)

## 数学结论

设树有 $n$ 个顶点，直径 $d\ge3$ 按边数计算，记 $k=n-d\ge1$。取一条长 $d-2$ 条边的路径，把 $k+1$ 个叶子尽量均匀地挂到两端，就得到平衡双扫帚。Wiener 指数是所有互异顶点的无序对之间的距离之和。

固定 $k$，让 $N_*(k)$ 表示这样的最小可行阶数：从这一阶起，**此后的每一阶**都是平衡双扫帚唯一达到最大 Wiener 指数，同构的树算作一种。对 $k\ge8$，令 $m=\lfloor k/2\rfloor$，则

$$
N_*(k)=2+2\left\lfloor\frac{(m+2)^2}{4}\right\rfloor.
$$

$k=1,\ldots,7$ 对应的阈值依次是 $4,5,8,10,12,14,16$。对 $k\ge12$，在阈值前一阶 $N_*(k)-1$，偶数 $k$ 恰有两种极值树，奇数 $k$ 恰有三种。例如 $k=14$ 时阈值为 42。41 个顶点时有两种树并列第一，42 个顶点起每一阶都只有一种。

## 阅读和复现

| 想核对什么 | 从哪里开始 |
| --- | --- |
| 定义、纸面证明、与已有文献的关系 | [中文论文](paper/manuscript.zh-CN.md) · [英文 PDF](paper/manuscript.pdf) · [LaTeX 源码](paper/manuscript.tex) |
| 主定理在 Lean 中究竟怎样表述 | [全部正整数参数的阈值定理](lean/Wiener/AllThresholds.lean) · [临界阶的极值树分类](lean/Wiener/PublishedBoundary.lean) |
| 如何重跑形式化证明 | [Lean 说明](lean/README.md) · [本次本地验证日志](verification/lean.log) |
| 如何独立复算数值 | [算法和运行说明](supplement/README.md) · [本次数值复核日志](verification/numerical.log) |

本工程固定使用 Lean 4.28.0。安装 Lean 及其附带的 Lake，准备 Python 3.12 或 3.13 后，在仓库根目录运行以下命令。[Lean 安装说明](https://lean-lang.org/install/)

~~~sh
cd lean
python verify.py
~~~

脚本会从源码构建，检查指定定理依赖的公理，再用 Lean 的内核检查器重放证明。主定理名为 `Wiener.Paper.exact_threshold`。如要核对数值，在单独的 Python 环境中从仓库根目录运行：

~~~sh
cd supplement
python -m pip install --only-binary=:all: --require-hashes -r requirements.txt
python verify.py
~~~

仓库包含上述两项检查的 [GitHub Actions 工作流](.github/workflows/verify.yml)。在 `paper/` 目录运行 `tectonic manuscript.tex` 可以重建英文 PDF。

## 开放使用

Lean、Python 和构建脚本使用 MIT-0。原创论文、文档和研究数据使用 CC BY 4.0。引用时可写项目标题并链接到所用版本，无需个人署名。第三方作品沿用各自的许可。[许可范围及全文](LICENSE)
