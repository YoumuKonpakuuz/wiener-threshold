# 平衡双扫帚树的 Wiener 指数精确阈值

[English](README.md) · [alphaXiv 预印本（AI Track）](https://www.alphaxiv.org/abs/2611.balanced-double-brooms-wiener-index) · [V6.1 英文 PDF](paper/manuscript.pdf) · [补充材料](paper/SUPPLEMENT.md) · [初版中文论文](paper/manuscript.zh-CN.md)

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

## V6.1 形式化验证

Lean 4.28.0 已验证新版阈值证明、临界阶与阈值前区间分类、附录 17 个单元的完整分类，以及两条推论。固定直径的重入结论覆盖 `j >= 4`，`j = 3` 有显式反例。固定亏量算法已证明会返回最小阈值。干净副本通过完整构建、公理审计、内核重放和传递依赖审计。 [论文与 Lean 声明对应表](lean/evidence/THEOREM_MAP.zh-CN.md) · [验收结果](lean/evidence/ACCEPTANCE.zh-CN.md)

## 阅读和复现

| 想核对什么 | 从哪里开始 |
| --- | --- |
| V6.1 正文与数学补充材料 | [英文 PDF](paper/manuscript.pdf) · [LaTeX 源码](paper/manuscript.tex) · [补充材料](paper/SUPPLEMENT.md) |
| 新版解析证明 | [精确阈值](lean/Wiener/CompactThreshold.lean) · [阈值前区间](lean/Wiener/CompactInterval.lean) · [重入结论](lean/Wiener/CompactReentry.lean) |
| 构建、公理、内核和依赖检查 | [Lean 说明](lean/README.md) · [公理日志](lean/evidence/Audit.log) · [内核重放](lean/evidence/leanchecker.log) · [依赖审计](lean/evidence/dependency-report.json) |
| 独立数值复算 | [V6.1 复现说明](paper/README.md) · [原版回归工具](supplement/README.md) |
| 初版论文 | [初版中文稿](paper/manuscript.zh-CN.md) · [原版 Lean 源码快照](https://github.com/YoumuKonpakuuz/wiener-threshold/tree/64cd2ec04a655cdb59813b5202a4750465ad6566) |

本工程固定使用 Lean 4.28.0。准备 Lean、Lake 和 Python 3 后，从仓库根目录运行下面的命令。 [Lean 安装说明](https://lean-lang.org/install/)

~~~sh
cd lean
python verify.py
lake env lean RouteAudit.lean
python tools/audit_routes.py
~~~

新版精确阈值的声明为 `Wiener.CompactV6.exact_threshold_analytic`。回到仓库根目录可分别运行 V6.1 的两条数值复现轨道。

~~~sh
python paper/verify.py --mode certificate
python paper/verify.py --mode regression
~~~

自动复验配置见 [GitHub Actions 工作流](.github/workflows/verify.yml)。安装 LuaLaTeX 及补充材料中列出的宏包后，从仓库根目录运行 `python paper/build_paper.py`，可在独立目录重编英文 PDF。

## 开放使用

Lean、Python 和构建脚本使用 MIT-0。原创论文、文档和研究数据使用 CC BY 4.0。引用时可写项目标题并链接到所用版本，无需个人署名。第三方作品沿用各自的许可。[许可范围及全文](LICENSE)
