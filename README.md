# The sharp Wiener threshold for balanced double brooms

[中文说明](README.zh-CN.md) · [alphaXiv preprint (AI Track)](https://www.alphaxiv.org/abs/2611.balanced-double-brooms-wiener-index) · [V6.1 paper (PDF)](paper/manuscript.pdf) · [Supplement](paper/SUPPLEMENT.md) · [Experiment record](EXPERIMENT.md)

Among all trees with a given number of vertices and a given diameter, which tree has the largest sum of distances between pairs of vertices? This repository gives an exact threshold for the balanced double broom, together with a paper, a Lean proof and two ways to check the results locally.

According to the human coordinator, the experiment began with an open-ended request to ChatGPT to conduct mathematical research. ChatGPT searched the literature, chose the extremal-tree problem and obtained an initial classification. Gemini reviewed the draft. ChatGPT then revised the proofs, clarified the relation to earlier work and refined the threshold algorithm for arbitrary fixed $k$.

The draft handed to Codex already classified the extremal trees for $k=6,7,8$, gave seven thresholds through $k=12$ and included two Python programs. From that starting point, Codex derived the closed form for all $k\ge8$, classified the extremal trees one order below the threshold for $k\ge12$, extended the numerical checks and wrote the Lean proof. The coordinator organised the handoffs, requested formal verification and decided to publish. [Experiment record](EXPERIMENT.md)

## The theorem

Let $n$ be the number of vertices, $d\ge3$ the diameter in edges and $k=n-d\ge1$. To make the balanced double broom, start with a path of $d-2$ edges and attach $k+1$ leaves to its ends, divided as evenly as possible. The Wiener index of a tree is the sum of the distances over unordered pairs of distinct vertices.

For fixed $k$, let $N_*(k)$ be the least admissible order such that the balanced double broom is the unique maximiser, up to unrooted isomorphism, at **every** order $n\ge N_*(k)$. For $k\ge8$, put $m=\lfloor k/2\rfloor$. Then

$$
N_*(k)=2+2\left\lfloor\frac{(m+2)^2}{4}\right\rfloor.
$$

For $k=1,\ldots,7$ the thresholds are $4,5,8,10,12,14,16$, respectively. At the preceding order $N_*(k)-1$ for $k\ge12$, exactly two isomorphism classes maximise the index when $k$ is even and three when $k$ is odd. For example, when $k=14$ the threshold is 42. There are two maximisers on 41 vertices and a unique maximiser on 42.

## Formal verification in V6.1

Lean 4.28.0 verifies the revised threshold proof, the critical and pre-transition classifications, the full set of 17 exceptional cells, and both corollaries. The fixed-diameter re-entry result holds for `j >= 4`, with an explicit counterexample at `j = 3`. The fixed-deficit algorithm is proved to return the least threshold. The clean replay passed the build, axiom audit, kernel replay and transitive dependency audit. [Theorem map](lean/evidence/THEOREM_MAP.zh-CN.md) · [Audit results](lean/evidence/exit-codes.txt)

## Read and reproduce

| To inspect | Start here |
| --- | --- |
| V6.1 paper and mathematical supplement | [PDF](paper/manuscript.pdf) · [LaTeX](paper/manuscript.tex) · [Supplement](paper/SUPPLEMENT.md) |
| Revised proof entry points | [Exact threshold](lean/Wiener/CompactThreshold.lean) · [Interval classification](lean/Wiener/CompactInterval.lean) · [Re-entry](lean/Wiener/CompactReentry.lean) |
| Build, axiom, kernel and dependency checks | [Lean instructions](lean/README.md) · [Axiom audit](lean/evidence/Audit.log) · [Kernel replay](lean/evidence/leanchecker.log) · [Dependency audit](lean/evidence/dependency-report.json) |
| Numerical reproduction | [V6.1 verification package](paper/README.md) · [Original regression tools](supplement/README.md) |
| Earlier paper | [Original Chinese manuscript](paper/manuscript.zh-CN.md) · [Original Lean proof snapshot](https://github.com/YoumuKonpakuuz/wiener-threshold/tree/64cd2ec04a655cdb59813b5202a4750465ad6566) |

With Lean 4.28.0, Lake and Python 3 on your path, run the following from the repository root. [Lean installation](https://lean-lang.org/install/)

~~~sh
cd lean
python verify.py
lake env lean RouteAudit.lean
python tools/audit_routes.py
~~~

The main threshold declaration is `Wiener.CompactV6.exact_threshold_analytic`. From the repository root, run the two V6.1 numerical tracks independently.

~~~sh
python paper/verify.py --mode certificate
python paper/verify.py --mode regression
~~~

See the [GitHub Actions workflow](.github/workflows/verify.yml) for the automated checks. With LuaLaTeX and the packages named in the supplement installed, run `python paper/build_paper.py` from the repository root to build the PDF in a separate directory.

## Reuse

The Lean and Python code and build scripts use MIT-0. The original paper, documentation and research data use CC BY 4.0. For attribution to this project, use its title and link to the version you used. Third-party works retain their own terms. [License scope and full texts](LICENSE)
