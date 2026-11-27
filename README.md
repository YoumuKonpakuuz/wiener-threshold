# The sharp Wiener threshold for balanced double brooms

[中文说明](README.zh-CN.md) · [alphaXiv preprint (AI Track)](https://www.alphaxiv.org/abs/2611.balanced-double-brooms-wiener-index) · [Paper (PDF)](paper/manuscript.pdf) · [Experiment record](EXPERIMENT.md)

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

## Read and reproduce

| To inspect | Start here |
| --- | --- |
| Definitions, proof and related work | [English paper](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [Chinese manuscript](paper/manuscript.zh-CN.md) |
| The Lean statements and their hypotheses | [Threshold for all positive deficits](lean/Wiener/AllThresholds.lean) · [Boundary classification](lean/Wiener/PublishedBoundary.lean) |
| Proof checks | [Lean instructions](lean/README.md) · [Recorded local run](verification/lean.log) |
| Enumeration and numerical checks | [Programs and reproduction guide](supplement/README.md) · [Recorded local run](verification/numerical.log) |

Install Lean and make Lake available on your path. The project pins Lean 4.28.0. With Python 3.12 or 3.13, run the proof check from the repository root. [Lean installation guide](https://lean-lang.org/install/)

~~~sh
cd lean
python verify.py
~~~

The script builds the sources, audits the axioms of the named declarations and replays the project modules with Lean's kernel checker. The main theorem is `Wiener.Paper.exact_threshold`. For the separate numerical check, start in the repository root in a Python environment of your choice.

~~~sh
cd supplement
python -m pip install --only-binary=:all: --require-hashes -r requirements.txt
python verify.py
~~~

The two checks also have a [GitHub Actions workflow](.github/workflows/verify.yml). To rebuild the English PDF, run `tectonic manuscript.tex` from `paper/`.

## Reuse

The Lean and Python code and build scripts use MIT-0. The original paper, documentation and research data use CC BY 4.0. For attribution to this project, use its title and link to the version you used. Third-party works retain their own terms. [License scope and full texts](LICENSE)
