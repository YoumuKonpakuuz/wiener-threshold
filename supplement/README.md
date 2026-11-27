# Computational supplement

This directory accompanies *The sharp threshold for balanced double brooms among trees of prescribed diameter*. For the finite part of the sharp threshold theorem, run the following command from this directory with Python 3.10 or newer. It uses the standard library and constructs its own inputs.

~~~sh
python verify_thresholds.py
~~~

The program optimises over all unlabelled trees of each specified order and diameter. It computes both the optimum and its multiplicity. The final lines in `boundary.log` record the last failure at each parameter, the tested diameter range, and the comparison with explicit split constructions. In total it checks 574 parameter pairs for deficits 1 through 23. The extension to an infinite tail uses the strict-slope theorem. For deficits 24 and above, inequalities and extremal transformations establish the threshold and boundary classification. See the [paper](../paper/manuscript.pdf) and its [Lean formalisation](../lean/README.md).

The full replay uses NetworkX 3.6.1. Use Python 3.12 or 3.13 in a virtual environment and keep Python assertions enabled. The release records the exact versions and results in the [local numerical verification log](../verification/numerical.log).

## Replay the numerical evidence

```sh
python -m pip install --only-binary=:all: --require-hashes -r requirements.txt
python verify.py
```

The driver reproduces all four archived logs, ignoring line endings and trailing whitespace, then runs its cross-checks. An assertion, subprocess, log mismatch or numerical mismatch causes a nonzero exit.

| File | Method and output |
|---|---|
| `verify_thresholds.py` / `boundary.log` | Computes the finite part of the threshold and boundary classification; constructs split candidates as graphs, checks their Wiener indices by shortest paths, distinguishes their isomorphism classes and compares their number with the exact unrestricted optimum count. |
| `wiener_extremal.py` / `A.log` | Enumerates nonisomorphic equal-depth rooted trees. Outputs the exception codes, the finite result table for the three full classifications, the affine certificates and four further thresholds. |
| `wiener_crosscheck.py` / `B.log` | Rebuilds candidates from the first program, computes distances in NetworkX and checks the two encodings where they overlap. Its second test generates all unlabelled trees of orders 8 through 17 separately. |
| `independent_dp.py` / `dp.log` | Uses size and height of arbitrary rooted trees, optimising and counting shapes by unordered child multisets. The default run covers all 119 pairs with $6\le k\le12$ and $2\le d\le2k$. Columns of a cell line are $k,d,n$, maximum Wiener index, number of maximising isomorphism classes and balanced-broom value (star value at diameter 2). |
| `threshold_dp.py` | Independent check of the threshold by finite endpoint optimisation. Each state stores the best edge-cut score and minus the fewest leaves among optimal trees. The program tests individual diameters and uses binary search when the first permanent win is beyond the end decomposition cutoff. |
| `verify.py` | Compares the numerical values and optimal counts from independent counting with the structural enumeration in 119 cells. Checks both coordinates of the lexicographic recurrence and tests the boundary of the binary-search branch at $k=14$. |

## Selected queries

```sh
python threshold_dp.py 6 7 8 9 10 11 12 14
python independent_dp.py --k 14 --diameter 27
python independent_dp.py --k 14 --diameter 28
```

The first command returns thresholds 14, 16, 20, 20, 26, 26, 34 and 42 in order. The last two commands return maxima 9800 and 10612 and maximiser counts 2 and 1. The full replay also compares the sharp formula with the endpoint optimiser through deficit 35, recomputes the three diameter-75 examples, and compares the main counting routine with direct distances on every unlabelled tree of orders 3 through 16. The finite counting program uses the strict-slope theorem only when reporting an eventual threshold. Its single-cell optimisation over all trees of the specified order and diameter is independent of the peripheral-leaf lemma and of the endpoint enumeration.
