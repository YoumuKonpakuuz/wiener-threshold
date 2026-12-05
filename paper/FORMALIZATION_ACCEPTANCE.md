# Formalization acceptance contract (V6 mathematical freeze; V6.1 presentation)

**Status:** passed in the clean local Lean 4.28.0 replay for the V6.1 release. See the [acceptance report](../lean/evidence/ACCEPTANCE.zh-CN.md) and [theorem map](../lean/evidence/THEOREM_MAP.zh-CN.md). The analytic and regression roots are recorded separately.

## 1. Freeze and model

Use the public baseline `64cd2ec04a655cdb59813b5202a4750465ad6566` in a separate working copy, with toolchain `leanprover/lean4:v4.28.0`. Retain the earlier Lean project as a regression baseline. `V6_BASE_SHA256SUMS.txt` identifies the previous mathematical package; `SOURCE_DIFF.patch` records the presentation changes. All theorem, lemma, corollary, numbered-equation and table-body contents are preserved (new cross-reference labels are not mathematical changes).

Keep the existing finite tree model, order, edge-counted diameter, unrooted isomorphism, shortest-distance and `twiceW` definitions. Verify graph-distance, isomorphism, ordinary unordered-pair Wiener index (factor two), and coverage of all finite simple trees through the existing model bridges. Check existence of a maximiser rather than only conditional classification. Do not silently narrow the domain to peripheral-leaf or two-ended candidates: establish those necessary conditions first, including the even-diameter centre partition and the small exceptional shapes.

## 2. Required theorem-to-proof mapping

Names for new statements below are suggested interfaces, not declarations claimed to have compiled. The definitive manifest must be filled with actual Lean declaration names and types after elaboration.

| Manuscript or supplement | Required formal content |
|---|---|
| Eq. (1), balanced broom | Valid split, same order and diameter, exact gap (twice the paper value in `twiceW`); balanced allocation and strictness |
| Lemma 1 | Peripheral leaves, projected eccentricity, root-depth and branch-size consequences |
| Lemma 2, Eq. (2) | Deepest-fork selection, local cut identity, n <= C <= H, equality restrictions |
| Eqs. (3)-(6) | Valid merge/transfer, exact or bounded net gain, R=0 recovery, all sign guards |
| Lemma 3 | p=2,3 inequalities; discriminant and both polynomial identities for p>=4, including endpoint positivity; rational denominators handled exactly |
| Eq. (7), Table 1 | Integer minimum and nonpositive-range completeness, 19 minima, 12 rows, high-fork and parity reductions, strict gains at the next diameter |
| Theorem 1 | All positive k, least eventual threshold, complete boundary family and distinctness, k=9/11 unique exceptional maxima, status at every d>=3 for k>=8 |
| Corollary 1 | Unrestricted iff classification, existence, uniqueness and exact optimum for every m>=8 and H(m-1)<n<H(m), including both parities |
| Theorem 2 and supplement | All failure diameters, polynomial scores, 195 scalar profiles covering 14 early cells, level bound and compatibility corrections, exhaustive equality classification; k=7,d=7 witness |
| Corollary 2 | Re-entry for j>=4 and explicit failure at j=3; three d=75 exact maxima using the new proof |
| Supplement §6 | Affine-gap lemma, finite pattern completeness, fixed-deficit algorithm correctness; optional centre-contraction result if retained as a formal claim |

## 3. Two independent acceptance gates

**Statement gate:** every mapped statement elaborates and is proved, with the exact quantifiers and hypotheses above. Old proof declarations may be used in a separate statement-level regression gate. The new interval classification must not be reduced to testing candidate scores. The old re-entry theorem only starts at j>=6.

**Route gate:** separately implement the compact proof using the analytic transformations and the finite *scalar* certificates. Do not use an old theorem proving the same global result as a shortcut. Shared definitions, model bridges, elementary cut identities, genuine structural lemmas and finite extremum existence are eligible for reuse. The earlier full-tree optimiser, its optimality certificates and the theorems derived from them are not admissible evidence for the new route. In particular, inspect the old `Wiener.EndBounds`, finite optimisation modules, `Wiener.Paper.exact_threshold`, `Wiener.PublishedBoundary.complete_boundary`, `Wiener.Example75.order101` and their actual dependencies, not just namespace prefixes. Old `Example75.order101` uses a previous computational proof; the new version must follow Corollary 1. Use checked finite integer decisions for the scalar tables; no floating-point or sampling substitutes for universal inequalities. A finite enumeration of explicitly known witness shapes for equality checking is permitted, not an unrestricted tree optimisation.

### Dependency audit deliverable

For each actual new route root, export the complete recursively reachable constant graph from the built Lean environment, including constants in declaration types and accessible theorem/definition bodies (including opaque bodies where appropriate). Record names, defining modules, dependency edges and transitive axioms. Fail closed on missing/uninspectable proof bodies or unclassified project-specific proof dependencies; reviewed standard-library constants and approved reusable primitives can be explicitly classified. Maintain a reviewed allowlist for shared legacy lemmas and a denylist of old global-result shortcuts and optimisation-certificate dependencies. Audit semantics of finite-decision inputs as well as names: the allowed scalar certificates must not encode a hidden full-tree optimisation. A lexical grep or namespace blacklist alone does not certify the proof route. Emit a machine-readable dependency report and the full list of approved legacy dependencies. Separately run the transitive axiom audit with only `propext`, `Classical.choice`, and `Quot.sound` allowed. No `sorryAx`, new axioms, unchecked native oracle or omitted build target.

## 4. Final evidence required before changing the manuscript's status statement

From a clean private checkout of the completed project, actually run and archive:

```sh
lean --version
lake build
lake env lean Audit.lean
lake env leanchecker -v Wiener
```

Also run the implemented route audit for the new declaration roots; ensure the top-level library imports every claimed module and every root appears in the audit manifest. Record exit codes, full logs, exact source commit or archive hashes, toolchain and environment. Replay both Python tracks independently. Archive the final statement mapping and route-dependency report. Check that published PDF, TeX, supplement and verification links refer to the same frozen release. Only then change the PDF's wording from pending formal verification to the precise level actually achieved. Until then, the present explicit disclaimer is mandatory.
