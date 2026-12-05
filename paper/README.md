# Sharp Wiener threshold: V6.1 paper and reproducibility package

This release pairs the V6.1 paper with its checked Lean 4.28.0 formalization. The mathematics in the V6.1 review manuscript is retained, including both theorems, three lemmas, two corollaries, seven numbered equations and the numerical table. The manuscript records the contributions and the scope of verification.

- `manuscript.pdf` — six-page paper (12pt, one-inch margins, LuaLaTeX / Latin Modern Math).
- `manuscript.tex`, `SOURCE_DIFF.patch`, `V6_BASE_SHA256SUMS.txt` — editable source, archived V6-to-V6.1 review diff, and baseline checksums.
- `SUPPLEMENT.md` — mathematical supplement, including the finite arithmetic and full exceptional classifications.
- `verify.py` — two separately executable verification tracks, with integrity and archived-output comparison.
- `FORMALIZATION_ACCEPTANCE.md` — the formalization acceptance criteria and recorded status.

Run Python 3.10+ with assertions enabled:

```sh
python verify.py --mode certificate
python verify.py --mode regression
python verify.py
```

Certificate mode disables the known unrestricted DP and exhaustive tree enumeration entry points and checks the finite arithmetic and explicit witnesses. Regression mode retains all three original test scripts and their archived outputs. Both modes are numerical checks, not Lean verification. No external dependencies or network access are needed for Python.

Rebuild the PDF without replacing the archived file:

```sh
python build_paper.py
```

Reference build: LuaHBTeX 1.18.0 (TeX Live 2024); requires Latin Modern text and math fonts and the TeX packages named in the supplement. Different TeX distributions can change line breaks. The authoritative proof and formulas are the TeX and supplement, not the PDF extraction.

The Lean sources, statement mapping, and audit logs accompany this release. See the [Lean replay instructions](../lean/README.md) and the [audit results](../lean/evidence/exit-codes.txt).
