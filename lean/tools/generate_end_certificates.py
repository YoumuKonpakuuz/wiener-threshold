"""Regenerate the small-parameter and order-101 Lean certificate data.

Run from any working directory with Python 3.10 or newer:

    python tools/generate_end_certificates.py

All generated numbers are proposals. Lean independently checks every leaf
and join inequality and proves the graph statements. No Python execution
or reference table is required to verify the checked-in Lean files.
"""
from __future__ import annotations

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PARAMETERS = (*range(3, 16), 17)
BOUNDARY_CASES = {4, 8, 10, 12, 13, 14, 15, 17}
ARM, SPLIT, OTHER = range(3)
Bounds = list[int | None]
Rows = list[list[Bounds]]


def threshold(k: int) -> int:
    if k <= 7:
        return (4, 5, 8, 10, 12, 14, 16)[k - 1]
    return 2 + 2 * (((k // 2 + 2) ** 2) // 4)


def save_maximum(state: Bounds, tag: int, value: int) -> None:
    previous = state[tag]
    if previous is None or value > previous:
        state[tag] = value


def compute(order: int, height: int, budget: int) -> Rows:
    rows: Rows = [[[0, None, None]] + [[None] * 3 for _ in range(budget)]]
    for h in range(height):
        layer: list[Bounds] = []
        for extras in range(budget + 1):
            state: Bounds = [None] * 3
            size = h + 1 + extras
            for tag, value in enumerate(rows[h][extras]):
                if value is not None:
                    save_maximum(state, ARM if h == 0 else tag,
                                 value + 2 * size * (order - size))
            for left_extras in range(extras - h):
                child_extras = extras - left_extras - h - 1
                size = h + 1 + child_extras
                for left_tag, left_score in enumerate(layer[left_extras]):
                    if left_score is None:
                        continue
                    for child_score in rows[h][child_extras]:
                        if child_score is None:
                            continue
                        if h == 0:
                            tag = ARM
                        elif h == 1 and left_tag == ARM and abs(left_extras - child_extras) <= 1:
                            tag = SPLIT
                        else:
                            tag = OTHER
                        save_maximum(state, tag,
                                     left_score + child_score + 2 * size * (order - size))
            layer.append(state)
        rows.append(layer)
    return rows


def preamble(module: str, namespace: str) -> list[str]:
    return [f'import Wiener.{module}', '', f'namespace {namespace}', '',
            'set_option maxRecDepth 4096', 'set_option maxHeartbeats 4000000', '']


def table_proof(rows: Rows, order: int, budget: int, split_rows: bool = False) -> list[str]:
    height = len(rows) - 1
    lines = [] if split_rows else ['private def b : Bounds := lookup [']
    for number, layer in enumerate(rows):
        encoded = ['(' + ','.join(str(0 if x is None else x + 1) for x in cell) + ')'
                   for cell in layer]
        literal = '[' + ','.join(encoded) + ']'
        if split_rows:
            lines.append(f'private def row{number} : List (Nat × Nat × Nat) := {literal}')
        else:
            lines.append('  ' + literal + ',')
    if split_rows:
        refs = ','.join(f'row{i}' for i in range(len(rows)))
        lines.append(f'private def b : Bounds := lookup [{refs}]')
    else:
        lines.append(']')
    for h in range(height):
        lines.append(f'private theorem lev{h} : validLevel {order} b {budget} {h} = true := by decide')
    lines.append(f'private theorem chain (h : Nat) (hh : h<{height}) : validLevel {order} b {budget} h = true := by')
    lines.append('  have cases : ' + ' ∨ '.join(f'h={h}' for h in range(height)) + ' := by omega')
    if height == 1:
        lines.append('  subst h; exact lev0')
    else:
        lines.append('  rcases cases with ' + ' | '.join(['e'] * height))
        lines.extend(f'  · subst h; exact lev{h}' for h in range(height))
    return lines


def small_cases(destination: Path, k: int) -> None:
    budget = k - 1
    first = threshold(k) - k
    diameters = list(range(first, max(first, 2 * k - 1) + 1))
    if k in BOUNDARY_CASES:
        diameters.insert(0, first - 1)
    namespace = f'Wiener.EndBounds.K{k}'
    lines = preamble('EndBounds', namespace)
    for diameter in diameters:
        h = (diameter - 3) // 2
        j = diameter - 3 - h
        height = j + 1
        order = k + diameter
        boundary = diameter < first
        flag = str(boundary).lower()
        lines += [f'namespace D{diameter}']
        lines.extend(table_proof(compute(order, height, budget), order, budget))
        lines += [f'theorem verified : Certified {h} {j} {budget} {flag} :=',
                  f'  contenders (h := {h}) (j := {j}) (r := {budget}) (b := b) (boundary := {flag}) (H := {height}) (good_of_levels (N := {order}) (b := b) (R := {budget}) (H := {height}) (by decide) chain) (by decide) (by decide) (by decide)']
        if not boundary:
            lines += [f'theorem unique : (Wiener.Paper.balancedTree {k} {diameter}).UniquelyMaximises :=',
                      f'  unique_from_tagged {h} {j} {budget} (by decide) (by decide) verified']
        lines += [f'end D{diameter}', '']
    lines += [f'end {namespace}', '']
    (destination / 'EndCases' / f'K{k}.lean').write_text('\n'.join(lines), encoding='utf-8')


def order_101(destination: Path) -> None:
    namespace = 'Wiener.EndBounds.Example101'
    order, height, budget = 101, 37, 25
    lines = preamble('EndMaximum', namespace)
    lines += ['open Wiener.Trees Wiener.Trees.Tree Wiener.EndCheck', '']
    lines.extend(table_proof(compute(order, height, budget), order, budget, split_rows=True))
    lines += [
        'theorem maximum : Wiener.FiniteDP.IsMaximum 101 75 156450 := by',
        '  have val := congrArg Stats.w2 (stats_eq (paperSplit 26 71))',
        '  have numeral : (stats (paperSplit 26 71)).w2 = 2*156450 := by decide',
        '  apply numerical_max (h := 36) (j := 36) (r := 25) (b := b) (H := 37)',
        '      (by decide) (good_of_levels (N := 101) (b := b) (R := 25) (H := 37) (by decide) chain)',
        '      (by decide) (by decide) (by decide) (paperSplit 26 71) (by decide) (by decide)',
        '  exact val.symm.trans numeral', '', f'end {namespace}', '']
    (destination / 'Example101.lean').write_text('\n'.join(lines), encoding='utf-8')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT / 'Wiener')
    parser.add_argument('--example-only', action='store_true')
    args = parser.parse_args()
    (args.output / 'EndCases').mkdir(parents=True, exist_ok=True)
    if not args.example_only:
        for k in PARAMETERS:
            small_cases(args.output, k)
    order_101(args.output)


if __name__ == '__main__':
    main()
