"""Replay the finite certificate and check the independent implementations."""
from pathlib import Path
import subprocess
import sys

import networkx as nx

from independent_dp import optimum
from threshold_dp import broom_score, center_score, end_score, threshold
from verify_thresholds import DiameterTable, boundary_tree, distances, threshold_claim
from wiener_extremal import finite


def check(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def lines(text):
    return [line.rstrip() for line in text.splitlines()]


def archived_run(script, log):
    folder = Path(__file__).resolve().parent
    proc = subprocess.run([sys.executable, "-B", str(folder / script)], cwd=folder,
                          capture_output=True, text=True, check=True)
    expected = (folder / log).read_text(encoding="utf-8-sig")
    check(lines(proc.stdout) == lines(expected), f"{script} does not match {log}")
    print(f"{script} matches {log}", flush=True)


def leaves(tree):
    return sum(map(leaves, tree)) if tree else 1


def compare_all_small_trees():
    tree_count = cell_count = 0
    for n in range(3, 17):
        by_diameter = {}
        for tree in nx.nonisomorphic_trees(n):
            tree_count += 1
            diameter = distance_sum = 0
            for _, row in nx.all_pairs_shortest_path_length(tree):
                distance_sum += sum(row.values())
                diameter = max(diameter, max(row.values()))
            value = distance_sum // 2
            previous, count = by_diameter.get(diameter, (-1, 0))
            if value > previous:
                by_diameter[diameter] = (value, 1)
            elif value == previous:
                by_diameter[diameter] = (value, count + 1)
        reference = DiameterTable(n, (n - 1) // 2)
        for d in range(2, n):
            check(by_diameter[d] == reference.optimum(d), (n, d, "all trees"))
            cell_count += 1
    check((tree_count, cell_count) == (32506, 105), "small sweep coverage")
    print(f"All {tree_count} trees of orders 3..16 agree in all {cell_count} diameter cells.")


def verify():
    for script, log in [("wiener_extremal.py", "A.log"),
                        ("wiener_crosscheck.py", "B.log"),
                        ("independent_dp.py", "dp.log"),
                        ("verify_thresholds.py", "boundary.log")]:
        archived_run(script, log)
    cells = 0
    for k, expected in zip(range(6, 13), [14, 16, 20, 20, 26, 26, 34]):
        check(threshold(k) == expected, (k, expected))
        for d in range(2, 2 * k + 1):
            r = k - 1
            best, trees, _ = finite(d, r)
            minimum_leaves = min(sum(map(leaves, t)) if d % 2 else leaves(t) for t in trees)
            check(optimum(k + d, d) == (best, len(trees)), (k, d, "independent count"))
            criterion = (best, -minimum_leaves)
            check(center_score(d, r) == criterion, (k, d, "centre"))
            if d >= 2 * r + 1:
                check(end_score(d, r) == criterion, (k, d, "ends"))
            cells += 1
    for n, d, best, ways in [(41, 27, 9800, 2), (42, 28, 10612, 1)]:
        check(optimum(n, d) == (best, ways), (n, d, "independent count"))
        check(broom_score(d, 13) == best, (n, d, "broom"))
    check(threshold(14) == 42, "binary search beyond the endpoint cutoff")
    check([threshold(k) for k in range(1, 6)] == [4, 5, 8, 10, 12], "small k")
    print(f"{cells} order/diameter pairs agree; the k=14 boundary and k=1..5 agree.")
    # Compare the proposed universal formula with the endpoint optimiser.
    for k in range(1, 36):
        check(threshold(k) == threshold_claim(k), (k, "sharp threshold"))
    for n, best, ways, broom in [(99, 148888, 2, 148888), (100, 152662, 1, 152662),
                                 (101, 156450, 1, 156438)]:
        check(DiameterTable(n, 37).optimum(75) == (best, ways), (n, 75, "maximum"))
        check(distances(boundary_tree(n - 75, 75)) == (75, broom), (n, 75, "broom"))
    print("The threshold formula agrees through k=35; all three diameter-75 examples agree.")
    compare_all_small_trees()


if __name__ == "__main__":
    verify()
