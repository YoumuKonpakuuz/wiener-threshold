"""Exact independent optimization over all unlabeled trees with a given order and diameter.

The score of a forest is the contribution of its edges to the Wiener index
in a tree of ambient order n. A rooted shape is represented by (size, height).
For each pair store the best score and number of optimal shapes, not the shapes.
Uses only the Python standard library.
"""
import argparse
from math import comb


def put(table, key, score, count):
    old_score, old_count = table.get(key, (-1, 0))
    if score > old_score:
        table[key] = (score, count)
    elif score == old_score:
        table[key] = (score, old_count + count)


def solve_order(n, max_height):
    exact = {(1, 0): (0, 1)}
    two_tallest = {}
    # Any root of height h uses a multiset of children of heights 0,...,h-1.
    # t counts (capped at two) how many child branches reach height h.
    for h in range(1, max_height + 1):
        forest = {(0, 0): (0, 1)}
        for (size, height), (inside, shapes) in sorted(exact.items()):
            if size >= n or height >= h:
                continue
            next_forest = dict(forest)
            score = inside + size * (n - size)
            tallest = height == h - 1
            for (used, t), (base, ways) in forest.items():
                for j in range(1, (n - 1 - used) // size + 1):
                    total = used + j * size
                    count = ways * comb(shapes + j - 1, j)
                    key = (total, min(2, t + j * tallest))
                    put(next_forest, key, base + j * score, count)
            forest = next_forest
        for (used, t), (score, ways) in forest.items():
            if t:
                put(exact, (used + 1, h), score, ways)
            if t == 2:
                two_tallest[used + 1, h] = (score, ways)
    return exact, two_tallest


def optimum(n, d):
    """Return (maximum Wiener index, number of maximizing isomorphism classes)."""
    if n == 1 and d == 0:
        return 0, 1
    if n == 2 and d == 1:
        return 1, 1
    if not 2 <= d < n:
        raise ValueError("infeasible order and diameter")
    h = d // 2
    exact, two_tallest = solve_order(n, h)
    if d % 2 == 0:
        return two_tallest[n, h]
    answer = {}
    for left in range(h + 1, n // 2 + 1):
        right = n - left
        if (left, h) not in exact or (right, h) not in exact:
            continue
        first, left_ways = exact[left, h]
        second, right_ways = exact[right, h]
        ways = comb(left_ways + 1, 2) if left == right else left_ways * right_ways
        put(answer, None, first + second + left * right, ways)
    return answer[None]


def broom_value(n, d):
    """For d>=3 evaluate the balanced double broom directly by distance classes."""
    if d == 2:
        return (n - 1)**2
    r = n - d - 1
    left = 1 + r // 2
    right = 1 + r - r // 2
    # Path on d-1 non-leaf vertices; all remaining vertices are endpoint leaves.
    core = d - 1
    path = (core**3 - core) // 6
    leaf_to_core = (left + right) * core * (core + 1) // 2
    same_end = left * (left - 1) + right * (right - 1)
    return path + leaf_to_core + same_end + left * right * d


def threshold(k):
    """Least N>=k+3 such that the balanced double broom is uniquely optimal forever.

    Finite tests optimize over all unlabeled trees. Termination uses the paper's
    separate strict-slope lemma: once unique at d>=2k-1 it stays unique.
    """
    if k < 1:
        raise ValueError("k must be positive")
    if k == 1:
        return 4
    last_failure = 2
    d = 3
    while True:
        n = k + d
        unique = optimum(n, d) == (broom_value(n, d), 1)
        if not unique:
            last_failure = d
        if unique and d >= 2 * k - 1:
            return k + last_failure + 1
        d += 1


def audit():
    cells = 0
    for k in range(6, 13):
        d0 = 2 * (k - 1) + 1
        bad = [2]
        answers = {}
        for d in range(2, d0 + 2):
            n = k + d
            score, ways = optimum(n, d)
            broom = broom_value(n, d)
            answers[d] = (score, ways, broom)
            if d >= 3 and (score != broom or ways != 1):
                bad.append(d)
            print(f'cell {k} {d} {n} {score} {ways} {broom}')
            cells += 1
        # The strict-slope lemma for d>=d0 makes this a permanent threshold.
        # It is sufficient for this evidence range that the broom is unique at d0.
        score, ways, broom = answers[d0]
        if (score, ways) != (broom, 1):
            raise ArithmeticError(f'tail uniqueness check failed at k={k}, d={d0}')
        dstar = max(bad) + 1
        print(f'threshold {k} {k + dstar} {dstar} {answers[dstar-1]}')
    print(f'checked {cells} diameter/order pairs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--k', type=int, help='positive order-minus-diameter')
    parser.add_argument('--diameter', type=int, help='compute one order/diameter cell')
    args = parser.parse_args()
    if args.k is not None and args.k < 1:
        parser.error('--k must be positive')
    if args.diameter is not None and args.k is None:
        parser.error('--diameter requires --k')
    if args.diameter is not None:
        n = args.k + args.diameter
        try:
            score, ways = optimum(n, args.diameter)
        except ValueError as exc:
            parser.error(str(exc))
        print(f'n={n}, d={args.diameter}, maximum={score}, maximizers={ways}')
    elif args.k is not None:
        print(f'k={args.k}, N_star={threshold(args.k)}')
    else:
        audit()


if __name__ == '__main__':
    main()

