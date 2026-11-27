"""Exact eventual thresholds for the balanced double broom (standard library).

Pairs (edge-cut score, minus leaf count) are maximised lexicographically.
The order in an edge-cut weight is always the order of the whole tree.
"""
from argparse import ArgumentParser
from math import comb


def best_forest(children, capacity, order):
    """Best forest for each total size, including the edges to its parent."""
    branches = []
    for q, entry in enumerate(children):
        if entry is not None:
            score, negative_leaves = entry
            branches.append((q, score + q * (order - q), negative_leaves))
    forest = [None] * (capacity + 1)
    forest[0] = (0, 0)
    for total in range(1, capacity + 1):
        optimum = None
        for q, score, leaves in branches:
            if q > total:
                break
            rest = forest[total - q]
            if rest is not None:
                pair = score + rest[0], leaves + rest[1]
                if optimum is None or pair > optimum:
                    optimum = pair
        forest[total] = optimum
    return forest


def rooted(height, capacity, order):
    """Optimum internal edge sum and negative leaf count for every root size."""
    level = [None] * (capacity + 1)
    level[1] = (0, -1)
    for _ in range(height):
        forest = best_forest(level, capacity - 1, order)
        level = [None, None] + forest[1:]
    return level


def chain_score(left_size, length, order):
    """Sum (left_size+i)*(order-left_size-i) for 0 <= i < length."""
    first_moment = length * (length - 1) // 2
    second_moment = length * (length - 1) * (2 * length - 1) // 6
    return (length * left_size * (order - left_size)
            + (order - 2 * left_size) * first_moment - second_moment)


def join_roots(table, splits, length, order):
    scores = []
    for left_size, right_size in splits:
        left, right = table[left_size], table[right_size]
        if left is None or right is None:
            continue
        score = left[0] + right[0] + chain_score(left_size, length, order)
        scores.append((score, left[1] + right[1]))
    return max(scores)


def center_score(d, r):
    """All extremal candidates using the centre or the central edge, d >= 2."""
    order = d + r + 1
    height = d // 2
    if d % 2:
        table = rooted(height, order - height - 1, order)
        splits = ((q, order - q) for q in range(height + 1, order // 2 + 1))
        return join_roots(table, splits, 1, order)

    # Distinguish one branch and require the remaining forest to be nonempty.
    children = rooted(height - 1, order - 2, order)
    forest = best_forest(children, order - 2, order)
    scores = []
    for q in range(1, order - 1):
        child, rest = children[q], forest[order - 1 - q]
        if child is not None and rest is not None:
            score = child[0] + q * (order - q) + rest[0]
            scores.append((score, child[1] + rest[1]))
    return max(scores)


def end_score(d, r):
    """Fixed-size end trees for d >= 2*r+1 and r >= 1."""
    order = d + r + 1
    table = rooted(r, 2 * r + 1, order)
    splits = ((r + 1 + a, 2 * r + 1 - a) for a in range(r // 2 + 1))
    return join_roots(table, splits, d - 2 * r, order)


def broom_score(d, r):
    order = d + r + 1
    a, b = r // 2, r - r // 2
    quadratic = a * (a + 1) + b * (b + 1)
    cubic = a * (a + 1) * (2 * a + 7) + b * (b + 1) * (2 * b + 7)
    return (order ** 3 - order - 3 * order * quadratic + cubic) // 6


def unique_broom(d, r):
    if d < 3:
        raise ValueError("the double broom convention requires diameter >= 3")
    if r == 0:
        return True
    score = end_score(d, r) if d >= 2 * r + 1 else center_score(d, r)
    return score == (broom_score(d, r), -(r + 2))


def threshold(k):
    if k < 1:
        raise ValueError("k must be positive")
    if k == 1:
        return 4
    r = k - 1
    d0 = 2 * r + 1
    if unique_broom(d0, r):
        for d in range(d0 - 1, 2, -1):
            if not unique_broom(d, r):
                return k + d + 1
        return k + 3

    # The first endpoint is bad and the last is strictly good by the slope bound.
    bad = d0
    good = d0 + 1 + comb(3 * r + 2, 2) * d0
    while good - bad > 1:
        middle = (bad + good) // 2
        if unique_broom(middle, r):
            good = middle
        else:
            bad = middle
    return k + good


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="*", default=list(range(6, 13)))
    for k in parser.parse_args().k:
        print(k, threshold(k))
